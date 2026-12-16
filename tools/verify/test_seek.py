"""Tests for the stdio seek binding, coverage and fault evidence."""
from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

API = Path(__file__).resolve().parent / 'api'
sys.path.insert(0, str(API))
import seek_error
import stdio_check as check
import stdio_controls as controls


def named(*names):
    path = None
    for n in names:
        path = dict(Untagged=dict(parent=path, elem=dict(Ident=[n, 0])))
    return dict(item_meta=dict(name=path))


class SeekCoverage(unittest.TestCase):
    def test_actual_wrapper_and_ledger(self):
        self.assertEqual(len(check.CLAIMS), len(set(check.CLAIMS)))
        self.assertEqual(len(check.DEFINITIONS), len(set(check.DEFINITIONS)))
        self.assertIn('threads_std.wrappers.OutputReader.Insts.CoreIoSeekSeek.seek', check.DEFINITIONS)
        self.assertIn('StdioVerify.Seek.finalized', check.CLAIMS)
        self.assertIn('StdioVerify.Seek.at_eof', check.CLAIMS)
        self.assertIn('StdioVerify.Seek.consistent', check.CLAIMS)
        self.assertIn('crate::wrappers', check.START_FROM)
        self.assertFalse(any('seek' in item.lower() for item in check.EXCLUDE + check.OPAQUE))
        folder = API / 'stdio'
        claims = (folder / 'Claims.lean').read_text()
        self.assertEqual(tuple(re.findall(r'^#print axioms (\S+)$', claims, re.M)), check.CLAIMS)
        self.assertEqual({p.stem for p in folder.glob('*.lean')}, set(check.MODULES))
        needed = {'Claims'}
        for mod in reversed(check.MODULES):
            self.assertIn(mod, needed)
            for dep in re.findall(r'^import (\S+)$', (folder / (mod + '.lean')).read_text(), re.M):
                if dep not in ('Api.Funs', 'Checked', 'Blake3'):
                    self.assertIn(dep, check.MODULES[:check.MODULES.index(mod)])
                    needed.add(dep)
        self.assertEqual(len(controls.SEEK_CASES), 8)
        self.assertEqual(len(set(c[0] for c in controls.CASES)), len(controls.CASES))
        for case in controls.SEEK_CASES:
            n, rel, old, new, mod, prof = case
            self.assertIn(case, controls.CASES)
            self.assertEqual(rel, 'threads/src/wrappers.rs')
            self.assertEqual((check.ROOT / rel).read_text().count(old), 1, n)
            self.assertNotEqual(old, new)
            self.assertEqual(mod, 'Seek')
            self.assertIn(prof, ('dev', 'release'))

    def test_each_seek_error_requires_both_operands_in_the_same_goal(self):
        self.assertEqual({case[0] for case in controls.SEEK_CASES}, set(controls.SEEK_GOALS))
        for name, cases in controls.SEEK_GOALS.items():
            header = 'Seek.lean:10:2: error: unsolved goals\n'
            warning = 'Seek.lean:11:2: error: This simp argument is unused:\n'
            first, reply = cases[0]
            good = ''.join(header + f'⊢ {a} =\n    {b}\n' for a, b in cases)
            controls.seek_evidence(name, warning + good)
            for bad in (good.replace(first, 'other', 1), good.replace(reply, 'other', 1),
                        good.replace('⊢ ' + first, first + '\n⊢ other', 1), good + header + '⊢ extra = error\n',
                        good.replace(' =', '\n⊢ other =', 1), good.replace('unsolved goals', '`simp` made no progress', 1),
                        warning, ''):
                with self.subTest(name=name, bad=bad[:70]), self.assertRaises(AssertionError):
                    controls.seek_evidence(name, bad)

    def test_captured_source_and_roundtrip(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            src = work / 'threads/src'
            src.mkdir(parents=True)
            files = []
            for n in ('lib', 'io', 'wrappers', 'block'):
                path = src / (n+'.rs')
                path.write_text(n)
                files.append(dict(crate_name='blake3_servil', name={'Local': 'threads/src/'+n+'.rs'}, contents=n))
            target = dict(key=check.TARGET, value=dict(is_little_endian=True, target_pointer_size=8))
            runtime = dict(overflow_checks=False, ub_checks=False, contract_checks=False)
            body = dict(crate_name='blake3_servil', preset='Aeneas', target_information=[target],
                        runtime_checks=runtime, files=files, dictionary=[1])
            doc = dict(charon_version=check.CHARON, has_errors=False, translated=body)
            raw = work / 'charon.llbc'
            raw.write_text(json.dumps(doc))
            def attempt(output):
                return seek_error.adapt(raw, work / output, work, check.TARGET, 'release', check.CHARON)
            def just_dictionary(crate, change):
                change(crate, 'dictionary', [])
            with patch.object(seek_error, 'bind', just_dictionary):
                receipt = attempt('api.llbc')
                self.assertNotEqual(receipt['charon_sha256'], receipt['api_sha256'])
                with self.assertRaises(FileExistsError):
                    attempt('api.llbc')
            def other_edit(crate, change):
                just_dictionary(crate, change)
                crate['files'][0]['contents'] = 'changed'
            with patch.object(seek_error, 'bind', other_edit), self.assertRaisesRegex(AssertionError, 'unaccounted'):
                attempt('bad.llbc')
            for tgt, prof in (('wrong', 'release'), (check.TARGET, 'dev')):
                with self.assertRaises(AssertionError):
                    seek_error.check_inputs(doc, work, tgt, prof, check.CHARON)
            (src / 'wrappers.rs').write_text('different')
            with self.assertRaises(AssertionError):
                seek_error.check_inputs(doc, work, check.TARGET, 'release', check.CHARON)

    def test_only_the_specific_dynamic_box(self):
        decls = [named('core', 'error', 'Error'), named('core', 'marker', 'Send'), named('core', 'marker', 'Sync')]
        crate = dict(type_decls=[named('alloc', 'boxed', 'Box')], trait_decls=decls)
        clauses = [dict(trait_=dict(skip_binder=dict(id=i))) for i in range(3)]
        value = dict(Untagged=dict(TypeVar=dict(Bound=[0, 0])))
        binder = dict(params=dict(trait_clauses=clauses), skip_binder=value)
        dynamic = dict(Untagged=dict(DynTrait=dict(binder=binder)))
        box = dict(id=0, builtin='Box', generics=dict(types=[dynamic]))
        ty = dict(Untagged=dict(Adt=box))
        seek_error.error_box(crate, ty)
        for other in ([], clauses[:1], clauses[:-1], clauses*2):
            with patch.dict(binder['params'], trait_clauses=other), self.assertRaises(AssertionError):
                seek_error.error_box(crate, ty)
        with patch.dict(binder, skip_binder='Other'), self.assertRaises(AssertionError):
            seek_error.error_box(crate, ty)
        decls[0] = named('other', 'error', 'Error')
        with self.assertRaises(AssertionError):
            seek_error.error_box(crate, ty)

    def test_two_concrete_calls_or_stop(self):
        kind = dict(Untagged=dict(Adt=dict(id=3)))
        text = dict(Untagged=dict(Ref=['Erased', dict(Untagged=dict(Adt=dict(builtin='Str'))), 'Shared']))
        new = dict(def_id=2, signature=dict(inputs=[kind]))
        via = dict(id=0, generics=dict(trait_refs=[dict(skip_binder=dict(Untagged=dict(kind=dict(TraitImpl=dict(id=4)))))]))
        proof = dict(skip_binder=dict(Untagged=dict(trait_decl_ref=dict(id=1), kind=dict(TraitImpl=via))))
        params = dict(regions=[], const_generics=[], types=[text], trait_refs=[proof])
        ins = dict(call=dict(func=dict(Regular=dict(kind=dict(Fun=2), generics=params)),
                             args=[dict(Move=dict(ty=kind)), dict(Move=dict(ty=text))]))
        body = [ins, deepcopy(ins)]
        seek = dict(body=dict(Structured=body))
        crate = dict(fun_decls=[seek, None, new], trait_impls=[named('core', 'convert', 'Impl')])
        def calls():
            return seek_error.calls(crate, seek, new, 1, 4)
        self.assertEqual(len(calls()), 2)
        self.assertIs(calls()[0], params)
        for bad in (dict(trait_refs=[]), dict(trait_refs=[proof, proof]), dict(regions=[1])):
            with patch.dict(params, bad), self.assertRaises((ValueError, AssertionError)):
                calls()
        with patch.dict(via, id=1), self.assertRaises((IndexError, AssertionError)):
            calls()
        for wrong in ('Mut', 'Unique'):
            text['Untagged']['Ref'][2] = wrong
            with self.assertRaises(AssertionError):
                calls()
        text['Untagged']['Ref'][2] = 'Shared'
        crate['fun_decls'].append(ins)
        with self.assertRaises(AssertionError):
            calls()
        body.pop()
        with self.assertRaises(AssertionError):
            calls()


if __name__ == '__main__':
    unittest.main()
