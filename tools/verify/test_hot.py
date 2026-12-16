"""Regression tests for the one Charon branch split in the AArch64 API proof."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

API = Path(__file__).resolve().parent / 'api'
sys.path.insert(0, str(API))
import block
import check
import controls
import hot


def statement(i, op):
    return {'id': i, 'kind': op, 'comments_before': []}


def example():
    # Same operand and different cleanup; same opcode and different
    # operands. All of them must be distinguished by the interner.
    head = [statement(0, {'StorageLive': 9})]
    body = [statement(3, {'Call': {'x': 1, 'unwind': ['panic']}}),
            statement(4, {'Assign': [7, 9]})]
    other = [statement(3, {'Call': {'x': 1, 'unwind': ['dead']}}),
             statement(4, {'Assign': [7, 8]})]
    data = dict(scrutinee={'Discriminant': {'place': 8}}, fallback=None,
                branches=[[{'Untagged': {'kind': {'Discriminant': ['result', i]}}}, i] for i in (0, 1)])
    arms = [{'statements': body}, {'statements': other}]
    switch = statement(2, {'Switch': {'data': data, 'branches': arms}})
    tail = [statement(5, {'Call': {'x': 2, 'unwind': ['dead']}}), statement(6, 'Return')]
    f = {'item_meta': {'name': deepcopy(hot.NAME), 'is_local': True, 'has_errors': False},
         'body': {'Structured': {'body': {'statements': head + [switch] + tail}}}}
    return {'translated': {'fun_decls': [f, None], 'runtime_checks': {'overflow_checks': True}}}


class HotPaths(unittest.TestCase):
    def setUp(self):
        sandbox = tempfile.TemporaryDirectory()
        self.addCleanup(sandbox.cleanup)
        self.before, self.after, self.proof = [Path(sandbox.name) / name for name in
                                             ('charon.llbc', 'api.llbc', 'FlowCheck.lean')]
        self.source = example()
        self.before.write_text(json.dumps(self.source))

    def test_complete_statements_and_both_ordered_paths(self):
        hot.distribute(self.before, self.after)
        self.assertEqual(json.loads(self.before.read_bytes()), self.source)
        paths = hot.validate(self.before, self.after, self.proof)
        self.assertEqual(paths['prefix'], 1)
        self.assertEqual(paths['arms'], [2, 2])
        self.assertEqual(paths['shared'], 2)
        self.assertEqual(paths['paths'], [4, 4])
        self.assertEqual(len(set(paths['atoms'])), 8)
        text = self.proof.read_text()
        self.assertIn('original : Plan := ⟨[0], 7, [1, 2], [3, 4], [5, 6]⟩', text)
        self.assertIn('separated : Plan := ⟨[0], 7, [1, 2, 5, 6], [3, 4, 5, 6], []⟩', text)
        self.assertIn('distribute e original separated rfl rfl rfl rfl s', text)
        with self.assertRaises(FileExistsError):
            hot.distribute(self.before, self.after)

    def test_other_edits_fail_even_if_both_copies_agree(self):
        hot.distribute(self.before, self.after)
        valid = json.loads(self.after.read_bytes())
        for fault in ('prefix', 'operand', 'cleanup', 'order', 'both', 'tag', 'outside', 'lost', 'same-tail'):
            with self.subTest(fault=fault):
                altered = deepcopy(valid)
                steps, i, a, b = hot._match(altered)
                if fault == 'prefix':
                    steps[0]['id'] = 1
                elif fault == 'operand':
                    b[1]['kind']['Assign'][1] = 9
                elif fault == 'cleanup':
                    a[0]['kind']['Call']['unwind'] = ['dead']
                elif fault == 'order':
                    a[0], a[1] = a[1], a[0]
                elif fault == 'both':
                    for arm in (a, b):
                        arm[2]['kind']['Call']['x'] = 3
                elif fault == 'tag':
                    steps[i]['kind']['Switch']['data']['scrutinee']['Discriminant']['place'] = 9
                elif fault == 'outside':
                    altered['translated']['runtime_checks']['overflow_checks'] = False
                elif fault == 'lost':
                    b.pop()
                else:
                    # Even a path-equivalent but incomplete separation is rejected.
                    steps.append(a.pop())
                    b.pop()
                self.after.write_text(json.dumps(altered))
                with self.assertRaises(AssertionError):
                    hot.validate(self.before, self.after, self.proof)
                self.assertFalse(self.proof.exists())

    def test_charon_input_bytes_match_the_checkout(self):
        paths = ('src/lib.rs', 'src/throughput.rs', 'src/ffi_packed.rs', 'src/ffi_neon_hybrid.rs')
        original = {p: sha256(p.encode()).hexdigest() for p in paths}
        files = [dict(crate_name='blake3_servil_core', name={'Local': p}, contents=p) for p in paths]
        self.assertEqual(check.source_files({'files': files}, original), sorted(paths))
        changed = files[0] | {'contents': files[0]['contents'] + ' '}
        for bad in (files[1:], files + files, [changed, *files[1:]]):
            with self.assertRaises(AssertionError):
                check.source_files({'files': bad}, original)

    def test_checked_paths_and_claims_are_wired(self):
        self.assertIn('throughput::TreeHasher::hash', check.ROOTS)
        self.assertNotIn('hash_one_block_root', block.CUTS)
        self.assertNotIn('neon_hybrid::hash_chunk_unrolled', block.CUTS)
        self.assertEqual(set(block.HOT), {'throughput::_::hash_long', 'neon_hybrid::hash_chunk_with'})
        claims = (API / 'Claims.lean').read_text().splitlines()
        self.assertIn('import FlowCheck', claims)
        self.assertIn('import Hot', claims)
        for mod in ('Flow', 'FlowCheck', 'Hot'):
            self.assertIn(mod, check.MODULES)
        for name, needs in [('HotFlow.checked', []), ('Hot.arguments', []), ('Hot.route', []),
                            ('Hot.hash', ['Ready', 'C1out']), ('Hot.same', ['Ready', 'C1out', 'C1'])]:
            self.assertEqual(check.CLAIMS[name], needs)
            self.assertIn('#print axioms ' + name, claims)

    def test_fault_controls_check_both_operands_in_the_failed_goal(self):
        evidence = {
            'hot-pad': ('Array.repeat 64#usize 1#u8', 'token (padded x h)'),
            'hot-length': ('TryFromIntError.try_from BLOCK_LEN', 'word ↑(Slice.len x)'),
            'hot-end': ('cv 0#u64 f 1#u8 2#u8', 'cv 0#u64 f 1#u8 10#u8'),
            'hot-kernel': ('RootCalls.chunk false', 'RootCalls.chunk true'),
            'hot-bounds': ('TryFromSharedArraySlice.try_from 64#usize x', 'fail Error.assertionFailure'),
            'hot-cut': ('Slice.len x < BLOCK_LEN', '(↑x).length ≤ 64'),
        }
        cases = [case for case in controls.CASES if case[-1] == 'Hot']
        self.assertCountEqual([case[0] for case in cases], evidence)
        for name, file, old, new, profile, module in cases:
            source = (API.parents[2] / 'src' / file).read_text()
            self.assertEqual(source.count(old), 1, name)
            self.assertNotEqual(old, new)
            x, y = evidence[name]
            line = 'Hot.lean:11:2: error: unsolved goals'
            with patch.object(controls, 'check_mutation') as run, patch('builtins.print'):
                run.return_value = (line, f'{line}\n⊢ {x} = {y}')
                controls.reject('unused', name, file, old, new, profile, module)
                wrong = 'dev' if profile == 'release' else 'release'
                with self.assertRaises(AssertionError):
                    controls.reject('unused', name, file, old, new, wrong, module)
                for bad in (f'{x}\n⊢ {y}', f'⊢ {x}\nHot.lean:8:9: error: {y}', f'{x} = {y}'):
                    run.return_value = (line, f'{line}\n{bad}')
                    with self.assertRaises(AssertionError):
                        controls.reject('unused', name, file, old, new, profile, module)

    def test_refuse_a_different_control_flow_shape(self):
        for fault in ('loop', 'fallback', 'swapped', 'not-final', 'ambiguous', 'renamed'):
            with self.subTest(fault=fault):
                altered = deepcopy(self.source)
                steps, i, a, _ = hot._match(altered)
                switch = steps[i]['kind']['Switch']
                if fault == 'loop':
                    a.append(statement(14, {'Loop': {}}))
                elif fault == 'fallback':
                    switch['data']['fallback'] = 0
                elif fault == 'swapped':
                    switch['data']['branches'][0][1] = 1
                elif fault == 'not-final':
                    steps[-1]['kind'] = {'StorageDead': 3}
                elif fault == 'ambiguous':
                    steps.insert(0, deepcopy(steps[i]))
                else:
                    altered['translated']['fun_decls'][0]['item_meta']['name'] = 'other'
                self.before.write_text(json.dumps(altered))
                with self.assertRaises((AssertionError, ValueError)):
                    hot.distribute(self.before, self.after)
                self.assertFalse(self.after.exists())


if __name__ == '__main__':
    unittest.main()
