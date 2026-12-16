"""Checks on the two source suites that follow the actual context hash."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

API = Path(__file__).resolve().parent / 'api'
sys.path.insert(0, str(API))
import block
import certificate
import check
import controls
import control_result
import entry_faults
import extra_controls
import run
import threads_controls
import x86_check
import x86_controls


class ContextTests(unittest.TestCase):
    def test_no_context_hash_or_scratch_oracle(self):
        for driver, cuts in ((check, block.CUTS), (x86_check, x86_check.CUTS)):
            for name in ('throughput::context_key', 'convenience::hash', 'convenience::hash_with',
                         'throughput::TreeHasher::hash'):
                self.assertIn(name, driver.ROOTS)
                self.assertNotIn(name, cuts)
            self.assertFalse({'hash_serial', 'hash_serial_cold', 'hash_serial_from', 'hash_serial_on',
                              'tree::_::chunk_root', 'throughput::_::hash_long'} & cuts.keys())
            self.assertEqual(cuts['platform::_::drop'], block.DROP)
            self.assertTrue({'core.str.Str.as_bytes', 'core.mem.maybe_uninit.MaybeUninit.write',
                             'core.mem.maybe_uninit.MaybeUninit.uninit'} <= driver.MODELS)
        self.assertNotIn('platform::_::take', x86_check.CUTS)
        self.assertEqual(x86_check.CUTS['chunk_root::chunk_root'], 'chunk_root.chunk_root')
        self.assertEqual(set(x86_check.PENDING), {'tree::_::chunks', 'tree::_::parents'})
        self.assertIn('prefetch_cold', block.CUTS)

    def test_entry_proofs_are_exported_in_both_suites(self):
        for driver, folder in ((check, API), (x86_check, API / 'x86')):
            claims = (folder / 'Claims.lean').read_text().splitlines()
            self.assertEqual([row[14:] for row in claims if row.startswith('#print axioms ')], list(driver.CLAIMS))
            self.assertIn('import Entry', claims)
            for module in ('Api/Scratch', 'Initial', 'Route', 'Entry'):
                self.assertIn(module, driver.MODULES)
            self.assertFalse(driver.CLAIMS['Entry.first'])
            self.assertEqual(driver.CLAIMS['Entry.context'], ['Serial.Lower'])
            self.assertNotIn('Serial.Prefetch', driver.CLAIMS['Entry.receiver'])
            self.assertIn('Serial.Lower', driver.CLAIMS['Entry.derive'])
            self.assertTrue(certificate.PROOF_PATHS.keys() <= driver.CLAIMS.keys())
            self.assertTrue(certificate.CODE_PATHS.keys() <= set(driver.REQUIRED))
        self.assertIn('Entry.first', certificate.PROOF_PATHS['Entry.derive'])
        self.assertIn('Backend.serial', certificate.PROOF_PATHS['Entry.context'])
        self.assertIn('actual_api.throughput.context_key', certificate.CODE_PATHS['Entry.prepare'])
        self.assertIn('actual_api.Mode.key', certificate.CODE_PATHS['actual_api.convenience.hash_with'])
        self.assertIn('actual_api.tree.hash', certificate.CODE_PATHS['actual_api.throughput.TreeHasher.hash'])

    def test_actual_code_is_not_just_in_the_same_export(self):
        # A theorem is allowed to talk about the spec and the reference
        # implementation. A captured Rust execution cannot call either.
        names = sorted(certificate.AXIOMS) + ['Entry.derive', 'Entry.prepare', 'raw', 'Blake3.blake3', 'witness']
        ids = {n: i for i, n in enumerate(names, 1)}
        rows = [{'meta': {'lean': {'version': '4.36.0', 'githash': certificate.LEAN},
                          'format': {'version': '3.1.0'}}}]
        rows.extend({'in': i, 'str': {'pre': 0, 'str': n}} for n, i in ids.items())
        rows.append({'ie': 0, 'sort': {}})
        for i, n in enumerate(('raw', 'Blake3.blake3', 'witness', 'Entry.prepare'), 1):
            rows.append({'ie': i, 'const': {'name': ids[n]}})
        rows.extend([{'ie': 5, 'app': {'fn': 1, 'arg': 2}}, {'ie': 6, 'app': {'fn': 3, 'arg': 4}}])
        for n in certificate.AXIOMS:
            rows.append({'axiom': {'name': ids[n], 'type': 0}})
        for n, value in [('raw', 0), ('Blake3.blake3', 0), ('witness', 5)]:
            rows.append({'thm' if n == 'witness' else 'def': {'name': ids[n], 'value': value, 'type': 0}})
        with tempfile.TemporaryDirectory() as tmp, patch.multiple(
            certificate, PROOF_PATHS={'Entry.derive': ('Entry.prepare', 'Blake3.blake3')},
            CODE_PATHS={'Entry.prepare': ('raw',)},
        ):
            path = Path(tmp) / 'fake.ndjson'
            def inspect(code, statement):
                extra = [{'def': {'name': ids['Entry.prepare'], 'type': 0, 'value': code}},
                         {'thm': {'name': ids['Entry.derive'], 'type': 0, 'value': statement}}]
                path.write_text(''.join(json.dumps(r) + '\n' for r in rows + extra))
                return certificate.inspect(path, ['Entry.derive'], ['Entry.prepare', 'raw'])
            self.assertEqual(inspect(1, 6)['execution_paths'], 1)
            # A separate root (the checked programs on Arm) must reach
            # its own dependencies, even if Entry.derive already uses them.
            with patch.multiple(certificate, ARM_PATHS={'witness': ('raw',)}, ARM_CODE_PATHS={}):
                roots = ['Entry.derive', 'witness']
                self.assertEqual(certificate.inspect(path, roots, ['Entry.prepare', 'raw'])['proof_paths'], 3)
                certificate.ARM_PATHS['witness'] = ('Entry.prepare',)
                with self.assertRaisesRegex(AssertionError, 'witness: missing dependency paths'):
                    certificate.inspect(path, roots, ['Entry.prepare', 'raw'])
            for code, proof in [(0, 6), (3, 6), (5, 6), (1, 3), (1, 4)]:
                with self.assertRaises(AssertionError):
                    inspect(code, proof)

    def test_both_kernels_must_accept_the_same_bytes(self):
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, {'LEANBIN': td, 'LEAN_PATH': '/wrong'}):
            root = Path(td)
            tools = ('leanchecker', 'leanchecker-paranoid')
            for name in tools:
                (root / name).write_bytes(name.encode())
            proof = root / 'proof.ndjson'
            def attempt(problem):
                proof.write_bytes(b'original')
                calls = []
                def run(cmd, **kwargs):
                    name = Path(cmd[-3]).name
                    calls.append(name)
                    self.assertNotIn('LEAN_PATH', kwargs['env'])
                    self.assertEqual(cmd[-1], proof.resolve())
                    if name == tools[1]:
                        if problem == 'timeout':
                            raise subprocess.TimeoutExpired(cmd, 1)
                        if problem == 'changed':
                            proof.write_bytes(b'changed')
                        if problem == 'refused':
                            return 'not accepted'
                    return 'Lean default kernel accepts the solution\n'
                with patch.object(certificate, 'inspect', return_value={}), patch.object(subprocess, 'check_output', run):
                    record = certificate.replay(proof, sha256(b'original').hexdigest(), ['t'], ['d'])
                return calls, record
            calls, record = attempt(None)
            self.assertEqual(calls, list(tools))
            self.assertEqual(record['checkers'], {name: sha256(name.encode()).hexdigest() for name in tools})
            for fault in ('timeout', 'changed', 'refused'):
                with self.assertRaises((subprocess.TimeoutExpired, AssertionError)):
                    attempt(fault)

    def test_lean_cache_must_include_both_checkers(self):
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            root = base / ('lean-' + run.LEAN_VERSION)
            tools = root / 'bin'
            tools.mkdir(parents=True)
            (root / '.verified-sha256').write_text('digest')
            for name in ('lean', 'leanexport', 'leanchecker', 'leanchecker-paranoid'):
                (tools / name).touch()
            with patch.object(subprocess, 'check_output', return_value=run.LEAN_COMMIT), \
                 patch.object(run, 'download_verified', side_effect=RuntimeError('refresh')):
                self.assertEqual(run.ensure_lean(base, 'test.tar.zst', 'digest'), tools)
                (tools / 'leanchecker-paranoid').unlink()
                with self.assertRaisesRegex(RuntimeError, 'refresh'):
                    run.ensure_lean(base, 'test.tar.zst', 'digest')

    def test_each_entry_fault_needs_its_own_disagreement(self):
        seen = set()
        for arm, suite in ((True, controls), (False, x86_controls)):
            cases = entry_faults.cases(arm)
            self.assertEqual(len(cases), 15 if arm else 7)
            for case in cases:
                name, file, old, new, profile, target = case
                self.assertEqual(suite.CASES.count(case), 1, name)
                self.assertNotEqual(old, new)
                self.assertEqual((API.parents[2] / 'src' / file).read_text().count(old), 1, name)
                tag = name.rsplit('-', 1)[1]
                seen.add(tag)
                line = f'{target}.lean:42:1: error: unsolved goals'
                lhs, rhs, *ctx = entry_faults.GOALS[tag]
                cases_needed = ['keyed', 'prepared', 'context'] if tag == 'scratch' else ['test']
                msg = '\n'.join(f'{line}\ncase {case_name}\n' + '\n'.join(ctx) + f'\n⊢ {lhs} =\n  {rhs}'
                                for case_name in cases_needed)
                with self.subTest(name=name), patch.object(suite, 'check_mutation') as mock, patch('builtins.print'):
                    mock.return_value = (line, msg)
                    suite.reject(None, *case)
                    with self.assertRaises(AssertionError):
                        entry_faults.require(name, 'release' if profile == 'dev' else 'dev', line, msg)
                    for bad in [msg.replace(lhs, 'other', 1), msg.replace(rhs, 'other', 1),
                                msg.replace('⊢ ', 'note '), msg.replace('⊢ ', '⊢ True\nHint: '),
                                msg.replace(' =\n  ' + rhs, ' ' + rhs + ' =\n  other'),
                                msg.replace(' =\n  ', ' =\n  other'), msg + '\n' + msg,
                                *(msg.replace(hyp, '') for hyp in ctx),
                                *([msg.replace('case context', 'case keyed')] if tag == 'scratch' else [])]:
                        mock.return_value = (line, bad)
                        with self.assertRaises(AssertionError):
                            suite.reject(None, *case)
        self.assertEqual(seen, set(entry_faults.GOALS))

    def test_claim_control_needs_the_two_orders_in_one_goal(self):
        line = 'Initialize.lean:103:23: error: unsolved goals'
        run = 'let _ ← self_test.run'
        moved, expected = f'{run}\n      claim', f'claim\n    {run}'

        def check_order(left, right):
            goal = (f'{line}\n⊢ (do\n      {left}\n      complete\n      ok (done ())) =\n'
                    f'    do\n    {right}\n    complete\n    ok (done ())')
            entry_faults.require('arm-entry-claim', 'dev', line, goal)

        check_order(moved, expected)
        for wrong in (expected, run, 'claim', 'claim ' + moved, moved + ' claim'):
            with self.assertRaises(AssertionError):
                check_order(wrong, expected)
        with self.assertRaises(AssertionError):
            check_order(moved, moved)

    def test_empty_tag_rejection_cannot_borrow_the_panic_from_the_guard(self):
        line = 'Publication.lean:85:49: error: unsolved goals'
        read = 'read : Runtime.startup.read { initial := 0#u16 } core.sync.atomic.Ordering.Relaxed = ok (slot hi 0#u8)'
        goal = (f'{line}\n{read}\n⊢ (do\n  let code1 ← if slot hi 0#u8 = 0#u16 then fail Error.panic else ok 0#u8\n'
                '  core.intrinsics.transmute platform.Platform code1) =\n  fail Error.panic')
        name = 'arm-entry-premature'
        entry_faults.require(name, 'dev', line, goal)
        for bad in (goal.replace('0#u16 then', '1#u16 then'), goal.replace('else ok 0#u8', 'else ok 6#u8'),
                    goal.replace('  fail Error.panic', '  fail Error.undef'),
                    goal.replace('  fail Error.panic', '  other\nHint: fail Error.panic')):
            with self.assertRaises(AssertionError):
                entry_faults.require(name, 'dev', line, bad)

    def test_power_guards_and_ring_require_actual_disagreements(self):
        # None of these three controls may pass on a stuck tactic.
        for suite, name, module, blocks in (
            (x86_controls, 'level_of_pow2', 'Helpers',
             ['⊢ core.num.U64.trailing_zeros 3#u64 = fail Error.assertionFailure']),
            (extra_controls, 'level_of_skip_power_of_two', 'TreeAlgebra',
             ['hq : len / 1024#u64 = ok q\ncheck : core.num.U64.is_power_of_two q = ok false\n'
              '⊢ core.num.U64.trailing_zeros q = fail Error.assertionFailure']),
            (threads_controls, 'index_ring_is_empty_inverted', 'Wire',
             ['empty : r.len = 0#u32\n⊢ ok (0#u32 != 0#u32) = ok true',
              'empty : ¬r.len = 0#u32\n⊢ ok (r.len != 0#u32) = ok false']),
        ):
            with self.subTest(name=name):
                case, = [case for case in suite.CASES if case[0] == name]
                self.assertIn(module, case[-2:])
                header = module + '.lean:40:1: error: '
                line = header + 'unsolved goals'
                correct = ''.join(line + '\n' + block + '\n' for block in blocks)
                accept = control_result.require_rejection
                self.assertEqual(accept(name, module, 1, correct), line)
                bad = [line + '\n⊢ True', correct.replace('⊢ ', '⊢ True\nHint: '), correct + correct,
                       header + '`simp` made no progress', correct.replace(' = ', ' = other', 1)]
                if len(blocks) > 1:
                    bad += [line + '\n' + b for b in blocks]
                for old, new in [('3#u64', '4#u64'), ('fail', 'ok'), ('false', 'true'),
                                 ('!=', '=='), ('1024#u64', '512#u64'), ('⊢ ok', '⊢ otherok')]:
                    if old in correct:
                        bad.append(correct.replace(old, new))
                for wrong in bad:
                    with self.assertRaises(AssertionError, msg=wrong):
                        accept(name, module, 1, wrong)

    def test_shadowed_names_only_in_expected_functions(self):
        for arm in (True, False):
            platform = b'def hash_serial_from\n' + '  let t ← platform.Sme2Turn.take platform (n >= start)\n'.encode()
            platform += '  let p ← platform.Sme2Turn.impl.platform t\n'.encode() * (2 if arm else 1)
            keys = b'def Mode.key_and_flags\n' + '  let k ← domain.Domain.impl.key domain\n'.encode()
            keys += '  let f ← domain.Domain.impl.flags domain\n'.encode()
            other = b'def unaffected\n' + '  let a ← domain.Domain.impl.key s.domain\n'.encode()
            other += '  let b ← platform.Sme2Turn.impl.platform turn\n'.encode()
            before = b'namespace actual_api\nplatform.Platform.compress_in_place platform '
            before += b'\n\ndef platform.Sme2Turn.take\n  (platform : platform.Platform) (sme2_sized : Bool) :\n  Result platform.Sme2Turn'
            if arm:
                before += (' := do\n  let b ← platform.SME2_BUSY\n\ndef self_test.run : Result Std.Usize := do\n'
                           '  let (platform, checked) ← self_test.run_checks\n  platform.Platform.record platform\n'
                           '  ok checked').encode()
            raw = b'\n\n'.join([before, platform, keys, other])
            bound = block.services(raw, arm)
            self.assertEqual(bound.count(b'variable [host : Runtime]'), 1)
            self.assertEqual(bound.count(b'actual_api.platform.'), 7 if arm else 4)
            if arm:
                self.assertIn(b'actual_api.platform.Platform.record platform', bound)
            self.assertIn(b'Result actual_api.platform.Sme2Turn', bound)
            self.assertEqual(bound.count(b'actual_api.platform.SME2_BUSY'), int(arm))
            self.assertEqual(bound.count(b'actual_api.domain.'), 2)
            self.assertTrue(bound.endswith(other))
            self.assertIn(b'platform (n >= start)', bound)
            self.assertIn(b'[hot : RootCalls]', bound)
            for fault in (bound, raw + b'\n\n' + keys, raw.replace(platform, b''),
                          raw.replace(b'def platform.Sme2Turn.take', b'def unrelated'),
                          raw.replace(b'sme2_sized : Bool', b'other : Bool'),
                          raw.replace(b'impl.flags', b'flags'), raw.replace(b'compress_in_place', b'compress')):
                with self.assertRaises(AssertionError):
                    block.services(fault, arm)

    def test_no_elision_of_other_prefetch_operations(self):
        wrapping = '    let i2 ← lift (Std.Usize.wrapping_add CHUNK_LEN 1#usize)\n'
        addition = '    let _ ← CHUNK_LEN + 1#usize\n'
        self.assertEqual(check.prefetch_delta(addition + wrapping, wrapping), wrapping)
        for d, r in ((wrapping, wrapping), (addition + wrapping, addition + wrapping),
                     (addition * 2 + wrapping, wrapping), (addition + wrapping, wrapping.replace('1#', '2#')),
                     (addition.replace('1#', '2#') + wrapping, wrapping), (addition + '\n' + wrapping, wrapping)):
            with self.assertRaises(AssertionError):
                check.prefetch_delta(d, r)

    def test_native_boundaries_match_each_target(self):
        with tempfile.TemporaryDirectory() as folder:
            d = Path(folder) / 'src'
            d.mkdir()
            for name in ('lib.rs', 'platform.rs', 'ffi_chunk_root.rs'):
                (d / name).write_bytes((API.parents[2] / 'src' / name).read_bytes())
            for arm in (True, False):
                block.review_calls(d.parent, arm)
                entry = ('lib.rs', 'fn prefetch_cold(') if arm else ('ffi_chunk_root.rs', 'fn chunk_root(')
                for name, start in (entry, ('platform.rs', 'impl Drop for Sme2Turn {')):
                    path = d / name
                    original = path.read_text()
                    path.write_text(original.replace(start, start + ' '))
                    with self.assertRaisesRegex(AssertionError, 'review native boundary'):
                        block.review_calls(d.parent, arm)
                    path.write_text(original)


if __name__ == '__main__':
    unittest.main()
