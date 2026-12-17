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
        self.assertFalse({'chunk_root::chunk_root', 'chunk_root::chunk_root_partial'} & x86_check.CUTS.keys())
        self.assertEqual(x86_check.HOT, {'chunk_root::pad_block': 'chunk_root.pad_block',
                                         'chunk_root::call': 'chunk_root.call'})
        self.assertTrue({'core.slice.Slice.split_last', 'core.option.Option.filter',
                         block.SLOT + '.Insts.CoreCloneClone.clone'} <= x86_check.MODELS)
        self.assertEqual(set(x86_check.PENDING), {'tree::_::chunks', 'hash_many_rounded'})
        self.assertEqual(x86_check.LOCAL_MODELS, {'stack_vec::_::as_slice': 'stack_vec.StackVec.as_slice'})
        self.assertEqual(x86_check.OPAQUE, x86_check.CUTS | x86_check.LOCAL_MODELS)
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

    def test_x86_chunk_runs_the_filter_and_both_arms(self):
        for module in ('Chaining', 'ChunkProgram', 'ChunkSteps', 'Blocks', 'Single', 'Short'):
            self.assertIn(module, x86_check.MODULES)
            self.assertEqual(module in x86_check.X86_OWN, module in ('Blocks', 'Single', 'Short'))
        self.assertIn('ChunkProgram.checked', x86_check.CLAIMS)
        self.assertIs(x86_check.c1, check.c1)
        for name in ('refused', 'split', 'direct', 'padded', 'value', 'agreement', 'kernel_iff', 'realized'):
            self.assertEqual(x86_check.CLAIMS['X86Chunk.' + name], [])
        for name in ('plain', 'keyed', 'context', 'paired', 'derive'):
            self.assertEqual(x86_check.CLAIMS['X86Chunk.' + name],
                             ['detected platform', 'X86Chunk.Kernel', 'X86Chunk.Padding if needed'])
        self.assertTrue(certificate.X86_PATHS.keys() <= x86_check.CLAIMS.keys())
        self.assertTrue(certificate.X86_CODE_PATHS.keys() <= set(x86_check.REQUIRED))
        self.assertIn('X86Chunk.root', certificate.X86_PATHS['Backend.serial'])
        self.assertIn('Entry.first', certificate.X86_PATHS['X86Chunk.derive'])
        self.assertIn('X86Chunk.kernel_iff', certificate.X86_PATHS['X86Chunk.root'])
        self.assertIn('X86Chunk.agreement', certificate.X86_PATHS['X86Chunk.kernel_iff'])
        for name in ('ChunkProgram.checked', 'ChunkProgram.run_standard', 'ChunkProgram.leading'):
            self.assertIn(name, certificate.X86_PATHS['X86Chunk.agreement'])
            self.assertIn(name, certificate.ARM_PATHS['ChunkKernel.agreement'])
        root = 'actual_api.chunk_root.chunk_root'
        partial = root + '_partial'
        deps = certificate.X86_CODE_PATHS[root]
        self.assertTrue({'actual_api.core.slice.Slice.split_last', 'actual_api.core.option.Option.filter',
                         'actual_api.chunk_root.call', partial} <= set(deps))
        self.assertTrue(any(n.startswith(root + '.closure.') and n.endswith('.call_once') for n in deps))
        self.assertTrue({'actual_api.chunk_root.pad_block', 'actual_api.chunk_root.call'} <=
                        set(certificate.X86_CODE_PATHS[partial]))

    def test_x86_startup_is_translated_and_shared_with_arm(self):
        # Detection is code, not a service. The self-test worker stays a reply, as on Arm64.
        self.assertIn('initialize', x86_check.ROOTS)
        self.assertNotIn('platform::_::detect', x86_check.CUTS)
        self.assertEqual(x86_check.CUTS['self_test::run_checks'], block.CUTS['self_test::run_checks'])
        self.assertEqual(x86_check.CUTS['self_test::_::drop'], block.GUARD)
        self.assertTrue(block.STARTUP <= x86_check.MODELS)
        self.assertNotIn('core.intrinsics.transmute', x86_check.MODELS)
        for module in ('Publication', 'Initialize', 'Started'):
            self.assertIn(module, x86_check.MODULES)
            self.assertIn(module, check.MODULES)
            self.assertEqual(module in x86_check.X86_OWN, module == 'Started')
        self.assertLess(x86_check.MODULES.index('Publication'), x86_check.MODULES.index('Kernel'))
        launch = {n for n in check.CLAIMS if n.startswith('Launch.')}
        self.assertEqual(launch, {n for n in x86_check.CLAIMS if n.startswith('Launch.')})
        self.assertEqual(len(launch), 16)
        self.assertTrue(all(check.CLAIMS[n] == x86_check.CLAIMS[n] == [] for n in launch - {'Launch.short', 'Launch.long'}))
        # Every length after startup: the worker bundle on the published runtime, and no detection premise.
        self.assertEqual(check.CLAIMS['Launch.long'], ['Serial.Lower after startup', 'Serial.Prefetch'])
        self.assertEqual(x86_check.CLAIMS['Launch.long'], ['Serial.Lower after startup'])
        self.assertTrue({'Launch.deliver_at', 'Launch.after', 'Launch.published', 'Entry.plain', 'Entry.hash_with'}
                        <= set(certificate.STARTUP_PATHS['Launch.long']))
        self.assertEqual(x86_check.CLAIMS['Launch.short'], ['X86Chunk.Kernel', 'X86Chunk.Padding if needed'])
        self.assertTrue({'Launch.invoke', 'actual_api.initialize', 'actual_api.platform.Platform.detect'}
                        <= set(x86_check.REQUIRED))
        for paths in (certificate.ARM_PATHS, certificate.X86_PATHS):
            self.assertTrue(certificate.STARTUP_PATHS.items() <= paths.items())
            self.assertTrue({'Launch.invoke', 'Launch.first', 'Launch.published'} <= set(paths['Launch.short']))
        self.assertTrue({'X86Chunk.plain', 'X86Chunk.keyed', 'X86Chunk.derive', 'Launch.deliver'}
                        <= set(certificate.X86_PATHS['Launch.short']))
        for code in (certificate.ARM_CODE_PATHS, certificate.X86_CODE_PATHS):
            self.assertTrue(certificate.STARTUP_CODE_PATHS.items() <= code.items())
            self.assertIn('actual_api.platform.Platform.detect', code['actual_api.convenience.hash'])
        # The shared names must not make an x86-64 export look like Arm64, or the reverse.
        self.assertEqual(certificate.families(x86_check.CLAIMS, x86_check.REQUIRED), (False, True))
        self.assertEqual(certificate.families(check.CLAIMS, check.REQUIRED), (True, False))
        self.assertEqual(certificate.families(launch, ['Launch.invoke']), (False, False))
        with self.assertRaisesRegex(AssertionError, 'both families'):
            certificate.families({'Serial.short': [], 'X86Chunk.plain': []}, [])

    def test_execution_cannot_use_a_chunk_reference_or_witness(self):
        # Reach the required definition *and* a disallowed callee. Do not
        # finish the search early when the required edge is found.
        for wrong in ('X86Chunk.exampleCalls', 'X86Chunk.compress', 'Walk.digest', 'Stream.Chunk.chainBlocks',
                      'ChunkProgram.run', 'ChunkKernel.compress'):
            names = {1: wrong, 2: 'required'}
            bodies = {'entry': (0, 0), wrong: (0, -1), 'required': (0, -1)}
            edges = [-3, -4, -1]
            with self.subTest(wrong=wrong), self.assertRaisesRegex(AssertionError, wrong):
                certificate.require_paths(names, dict.fromkeys(bodies, 'def'), bodies, edges,
                                          {'entry': ('required',)}, code=True)

    def test_only_the_arm_monitor_may_name_the_result_byte_conversion(self):
        # `Launch.invoke` ends with `Walk.byte`. The exception is one root and
        # one name: its body is searched, and no other root or `Walk` name passes.
        def search(root, callee, inner):
            names = {1: callee, 2: 'required', 3: inner}
            bodies = {root: (0, 0), callee: (0, -5), 'required': (0, -1), inner: (0, -1)}
            return certificate.require_paths(names, dict.fromkeys(bodies, 'def'), bodies, [-3, -4, -1],
                                             {root: ('required',)}, code=True)
        self.assertEqual(certificate.RESULT_BYTE, ('Launch.invoke', 'Walk.byte'))
        self.assertEqual(search('Launch.invoke', 'Walk.byte', 'UInt8.ofBitVec'), 1)
        for root, callee, inner, wrong in (('Launch.invoke', 'Walk.byte', 'Blake3.hash', 'Blake3.hash'),
                                           ('Launch.invoke', 'Walk.bytes', 'UInt8.ofBitVec', 'Walk.bytes'),
                                           ('Launch.invoke', 'Walk.digest', 'UInt8.ofBitVec', 'Walk.digest'),
                                           ('actual_api.convenience.hash', 'Walk.byte', 'UInt8.ofBitVec', 'Walk.byte')):
            with self.subTest(root=root, callee=callee, inner=inner), self.assertRaisesRegex(AssertionError, wrong):
                search(root, callee, inner)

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
            # For x86 keep both the common and the additional targets of
            # Entry.derive. A proof-only edge cannot satisfy the code check.
            with patch.multiple(certificate, PARTIAL='raw', X86_CODE_PATHS={'raw': ('Blake3.blake3',)},
                                X86_PATHS={'Entry.derive': ('witness',)}):
                with self.assertRaisesRegex(AssertionError, 'raw: missing dependency paths'):
                    inspect(1, 6)
                certificate.X86_CODE_PATHS.clear()
                self.assertEqual(inspect(1, 6)['proof_paths'], 3)
                with self.assertRaisesRegex(AssertionError, 'Entry.derive: missing dependency paths'):
                    inspect(1, 3)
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
            self.assertEqual(len(cases), 15 if arm else 14)
            # Both families run the seven startup faults. Only the one that plants a platform names its own.
            startup = [[c[1:] for c in entry_faults.cases(a)[5:12]] for a in (True, False)]
            self.assertEqual(startup[1], [tuple(entry_faults.family(part, False) for part in c) for c in startup[0]])
            self.assertEqual([a != b for a, b in zip(*startup)].count(True), 1)
            for case in cases:
                name, file, old, new, profile, target = case
                self.assertEqual(suite.CASES.count(case), 1, name)
                self.assertNotEqual(old, new)
                self.assertEqual((API.parents[2] / 'src' / file).read_text().count(old), 1, name)
                tag = name.rsplit('-', 1)[1]
                seen.add(tag)
                line = f'{target}.lean:42:1: error: unsolved goals'
                lhs, rhs, *ctx = (entry_faults.family(term, arm) for term in entry_faults.GOALS[tag])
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

    def test_x86_caller_rejects_unrelated_or_incomplete_goals(self):
        cases = [case for case in x86_controls.CASES if case[0].startswith('x86-chunk-')]
        self.assertEqual({c[0].removeprefix('x86-chunk-') for c in cases},
                         {'filter', 'blocks', 'full', 'partial', 'pad', 'length', 'key', 'flags', 'bounds'})
        line = 'Blocks.lean:54:83: error: unsolved goals'
        for case in cases:
            name, file, old, new, profile, module = case
            self.assertEqual(module, 'Blocks')
            self.assertEqual((API.parents[2] / 'src' / file).read_text().count(old), 1, name)
            self.assertNotEqual(old, new)
            with self.subTest(name=name), patch.object(x86_controls, 'check_mutation') as run, patch('builtins.print'):
                run.return_value = line, line + '\n⊢ RootCalls.kernel p pre key b 64#u8 f = fail Error.assertionFailure'
                with self.assertRaises(AssertionError):
                    x86_controls.reject(None, *case)
                tag = name.removeprefix('x86-chunk-')
                lhs, rhs, facts = x86_controls.CHUNK_GOALS[tag]
                msg = ''.join(f'{line}\n{fact}\n⊢ {lhs} =\n  {rhs}\n' for fact in facts)
                run.return_value = line, msg
                x86_controls.reject(None, *case)
                with self.assertRaises(AssertionError):
                    x86_controls.handoff_failure(name, 'release' if profile == 'dev' else 'dev', line, msg)
                for bad in [msg.replace(lhs, 'other', 1), msg.replace(rhs, 'other', 1), msg + msg,
                            msg.replace('⊢ ', '⊢ True\nHint: '), msg + 'Blocks.lean:2:3: error: This simp argument is unused:\n⊢ False',
                            msg.replace(' =\n  ', ' =\n  other '), *(msg.replace(f, '') for f in facts if f)]:
                    run.return_value = line, bad
                    with self.assertRaises(AssertionError):
                        x86_controls.reject(None, *case)

    def test_empty_tag_rejection_cannot_borrow_the_panic_from_the_guard(self):
        line = 'Publication.lean:85:49: error: unsolved goals'
        read = 'read : Runtime.startup.read { initial := 0#u16 } core.sync.atomic.Ordering.Relaxed = ok (slot hi 0#u8)'
        goal = (f'{line}\n{read}\n⊢ (if slot hi 0#u8 = 0#u16 then fail Error.panic else ok platform.Platform.NEON) =\n'
                '  fail Error.panic')
        name = 'arm-entry-premature'
        entry_faults.require(name, 'dev', line, goal)
        for bad in (goal.replace('0#u16 then', '1#u16 then'), goal.replace('else ok platform.Platform.NEON', 'else ok platform.Platform.SME2'),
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
                       header + '`simp` made no progress', correct.replace(' = ', ' = other', 1),
                       '⊢ other = true\n' + correct,
                       correct + header + 'This simp argument is unused:\n⊢ other = true\n']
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
            before += (' := do\n  let b ← platform.SME2_BUSY' if arm else ' := do\n  ok ()').encode()
            before += ('\n\ndef self_test.run : Result Std.Usize := do\n'
                       '  let (platform, checked) ← self_test.run_checks\n  platform.Platform.record platform\n'
                       '  ok checked').encode()
            raw = b'\n\n'.join([before, platform, keys, other])
            bound = block.services(raw, arm)
            self.assertEqual(bound.count(b'variable [host : Runtime]'), 1)
            self.assertEqual(bound.count(b'actual_api.platform.'), 7 if arm else 5)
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
            for name in ('lib.rs', 'platform.rs', 'ffi_chunk_root.rs', 'trace.rs', 'ffi_sse41.rs', 'ffi_avx512.rs', 'stack_vec.rs'):
                (d / name).write_bytes((API.parents[2] / 'src' / name).read_bytes())
            file = 'ffi_chunk_root.rs'
            for arm in (True, False):
                block.review_calls(d.parent, arm)
                entries = [('lib.rs', 'fn prefetch_cold(')] if arm else [
                    (file, 'fn pad_block'), (file, 'fn load_under_16('), (file, 'fn call('),
                    (file, 'unsafe extern "sysv64"'), ('trace.rs', 'pub(crate) fn ran_kernel('),
                    *((f'ffi_{isa}.rs', start) for isa in ('sse41', 'avx512') for start in (
                        'pub unsafe fn compress_in_place(', f'pub fn blake3_servil_compress_in_place_{isa}(cv: *mut u32')),
                    ('stack_vec.rs', 'buf: [MaybeUninit<T>; N],'), ('stack_vec.rs', 'unsafe { slice::from_raw_parts(')]
                for name, start in [*entries, ('platform.rs', 'impl Drop for Sme2Turn {')]:
                    path = d / name
                    original = path.read_text()
                    self.assertEqual(original.count(start), 1)
                    path.write_text(original.replace(start, start + ' '))
                    with self.assertRaisesRegex(AssertionError, 'review native boundary'):
                        block.review_calls(d.parent, arm)
                    path.write_text(original)
            # The extraction, not the native-source fingerprint, must reject
            # changes to the actual caller, including the cutoff and filter.
            path = d / file
            path.write_text(path.read_text().replace('rem.is_empty()', '!rem.is_empty()'))
            block.review_calls(d.parent, arm=False)

    def test_x86_kernel_pins_match_the_actual_prover_and_code(self):
        inputs = x86_check.inputs(x86_check.ROOT)
        for name in ('tools/verify/prove_x86.py', 'tools/verify/x86.py', 'tools/verify/lean/compress.json',
                     'tools/verify/c1.py', 'tools/verify/prove_hybrid.py', 'tools/verify/workers.py',
                     'c/blake3_chunk_root_x86-64_unix.S'):
            self.assertIn(name, inputs)
            with self.assertRaisesRegex(AssertionError, 'review native evidence'):
                block.reviewed(x86_check.ROOT, inputs | {name: 'changed'}, arm=False)
        block.reviewed(x86_check.ROOT, inputs, arm=False)


if __name__ == '__main__':
    unittest.main()
