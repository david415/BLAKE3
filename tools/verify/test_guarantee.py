"""The guarantee report reads statements only and cannot drop a premise."""
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

API = Path(__file__).resolve().parent / 'api'
sys.path.insert(0, str(API))
import check
import guarantee
import run as api_run
import x86_check


def export(folder, theorems):
    """theorems: {name: (constants in the statement, constants only in the proof)}."""
    rows, names, exprs = [{'meta': {}}], {'': 0}, []

    def name(text):
        pre = 0
        for i, part in enumerate(text.split('.')):
            key = '.'.join(text.split('.')[:i+1])
            if key not in names:
                names[key] = len(names)
                rows.append({'in': names[key], 'str': {'pre': pre, 'str': part}})
            pre = names[key]
        return pre

    def term(constants):
        ids = []
        for c in constants:
            exprs.append({'ie': len(exprs), 'const': {'name': name(c), 'us': []}})
            rows.append(exprs[-1])
            ids.append(len(exprs) - 1)
        top = ids[0]
        for i in ids[1:]:
            exprs.append({'ie': len(exprs), 'app': {'fn': top, 'arg': i}})
            rows.append(exprs[-1])
            top = len(exprs) - 1
        return top

    for theorem, (stated, proved) in theorems.items():
        rows.append({'thm': {'name': name(theorem), 'type': term(stated), 'value': term(proved)}})
    path = Path(folder) / 'proof.ndjson'
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(''.join(json.dumps(r) + '\n' for r in rows))
    return path


HASH, SPEC = 'actual_api.convenience.hash', 'Blake3.hash'


class GuaranteeTests(unittest.TestCase):
    def test_a_result_must_state_both_the_function_and_the_specification(self):
        with tempfile.TemporaryDirectory() as td:
            claims = {'A.result': ['C1'], 'A.proof_only': [], 'A.no_spec': [], 'A.no_function': [], 'A.type_only': []}
            path = export(td, {'A.result': ([HASH, SPEC], ['Nat']), 'A.proof_only': (['Nat'], [HASH, SPEC]),
                               'A.no_spec': ([HASH], [SPEC]), 'A.no_function': ([SPEC], [HASH]),
                               'A.type_only': (['actual_api.Hash', SPEC], ['Nat'])})
            found = guarantee.statements(path, claims)
            self.assertEqual(found['A.proof_only'], {'Nat'})
            self.assertEqual(guarantee.results(found, claims), [('A.result', ['convenience.hash'], ['hash'], ['C1'])])
            with self.assertRaisesRegex(AssertionError, 'A.missing'):
                guarantee.statements(path, {'A.missing': []})

    def test_premises_expand_and_none_is_dropped(self):
        checked, assumed = guarantee.classify(['Serial.Lower', 'Serial.Prefetch if cold'], 'aarch64', {'arm-chunk'})
        self.assertEqual(set(checked), {'ChunkKernel.Calls false', 'C1'})
        self.assertEqual(set(assumed), {'Ready', 'HashAll.Available', 'Walk.Batches', 'Serial.Prefetch'})
        # The in-place kernel premises need the Arm64 archive check of the same run.
        for label in ('C1', 'C1u'):
            self.assertEqual(list(guarantee.classify([label], 'aarch64', {'arm-chunk'})[0]), [label])
            self.assertIn('needs --arm-chunk', guarantee.classify([label], 'aarch64', {'x86-chunk'})[1][label])
        # Without the machine-code check of this run the kernel premise is an assumption.
        for ran in (set(),):
            checked, assumed = guarantee.classify(['ChunkKernel.Calls false'], 'aarch64', ran)
            self.assertEqual((checked, list(assumed)), ({}, ['ChunkKernel.Calls false']))
            self.assertIn('needs --arm-chunk', assumed['ChunkKernel.Calls false'])
        # x86-64 `Serial.Lower` abbreviates its own `HashAll.Inputs`. No Arm64 worker or SME2 turn.
        for label in ('HashAll.Inputs', 'Serial.Lower'):
            for ran in (set(), {'x86-chunk'}, {'arm-chunk', 'x86-chunk'}):
                self.assertEqual(guarantee.classify([label], 'x86', ran),
                                 ({'C1_x86 kernels': guarantee.PREMISES['C1_x86 kernels'][2]} if 'x86-chunk' in ran else {},
                                  {k: guarantee.PREMISES[k][-1] + (' (not checked in this run: needs --x86-chunk)'
                                                                  if k == 'C1_x86 kernels' else '')
                                   for k in ('Ready', 'wide_avx512 returns', 'Backend.OpenRows') +
                                   (() if 'x86-chunk' in ran else ('C1_x86 kernels',))}))
        # The other family's check discharges nothing, and its premises cannot appear.
        self.assertEqual(guarantee.classify(['ChunkKernel.Calls false'], 'aarch64', {'x86-chunk'})[0], {})
        self.assertEqual(guarantee.classify(['X86Chunk.Kernel', 'X86Chunk.Padding'], 'x86', {'arm-chunk'})[0], {})
        self.assertEqual(set(guarantee.classify(['X86Chunk.Laws'], 'x86', {'x86-chunk'})[0]),
                         {'X86Chunk.Kernel', 'X86Chunk.Padding'})
        self.assertEqual(set(guarantee.classify(['X86Chunk.Laws'], 'x86', set())[1]),
                         {'X86Chunk.Kernel', 'X86Chunk.Padding'})
        for family, label in (('x86', 'ChunkKernel.Calls false'), ('x86', 'HashAll.Available'), ('x86', 'C1'),
                              ('aarch64', 'X86Chunk.Kernel'), ('aarch64', 'X86Chunk.Padding'),
                              ('aarch64', 'C1_x86'), ('aarch64', 'detected platform')):
            with self.subTest(family=family, label=label), self.assertRaisesRegex(AssertionError, 'not a premise of the'):
                guarantee.classify([label], family, {'arm-chunk', 'x86-chunk'})
        self.assertIn('HashAll.Pairs', guarantee.classify(['HashAll.Inputs'], 'aarch64', set())[1])
        with self.assertRaisesRegex(AssertionError, 'New.Premise'):
            guarantee.classify(['C1', 'New.Premise'], 'aarch64', set())

    def test_the_x86_startup_result_assumes_no_detection(self):
        premises = x86_check.CLAIMS['Launch.short']
        # With the archive check of the same run nothing is left to assume.
        self.assertEqual(guarantee.classify(premises, 'x86', {'x86-chunk'}),
                         ({k: guarantee.PREMISES[k][2] for k in ('X86Chunk.Kernel', 'X86Chunk.Padding')}, {}))
        self.assertNotIn('detected platform', guarantee.classify(premises, 'x86', set())[1])
        self.assertEqual(guarantee.classify(check.CLAIMS['Launch.short'], 'aarch64', {'arm-chunk'})[1], {})
        # `Launch.long` supplies the bundle's `ready` field itself, so the report must not list it.
        for family, driver, ran in (('aarch64', check, {'arm-chunk'}), ('x86', x86_check, {'x86-chunk'})):
            checked, assumed = guarantee.classify(driver.CLAIMS['Launch.long'], family, ran)
            self.assertFalse({'Ready', 'detected platform'} & (checked.keys() | assumed.keys()))
            before = guarantee.classify(driver.CLAIMS['Entry.plain'], family, ran)
            self.assertEqual(set(before[1]) - set(assumed), {'Ready'})
            self.assertEqual(before[0], checked)

    def test_every_declared_premise_is_classified_and_bundles_close(self):
        for family, driver in (('aarch64', check), ('x86', x86_check)):
            for claim, premises in driver.CLAIMS.items():
                with self.subTest(family=family, claim=claim):
                    checked, assumed = guarantee.classify(premises, family, {'arm-chunk', 'x86-chunk'})
                    self.assertEqual(bool(premises), bool(checked or assumed))
                    self.assertTrue(all(guarantee.ONLY.get(k, family) == family for k in (*checked, *assumed)))
        self.assertLessEqual(guarantee.ONLY.keys(), guarantee.PREMISES.keys())
        for label, entry in guarantee.PREMISES.items():
            if isinstance(entry, dict):
                self.assertEqual(set(entry), {'aarch64', 'x86'}, label)
        for label, entry in guarantee.PREMISES.items():
            for e in (entry.values() if isinstance(entry, dict) else [entry]):
                self.assertIn(e[0], (guarantee.CHECKED, guarantee.BUNDLE, guarantee.ASSUMED, guarantee.CALLER), label)
                if e[0] == guarantee.CHECKED:
                    self.assertIn(e[1], (guarantee.ARM, guarantee.X86))

    def test_the_report_counts_open_results_and_can_require_none(self):
        with tempfile.TemporaryDirectory() as td:
            terms = {'Launch.short': ([HASH, SPEC], ['Nat']), 'Entry.plain': ([HASH, SPEC], ['Nat']),
                     'OneBlock.plain': ([HASH, SPEC], ['Nat']), 'Hot.hash': ([HASH, SPEC], ['Nat']),
                     'ChunkKernel.one': (['ChunkKernel.Calls', 'Hot.C1out'], ['Nat'])}
            for profile in ('dev', 'release'):
                export(Path(td) / 'aarch64' / profile, terms)
            saved = check.CLAIMS
            claims = {'Launch.short': ['ChunkKernel.Calls false'], 'Entry.plain': ['Serial.Lower'],
                      'OneBlock.plain': ['Ready', 'C1'], 'Hot.hash': ['Ready', 'C1out'],
                      'ChunkKernel.one': ['ChunkKernel.Calls true']}
            check.CLAIMS = claims
            try:
                lines, n, given = guarantee.report(td, 'aarch64', 'check.py', {'arm-chunk'})
                # Only `Entry.plain` keeps assumptions (the turn and the batch kernels). Two more
                # results need nothing but the caller's `initialize()`; `Launch.short` needs nothing.
                self.assertEqual((n, given), (1, 2))
                self.assertEqual(sum('STILL ASSUMED' in line for line in lines), 2)
                self.assertEqual(sum("the caller's obligation: Ready" in line for line in lines), 3)
                self.assertEqual(sum('checked against' in line for line in lines), 5)
                # `C1out` is reported through the theorem that derives it, as the worker contract.
                self.assertFalse(any('C1out' in line for line in lines))
                self.assertEqual(guarantee.report(td, 'aarch64', 'check.py', set())[1:], (4, 0))
                # The derivation must be a claimed theorem with exactly that premise, stating that conclusion.
                for wrong in ([], ['ChunkKernel.Calls false'], ['ChunkKernel.Calls true', 'C1']):
                    check.CLAIMS = {**claims, 'ChunkKernel.one': wrong}
                    with self.assertRaisesRegex(AssertionError, 'must derive C1out'):
                        guarantee.report(td, 'aarch64', 'check.py', {'arm-chunk'})
                check.CLAIMS = {k: v for k, v in claims.items() if k != 'ChunkKernel.one'}
                with self.assertRaisesRegex(AssertionError, 'must derive C1out'):
                    guarantee.report(td, 'aarch64', 'check.py', {'arm-chunk'})
                check.CLAIMS = claims
                scripts = {'aarch64': ('check.py',), 'hasher': ('hasher_check.py',)}
                with self.assertRaises(SystemExit), redirect_stdout(StringIO()):
                    guarantee.main(td, ['aarch64'], {'aarch64': {'arm-chunk'}}, scripts, require_closed=True)
                with self.assertRaisesRegex(AssertionError, 'entry suite'), redirect_stdout(StringIO()):
                    guarantee.main(td, ['hasher'], {'hasher': set()}, scripts)
                export(Path(td) / 'aarch64' / 'release', {**terms, 'ChunkKernel.one': (['ChunkKernel.Calls'], ['Hot.C1out'])})
                with self.assertRaisesRegex(AssertionError, 'does not state Hot.C1out'):
                    guarantee.report(td, 'aarch64', 'check.py', set())
                export(Path(td) / 'aarch64' / 'release', {**terms, 'Entry.plain': ([HASH], ['Nat'])})
                with self.assertRaisesRegex(AssertionError, 'different results'):
                    guarantee.report(td, 'aarch64', 'check.py', set())
            finally:
                check.CLAIMS = saved

    def test_the_callers_obligation_is_listed_apart_and_never_dropped(self):
        for family, label in (('aarch64', 'Ready'), ('x86', 'Ready'), ('x86', 'detected platform')):
            caller = {}
            self.assertEqual(guarantee.classify([label], family, set(), caller), ({}, {}))
            self.assertEqual(list(caller), [label])
            # Without a place to list it, it stays an assumption.
            self.assertEqual(list(guarantee.classify([label], family, set())[1]), [label])
        caller = {}
        checked, assumed = guarantee.classify(['Serial.Lower'], 'x86', {'x86-chunk'}, caller)
        self.assertEqual((set(checked), set(assumed), set(caller)),
                         ({'C1_x86 kernels'}, {'wide_avx512 returns', 'Backend.OpenRows'}, {'Ready'}))

    def test_the_driver_reports_only_the_machine_code_checks_it_ran(self):
        with tempfile.TemporaryDirectory() as td, ExitStack() as stack:
            root = Path(td).resolve()
            for name, value in (("host_key", ("Linux", "x86_64")), ("ensure_rust_toolchain", None),
                                ("ensure_lean", root), ("ensure_aeneas", root), ("ensure_cargo_cache", None),
                                ("ensure_gnu_timeout", None), ("run_suite", ("proof", 0, {"dev": "d", "release": "r"}))):
                stack.enter_context(patch.object(api_run, name, return_value=value))
            stack.enter_context(patch.object(api_run.subprocess, 'run'))
            report = stack.enter_context(patch.object(guarantee, 'main'))
            stack.enter_context(redirect_stdout(StringIO()))
            stack.enter_context(redirect_stderr(StringIO()))
            base = ['--toolchain-dir', td, '--jobs', '1', '--guarantee']
            arm, intel = {'arm-chunk'}, {'x86-chunk'}
            for i, (more, ran, closed) in enumerate((
                    (['--suite', 'aarch64'], {'aarch64': set()}, False),
                    (['--suite', 'aarch64', '--arm-chunk', '--require-closed'], {'aarch64': arm}, True),
                    (['--suite', 'x86-linux', '--x86-chunk'], {'x86-linux': intel}, False),
                    (['--suite', 'all-targets', '--arm-chunk'], {'aarch64': arm, 'x86-linux': set(), 'x86-macos': set()}, False),
                    (['--suite', 'all-targets', '--arm-chunk', '--x86-chunk'],
                     {'aarch64': arm, 'x86-linux': intel, 'x86-macos': intel}, False))):
                out = root / str(i)
                self.assertEqual(api_run.main([*base, *more, '--out-dir', str(out)]), 0)
                args = report.call_args.args
                self.assertEqual((args[0], {k: v for k, v in args[2].items() if k in ran}, args[4]), (out, ran, closed))
                self.assertFalse(any(v for k, v in args[2].items() if k not in ran))
            for invalid in (['--guarantee', '--suite', 'hasher'], ['--require-closed'], ['--guarantee', '--bootstrap-only']):
                with self.assertRaises(SystemExit):
                    api_run.main(['--toolchain-dir', td, *invalid])


if __name__ == '__main__':
    unittest.main()
