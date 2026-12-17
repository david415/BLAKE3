"""Unit and planted-fault tests for tools/verify/api/run.py."""
from __future__ import annotations

from contextlib import ExitStack, redirect_stderr, redirect_stdout
from hashlib import sha256
from importlib import import_module
from io import StringIO
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
API = REPO / "tools" / "verify" / "api"
sys.path.insert(0, str(API))
import run as api_run  # noqa: E402


class ApiRunnerTests(unittest.TestCase):
    def test_pinned_versions_match_check_drivers(self):
        drivers = sorted(p.name for p in API.glob("*check.py"))
        self.assertIn("stdio_check.py", drivers)
        for drv_name in drivers:
            src = (API / drv_name).read_text(encoding="utf-8")
            self.assertIn(f"RUST = '{api_run.RUST_COMMIT}'", src, f"RUST commit drift in {drv_name}")
            self.assertIn(f"LEAN = '{api_run.LEAN_COMMIT}'", src, f"LEAN commit drift in {drv_name}")
            self.assertIn(f"AENEAS = '{api_run.AENEAS_TAG}'", src, f"AENEAS tag drift in {drv_name}")

    def test_default_runs_each_driver_once_and_all_targets_includes_macos(self):
        default = api_run.resolve_suites("all")
        self.assertIn("stdio", default)
        self.assertCountEqual(
            [api_run.SUITES[s][0] for s in default],
            [p.name for p in API.glob("*check.py")],
        )
        self.assertCountEqual(api_run.resolve_suites("all-targets"), [*default, "x86-macos", "stream-x86-macos"])
        for s in api_run.SUITES:
            self.assertEqual(api_run.resolve_suites(s), [s])
        for s in ("x86-macos", "stream-x86-macos"):
            self.assertEqual(api_run.SUITES[s][1], "x86_64-apple-darwin")

    def test_chunk_checks_run_on_each_selected_release_and_propagate_failures(self):
        with tempfile.TemporaryDirectory() as td, ExitStack() as stack:
            # The driver resolves its output directory. macOS's default temporary
            # directory is a symbolic link, so compare resolved paths.
            root = Path(td).resolve()
            for name, value in (("host_key", ("Linux", "x86_64")), ("ensure_rust_toolchain", None),
                                ("ensure_lean", root), ("ensure_aeneas", root), ("ensure_cargo_cache", None),
                                ("ensure_gnu_timeout", None), ("run_suite", ("proof", 0, {"dev": "d", "release": "r"}))):
                stack.enter_context(patch.object(api_run, name, return_value=value))
            run = stack.enter_context(patch.object(api_run.subprocess, 'run'))
            stack.enter_context(redirect_stdout(StringIO()))
            stack.enter_context(redirect_stderr(StringIO()))
            linux, mac = 'x86-linux', 'x86-macos'
            targets = {linux: 'x86_64-unknown-linux-gnu', mac: 'x86_64-apple-darwin', 'aarch64': 'aarch64-apple-darwin'}
            args = ['--toolchain-dir', td, '--jobs', '1', '--x86-chunk']
            for choice, wanted in ((linux, [linux]), (mac, [mac]), ('all', [linux]),
                                   ('all-targets', ['aarch64', linux, mac])):
                out = root / choice
                more = ['--arm-chunk'] if 'aarch64' in wanted else []
                run.reset_mock()
                self.assertEqual(api_run.main([*args, '--suite', choice, '--out-dir', str(out), *more]), 0)
                self.assertCountEqual([tuple(c.args[0][-4:]) for c in run.call_args_list],
                                      [(API/'chunk_call.py', out/name/'release', '1', targets[name]) for name in wanted])
                self.assertTrue(all(c.kwargs['check'] for c in run.call_args_list))
            for invalid in (['--suite', 'aarch64'], ['--suite', 'stream-x86'], ['--bootstrap-only']):
                with self.assertRaises(SystemExit):
                    api_run.main([*args, *invalid])
            run.side_effect = subprocess.CalledProcessError(1, 'chunk_call.py')
            with self.assertRaises(subprocess.CalledProcessError):
                api_run.main([*args, '--suite', linux])

    def test_bootstrap_installs_all_missing_proof_targets_on_each_host(self):
        # Neither an Apple Silicon host nor a Linux/aarch64 host gets
        # x86_64-unknown-linux-gnu from a host-only toolchain install.
        wanted = {"aarch64-apple-darwin", "x86_64-apple-darwin", "x86_64-unknown-linux-gnu"}
        version = "commit-hash: " + api_run.RUST_COMMIT
        components = "\n".join(api_run.RUST_COMPONENTS)
        for installed in ({"aarch64-apple-darwin"}, {"aarch64-unknown-linux-gnu"},
                          {"x86_64-unknown-linux-gnu"}, wanted):
            responses = [components, "\n".join(sorted(installed)), version]
            with self.subTest(installed=installed), patch.object(api_run.shutil, "which", return_value="rustup"), \
                    patch.object(subprocess, "check_output", side_effect=responses), \
                    patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, version)) as invoke:
                api_run.ensure_rust_toolchain()
                calls = [call.args[0] for call in invoke.call_args_list if call.args[0][0] == "rustup"]
                if installed == wanted:
                    self.assertEqual(calls, [])
                else:
                    self.assertEqual(len(calls), 1)
                    self.assertEqual(calls[0][:5], ["rustup", "target", "add", "--toolchain", api_run.RUST_TOOLCHAIN])
                    self.assertCountEqual(calls[0][5:], wanted - installed)

    def test_every_control_is_scheduled_once_in_its_own_directory(self):
        expected = []
        for p in API.glob("*controls.py"):
            mod = import_module(p.stem)
            self.assertTrue(mod.CASES, p.name)
            expected.extend((mod.reject, case) for case in mod.CASES)
        with tempfile.TemporaryDirectory() as td:
            tasks = api_run.control_tasks(Path(td))
            self.assertCountEqual([(fn, case) for _, fn, _, case in tasks], expected)
            self.assertEqual(len({folder for _, _, folder, _ in tasks}), len(expected))
            for label, _, folder, case in tasks:
                self.assertEqual(folder, Path(td) / f"controls-{label}")
                self.assertEqual(folder.name, case[0])
                self.assertTrue(folder.parent.is_dir())
                self.assertFalse(folder.exists())

    def test_stdio_drivers_refuse_existing_output_before_starting_work(self):
        for driver in ("stdio_check.py", "stdio_controls.py"):
            with self.subTest(driver=driver), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "previous"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("old result")
                result = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("FileExistsError", result.stderr)
                self.assertEqual(sentinel.read_text(), "old result")

    def test_reported_totals_match_the_manifests(self):
        quality = (REPO / "QUALITY.md").read_text()
        manual = (API / "README.md").read_text()
        claims = controls = 0
        for driver in API.glob("*check.py"):
            count = len(import_module(driver.stem).CLAIMS)
            faults = len(import_module(driver.stem.removesuffix("check") + "controls").CASES)
            claims += count
            controls += faults
            self.assertRegex(manual, rf"\({count} statements(?: each)?, {faults} fault controls\):\n"
                                     rf"python3 -I -B tools/verify/api/{re.escape(driver.name)} ")
        self.assertIn(f"{claims} statements", quality)
        self.assertIn(f"{controls} planted Rust faults", quality)
        audit = import_module("certificate")
        paths = [sum(map(len, getattr(audit, name).values())) for name in (
            "PROOF_PATHS", "CODE_PATHS", "ARM_PATHS", "ARM_CODE_PATHS", "X86_PATHS", "X86_CODE_PATHS")]
        self.assertIn("checks {} proof paths and, separately, {} execution paths. Arm adds {} proof paths and {} "
                      "execution paths for the startup sequence and checked chunk programs. x86-64 adds {} and {} "
                      "for".format(*paths), " ".join(manual.split()))

    def test_range_model_rejects_unbound_step_calls_and_unknown_warnings(self):
        from block import iterator_models
        warnings = "\n".join(
            f"[Warn ] trait decl 'core::iter::{trait}', could not find the information for item '{item}'"
            for trait, item in (("traits::iterator::Iterator", "zip"), ("range::Step", "forward_overflowing"),
                                ("range::Step", "backward_overflowing"))
        )
        step = b"core.iter.range.IteratorRange.next core.iter.range.StepUsize"
        colored = warnings.replace("[Warn ]", "[\x1b[93mWarn\x1b[39m ]")
        for text in (warnings, colored):
            self.assertEqual(iterator_models(text, step), ["zip", "forward_overflowing", "backward_overflowing"])
        for used in (b"forward_overflowing", b"backward_overflowing"):
            with self.assertRaises(AssertionError):
                iterator_models(warnings, step + b"\n" + used)
        for bad in (warnings.replace("forward_overflowing", "forward_checked"),
                    warnings.replace("range::Step", "range::Other"),
                    warnings + "\n[Warn ] unexpected", warnings + "\n[Error] failed"):
            with self.assertRaises(AssertionError):
                iterator_models(bad, step)
        for calls in (b"", step + b"\n" + step):
            with self.assertRaises(AssertionError):
                iterator_models(warnings, calls)

    def test_dispatch_binding_is_local_and_preserves_callback_calls(self):
        from block import bind_dispatch
        before = b"| platform.Platform.NEON => ok 16#usize\n"
        after = b"\n\n| platform.Platform.SME2 => ok 128#usize\n"
        callback = b"core.ops.function.FnMut T\n"
        signature = b"def ffi_packed.run_packed_aarch64\n" + callback * 3 + b"  := do\n"
        body = b"| platform.Platform.NEON => ok false\n| platform.Platform.SME2 => ok true\n" + b"cb.call_mut\n" * 4
        raw = before + signature + body + b"ok row" + after
        bound = bind_dispatch(raw)
        self.assertTrue(bound.startswith(before) and bound.endswith(after))
        self.assertEqual(bound.count(b"FnMutWithRow OUT T"), 3)
        self.assertEqual(bound.count(b"| actual_api.platform.Platform."), 2)
        self.assertEqual(bound.count(b"cb.call_mut\n"), 4)
        misplaced = raw.replace(callback, b"", 1).replace(body, callback + body)
        duplicate = raw + b"def ffi_packed.run_packed_aarch64\n  (other : Unit) := other"
        for broken in (misplaced, raw + callback, duplicate,
                       raw.replace(callback, callback * 2, 1),
                       raw.replace(b"cb.call_mut", b"skip", 1),
                       raw.replace(body, body + b"cb.call_mut\n"),
                       raw.replace(body, body.replace(b"| platform.Platform.", b"| Platform.", 1)),
                       raw.replace(body, body + b"| platform.Platform.Other => ok false\n"),
                       raw.replace(body, b"FnMutWithRow OUT T\n" + body)):
            with self.subTest(broken=broken), self.assertRaises(AssertionError):
                bind_dispatch(broken)

    def test_dispatch_controls_require_the_disputed_operand_in_the_proof_error(self):
        import controls
        # Excerpts from the four actual failures. Exercise the entry point so
        # accidentally skipping the operand check can't leave this test green.
        mismatch = "Application type mismatch: The argument"
        fixtures = {
            "dispatch-platform": ("dev", mismatch, "| platform.Platform.SME2 => ok false) ="),
            "dispatch-stride": ("dev", "unsolved goals", "let i ← q * 10#usize"),
            "dispatch-overlap": ("dev", mismatch, "let i ← Slice.len row - 10#usize"),
            "dispatch-threshold": ("release", mismatch, "rem2 > threshold"),
        }
        cases = {c[0]: c for c in controls.CASES if c[-1] == "Dispatch"}
        for name, (profile, kind, operand) in fixtures.items():
            self.assertEqual(cases[name][-2], profile)
            line = "Dispatch.lean:1:1: error: " + kind
            other = "Dispatch.lean:1:1: error: Type mismatch"
            with self.subTest(name=name), patch.object(controls, "check_mutation") as check, redirect_stdout(StringIO()):
                check.return_value = (line, line + "\n" + operand)
                controls.reject(None, *cases[name])
                for bad in ((line, line), (other, other + "\n" + operand)):
                    check.return_value = bad
                    with self.assertRaises(AssertionError):
                        controls.reject(None, *cases[name])

    def test_control_lifetime_and_failure_propagation(self):
        # Exercise the CLI choice of output lifetime without provisioning any tools.
        for keep, fail in ((False, False), (True, False), (True, True)):
            with self.subTest(keep=keep, fail=fail), ExitStack() as stack:
                root = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
                seen = []

                def reject(folder):
                    self.assertEqual(os.environ.get("AEB"), str(root / "backends/lean"))
                    folder.mkdir()
                    seen.append(folder)
                    if fail:
                        raise RuntimeError("fault survived")

                def tasks(out):
                    return [("probe/case", reject, out / "case", ())]

                for name, value in (("host_key", ("Linux", "x86_64")),
                                    ("ensure_rust_toolchain", None), ("ensure_lean", root),
                                    ("ensure_aeneas", root), ("ensure_cargo_cache", None),
                                    ("ensure_gnu_timeout", None), ("run_suite", ("stdio", 0, {"dev": "d", "release": "r"}))):
                    stack.enter_context(patch.object(api_run, name, return_value=value))
                run = stack.enter_context(patch.object(api_run, "run_controls", wraps=api_run.run_controls))
                stack.enter_context(patch.object(api_run, "control_tasks", tasks))
                stack.enter_context(patch.dict(os.environ, AEB="before"))
                stack.enter_context(redirect_stdout(StringIO()))
                err = stack.enter_context(redirect_stderr(StringIO()))
                args = ["--toolchain-dir", str(root), "--suite", "stdio", "--jobs", "1", "--controls"]
                if keep:
                    args += ["--out-dir", str(root / "results")]
                if fail:
                    with self.assertRaisesRegex(RuntimeError, "fault survived"):
                        api_run.main(args)
                    self.assertIn("probe/case", err.getvalue())
                else:
                    self.assertEqual(api_run.main(args), 0)
                self.assertEqual(run.call_args.kwargs["discard"], not keep)
                self.assertEqual(len(seen), 1)
                self.assertEqual(seen[0].exists(), keep)
                self.assertEqual(os.environ["AEB"], "before")

    def test_serial_controls_release_space_before_next_and_stop_on_failure(self):
        # A single worker is the weekly CI configuration. Neither the global
        # TemporaryDirectory cleanup nor a race with a second worker can help.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            started = []

            def control(folder):
                started.append(folder.name)
                if folder.name == "second":
                    self.assertFalse((root / "first").exists(), "retained first control workspace")
                    raise RuntimeError("survived")
                folder.mkdir()

            tasks = [(name, control, root / name, ()) for name in ("first", "second", "third")]
            with patch.object(api_run, "control_tasks", return_value=tasks), redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                with self.assertRaisesRegex(RuntimeError, "survived"):
                    api_run.run_controls(root, {"AEB": "fixture"}, jobs=1, discard=True)
            self.assertEqual(started, ["first", "second"])

    def test_parallel_controls_refill_only_vacant_slots(self):
        # Report one completion at a time, regardless of real thread timing.
        # Submitting three more after reaping one would leave five outstanding.
        sizes = []

        def finish_one(active, *, return_when):
            sizes.append(len(active))
            first = next(iter(active))
            first.result(timeout=5)
            return {first}, set(active) - {first}

        with tempfile.TemporaryDirectory() as td, redirect_stdout(StringIO()):
            root = Path(td)
            tasks = [(str(i), Path.mkdir, root / str(i), ()) for i in range(7)]
            with patch.object(api_run, "control_tasks", return_value=tasks), patch.object(api_run, "wait", finish_one):
                api_run.run_controls(root, {"AEB": "fixture"}, jobs=3, discard=True)
            self.assertEqual(sizes, [3, 3, 3, 3, 3, 2, 1])
            self.assertEqual(list(root.iterdir()), [])

    def test_stdio_refuses_other_targets_before_creating_output(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "new"
            result = subprocess.run(
                [sys.executable, "-I", "-B", str(API / "stdio_check.py"), str(out), "x86_64-unknown-linux-gnu"],
                capture_output=True, text=True, timeout=15,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("aarch64-apple-darwin", result.stderr)
            self.assertFalse(out.exists())

    def test_driver_failure_requires_the_lean_exit_code_and_correct_profile(self):
        from control_result import driver_failure
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            stage = folder / "check/release"
            (stage / "obj/Api").mkdir(parents=True)
            (stage / "obj/Api/Funs.olean").touch()
            (stage / "obj/Signatures.olean").touch()
            (stage / "log").mkdir()
            error = "Walk/Wide.lean:3:4: error: unsolved goals"
            (stage / "log/Walk-Wide.log").write_text(error)
            log = folder / "run.log"
            log.write_text("Walk/Wide: exit 1\n")
            args = (folder, "fixture", "release", "Walk-Wide", 1)
            with self.assertRaisesRegex(AssertionError, "dev should still pass"):
                driver_failure(*args)
            (folder / "check/dev").mkdir()
            (folder / "check/dev/checked.json").touch()
            self.assertEqual(driver_failure(*args), (error, error))
            passed = folder / "check/passed.json"
            passed.touch()
            with self.assertRaises(AssertionError):
                driver_failure(*args)
            passed.unlink()
            for file in (stage / "obj/Api/Funs.olean", stage / "obj/Signatures.olean"):
                file.unlink()
                with self.assertRaises(AssertionError):
                    driver_failure(*args)
                file.touch()
            # A release log is no evidence for a dev failure, or vice versa.
            with self.assertRaises(AssertionError):
                driver_failure(folder, "fixture", "dev", "Walk-Wide", 1)
            for status in ("Walk/Wide: exit 124", "Walk/Wide: exit 137", "Walk/Children: exit 1"):
                log.write_text(status + "\n")
                with self.assertRaises(AssertionError):
                    driver_failure(*args)

    def test_rejections_must_be_proof_errors_in_the_expected_module(self):
        from control_result import require_rejection

        def check(output, rc=1, module="WrappersAndIo"):
            return require_rejection("fixture", module, rc, output)

        error = "path/WrappersAndIo.lean:4:3: error: unsolved goals"
        self.assertEqual(check(error), error)
        for note in ("This simp argument is unused:", "unused termination hints, function is not recursive",
                     "`simp` made no progress"):
            lint = error.replace("unsolved goals", note)
            with self.assertRaisesRegex(AssertionError, "expected a proof error"):
                check(lint)
            for pair in ((lint, error), (error, lint)):
                self.assertEqual(check("\n".join(pair)), error)
            with self.assertRaises(AssertionError):
                check(error + "\n" + lint.replace("WrappersAndIo", "Other"))
        for rc in (0, 124, 137, -9):
            with self.assertRaises(AssertionError):
                check(error, rc)
        with self.assertRaises(AssertionError):
            check(error, module="OwnedAndPacked")
        for msg in ("Tactic `rewrite` failed: no match", "Type mismatch", "Application type mismatch: The argument",
                    "Not a definitional equality: the left-hand side", "omega could not prove the goal:"):
            diagnostic = error.replace("error: unsolved goals", "error(example): " + msg)
            self.assertEqual(check(diagnostic), diagnostic)
        with self.assertRaises(AssertionError):
            check(error.replace("unsolved goals", "unexpected text: unsolved goals"))
        self.assertTrue(check("timeout-lab/" + error))
        self.assertTrue(check(error.replace("WrappersAndIo", "Walk/Wide"), module="Walk/Wide"))
        with self.assertRaises(AssertionError):
            check(error.replace("WrappersAndIo", "Walk/NotWide"), module="Walk/Wide")

    def test_proof_failure_cannot_mask_another_error(self):
        from control_result import require_rejection
        prefix = "M.lean:9:2: error: "
        proof = prefix + "unsolved goals"
        # The reason for refusal may come after several pages of goal context.
        with self.subTest("late error"), self.assertRaisesRegex(AssertionError, "unrecognized diagnostic"):
            require_rejection("fixture", "M", 1, proof + "\n" + "x" * 2000 + "\n" + prefix + "unrecognized diagnostic")
        for bad in ("Not" + proof, "Other.lean:1:1: error: unsolved goals", "error: object file Foo.olean does not exist",
                    prefix + "Unknown constant `Foo`", prefix + "unexpected token `.`", prefix + "failed to synthesize",
                    prefix + "Insufficient number of fields for `⟨...⟩` constructor: Constructor `Iter.mk`",
                    prefix + "unsupported diagnostic", prefix + "unknown identifier `update`",
                    prefix + "(deterministic) timeout at `whnf`"):
            for pair in ((proof, bad), (bad, proof)):
                with self.subTest(pair=pair), self.assertRaises(AssertionError):
                    require_rejection("fixture", "M", 1, "\n".join(pair))
        for cause in ("maximum recursion depth has been reached", "deep recursion was detected at 'replace'",
                      "(kernel) deep recursion detected", "excessive memory consumption detected at 'whnf'",
                      "INTERNAL PANIC: out of memory", "Stack overflow detected", "The SAT solver timed out",
                      "`simp` failed: maximum number of steps exceeded", "(deterministic) timeout at `whnf`",
                      "unknown identifier `f`", "Unknown constant `f`"):
            for first in (proof, prefix + "Tactic `simp` failed with a nested error:"):
                with self.subTest(cause=cause, first=first), self.assertRaises(AssertionError):
                    require_rejection("fixture", "M", 1, first + "\n" + cause)

    def test_update_reader_residual_binding_requires_an_unused_field(self):
        from stdio_check import bind_reader_residual
        op = "core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual"
        start = "def wrappers.Hasher.update_reader\n"
        call = (f"    let (r1, _) ←\n      {op}\n"
                "        wrappers.Hasher (core.convert.FromSame core.io.error.Error) residual\n")
        before = f"def other := {op} Unit conv residual\n\n"
        after = "    ok (r1, back)\n\n" + before
        raw = before + start + call + after
        self.assertEqual(bind_reader_residual(raw), before + start + call.replace(op, "fromResidualBorrow") + after)
        for broken in (raw.replace("r1, _", "r1, used"), raw.replace("FromSame", "Other"),
                       raw.replace(call, call * 2), raw + start, raw.replace(start, ""),
                       raw.replace(call, "") + call, raw.replace(call, call + "    let _ := fromResidualBorrow\n")):
            with self.subTest(broken=broken), self.assertRaises(AssertionError):
                bind_reader_residual(broken)

    def test_update_reader_controls_require_the_affected_branch(self):
        from stdio_controls import CASES, reader_evidence
        pre = "update_reader_skips_precheck"
        expected = "ok (core.result.Result.Err e, fun x => saved)"
        fixtures = {
            pre: ("release", "⊢ (do let (r, self1) ← io.copy_wide inst r h; ...) =\n    fail e"),
            "update_reader_swallows_error": ("dev", "core.result.Result.is_err (core.result.Result.Err e)\n" + expected),
            "update_reader_rolls_back_on_error": ("dev", "ok (r1, fun r2 => h)\n" + expected),
        }
        for name, (profile, log) in fixtures.items():
            self.assertIn((name, "WrappersAndIo", profile), [(c[0], c[-2], c[-1]) for c in CASES])
            reader_evidence(name, "stop : update = fail e\n" + log)
            for partial in log.splitlines():
                with self.subTest(name=name, partial=partial), self.assertRaises(AssertionError):
                    reader_evidence(name, "stop : update = fail e\n" + partial)

    def test_stdio_profile_delta_catches_missing_checks_and_changed_operands(self):
        from stdio_check import check_profile_delta
        common = 'massert a\nmassert b\n'
        checked = common + ('i1 - filled\ni3 - filled\nfilled + n\nstart + filled\n'
                            'i3 * 4#usize\ncore.num.U64.MAX - i\ni1 + i2\n')
        wrapping = common + ('lift (Std.Usize.wrapping_sub i1 filled)\n'
                             'lift (Std.Usize.wrapping_sub i3 filled)\n'
                             'lift (Std.Usize.wrapping_add filled n)\n'
                             'lift (Std.Usize.wrapping_add start filled)\n'
                             'lift (Std.Usize.wrapping_mul i3 4#usize)\n'
                             'ok (Std.U64.wrapping_sub core.num.U64.MAX i)\n'
                             'lift (Std.I128.wrapping_add i1 i2)\n')
        with tempfile.TemporaryDirectory() as td:
            dev, rel = Path(td) / 'dev', Path(td) / 'release'
            for d, body in ((dev, checked), (rel, wrapping)):
                folder = d / 'gen/Api'
                folder.mkdir(parents=True)
                (folder / 'Types.lean').write_text('same')
                (folder / 'Funs.lean').write_text(body)
            self.assertEqual(check_profile_delta(dev, rel)['release_wrapping_ops'], 7)
            for stage, old, new in ((rel, 'massert a', ''), (dev, 'massert a', ''),
                                    (rel, 'wrapping_add', 'wrapping_sub'), (dev, 'i2', 'i1'),
                                    (rel, 'I128', 'U128'), (rel, 'i1 i2', 'i2 i1'),
                                    (rel, 'massert a', 'massert b'), (rel, '4#usize', '3#usize'),
                                    (dev, 'i1 + i2', 'wrapping_add i1 i2'), (rel, 'wrapping_add', 'add'),
                                    (rel, 'i1 i2', 'i1 i2 wrapping_add')):
                file = stage / 'gen/Api/Funs.lean'
                original = file.read_text()
                file.write_text(original.replace(old, new, 1))
                with self.subTest(old=old, new=new), self.assertRaises(AssertionError):
                    check_profile_delta(dev, rel)
                file.write_text(original)

    def test_archive_manifest_has_valid_sha256_and_hosts(self):
        hex64 = re.compile(r"^[0-9a-f]{64}$")
        self.assertEqual(
            set(api_run.ARCHIVES.keys()),
            {("Linux", "x86_64"), ("Linux", "aarch64"), ("Darwin", "arm64")},
        )
        for host, entries in api_run.ARCHIVES.items():
            self.assertEqual(set(entries.keys()), {"aeneas", "lean"}, host)
            for kind, (url, digest) in entries.items():
                self.assertTrue(url.startswith("https://"), (host, kind, url))
                self.assertRegex(digest, hex64, f"bad SHA-256 for {host}/{kind}")

    def test_host_key_normalization_and_fail_closed(self):
        self.assertEqual(api_run.host_key("Linux", "amd64"), ("Linux", "x86_64"))
        self.assertEqual(api_run.host_key("Linux", "arm64"), ("Linux", "aarch64"))
        self.assertEqual(api_run.host_key("Darwin", "aarch64"), ("Darwin", "arm64"))
        with self.assertRaises(RuntimeError):
            api_run.host_key("Windows", "x86_64")

    def test_verify_sha256_accepts_good_and_rejects_corrupted(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "blob.tar.gz"
            payload = b"blake3-servil pinned archive bytes"
            p.write_bytes(payload)
            good = sha256(payload).hexdigest()
            api_run.verify_sha256(p, good, "blob")
            bad = ("0" if good[0] != "0" else "1") + good[1:]
            with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
                api_run.verify_sha256(p, bad, "blob")

    def test_proof_env_strips_compiler_overrides_and_isolates_cargo_home(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            aeneas = root / "aeneas"
            lean_bin = root / "lean" / "bin"
            cargo_home = root / "cargo-home"
            dirty = {
                "PATH": "/usr/bin:/bin",
                "RUSTFLAGS": "-D warnings",
                "RUSTC_WRAPPER": "sccache",
                "RUSTC_BOOTSTRAP": "1",
                "CARGO_PROFILE_RELEASE_LTO": "true",
                "CARGO_BUILD_RUSTFLAGS": "-C target-cpu=native",
                "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS": "-C lto",
                "LEAN_PATH": "/stale/lean",
                "HOME": "/home/tester",
            }
            clean = api_run.proof_env(dirty, aeneas, lean_bin, cargo_home)
            for forbidden in (
                "RUSTFLAGS",
                "RUSTC_WRAPPER",
                "RUSTC_BOOTSTRAP",
                "CARGO_PROFILE_RELEASE_LTO",
                "CARGO_BUILD_RUSTFLAGS",
                "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
                "LEAN_PATH",
            ):
                self.assertNotIn(forbidden, clean)
            self.assertEqual(clean["RUSTUP_TOOLCHAIN"], api_run.RUST_TOOLCHAIN)
            self.assertEqual(clean["AEB"], str((aeneas / "backends" / "lean").resolve()))
            self.assertEqual(clean["LEANBIN"], str(lean_bin.resolve()))
            self.assertEqual(clean["CARGO_HOME"], str(cargo_home.resolve()))
            self.assertTrue(clean["PATH"].startswith(f"{aeneas.resolve()}:"))

    def test_lake_bootstrap_names_git_bolt_hook_and_workaround(self):
        hook_msg = "error: this repository is a partial/promisor clone and git-bolt disables lazy network fetches\n"
        with tempfile.TemporaryDirectory() as td:
            cwd = Path(td)
            hook_fail = subprocess.CompletedProcess(["lake", "exe", "cache", "get"], 1, stdout=hook_msg)
            with patch.object(api_run.subprocess, "run", return_value=hook_fail), redirect_stdout(StringIO()):
                with self.assertRaisesRegex(RuntimeError, r"(?s)git-bolt.*GIT_CONFIG_GLOBAL=/dev/null.*--bootstrap-only"):
                    api_run._run_lake_bootstrap(["lake", "exe", "cache", "get"], cwd, {}, check=False)
            # Non-hook cache miss still allowed when check=False, and raised when check=True.
            plain_fail = subprocess.CompletedProcess(["lake", "exe", "cache", "get"], 1, stdout="cache miss\n")
            with patch.object(api_run.subprocess, "run", return_value=plain_fail), redirect_stdout(StringIO()):
                self.assertEqual(api_run._run_lake_bootstrap(["lake", "exe", "cache", "get"], cwd, {}, check=False).returncode, 1)
                with self.assertRaises(subprocess.CalledProcessError):
                    api_run._run_lake_bootstrap(["lake", "build", "Aeneas"], cwd, {}, check=True)


if __name__ == "__main__":
    unittest.main()
