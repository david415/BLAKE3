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
        claims = sum(len(import_module(p.stem).CLAIMS) for p in API.glob("*check.py"))
        controls = sum(len(import_module(p.stem).CASES) for p in API.glob("*controls.py"))
        self.assertIn(f"{claims} statements", quality)
        self.assertIn(f"{controls} planted Rust faults", quality)

    def test_range_model_rejects_unbound_step_calls_and_unknown_warnings(self):
        from block import iterator_models
        warnings = "\n".join(
            f"[Warn ] trait decl 'core::iter::{trait}', could not find the information for item '{item}'"
            for trait, item in (("traits::iterator::Iterator", "zip"), ("range::Step", "forward_overflowing"),
                                ("range::Step", "backward_overflowing"))
        )
        step = b"core.iter.range.IteratorRange.next core.iter.range.StepUsize"
        self.assertEqual(iterator_models(warnings, step), ["zip", "forward_overflowing", "backward_overflowing"])
        for used in (b"forward_overflowing", b"backward_overflowing"):
            with self.assertRaises(AssertionError):
                iterator_models(warnings, step + b"\n" + used)
        for bad in (warnings.replace("forward_overflowing", "forward_checked"),
                    warnings + "\n[Warn ] unexpected", warnings + "\n[Error] failed"):
            with self.assertRaises(AssertionError):
                iterator_models(bad, step)
        with self.assertRaises(AssertionError):
            iterator_models(warnings, b"")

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

    def test_stdio_rejections_must_be_proof_errors_in_the_expected_module(self):
        from stdio_controls import proof_rejected
        error = "path/WrappersAndIo.lean:4:3: error: unsolved goals"
        self.assertTrue(proof_rejected(1, error, "WrappersAndIo"))
        lint = error.replace("unsolved goals", "This simp argument is unused:")
        self.assertFalse(proof_rejected(1, lint, "WrappersAndIo"))
        self.assertTrue(proof_rejected(1, lint + "\n" + error, "WrappersAndIo"))
        for rc in (0, 124, 137, -9):
            self.assertFalse(proof_rejected(rc, error, "WrappersAndIo"))
        self.assertFalse(proof_rejected(1, error, "OwnedAndPacked"))
        for msg in ("unknown identifier `update`", "(deterministic) timeout at `whnf`", "unused variable"):
            self.assertFalse(proof_rejected(1, error.replace("unsolved goals", msg), "WrappersAndIo"))

    def test_stdio_profile_delta_catches_missing_release_checks(self):
        from stdio_check import check_profile_delta
        with tempfile.TemporaryDirectory() as td:
            dev, rel = Path(td) / "dev", Path(td) / "release"
            for d in (dev, rel):
                folder = d / "gen/Api"
                folder.mkdir(parents=True)
                (folder / "Types.lean").write_text("same")
                (folder / "Funs.lean").write_text("massert a\nmassert b\n" + ("wrapping_add " * 6 if d == rel else ""))
            check_profile_delta(dev, rel)
            (rel / "gen/Api/Funs.lean").write_text("massert a\n" + "wrapping_add " * 6)
            with self.assertRaises(AssertionError):
                check_profile_delta(dev, rel)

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


if __name__ == "__main__":
    unittest.main()
