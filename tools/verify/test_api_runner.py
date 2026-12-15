"""Unit and planted-fault tests for tools/verify/api/run.py."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[2]
API = REPO / "tools" / "verify" / "api"
sys.path.insert(0, str(API))
import run as api_run  # noqa: E402


class ApiRunnerTests(unittest.TestCase):
    def test_pinned_versions_match_check_drivers(self):
        drivers = sorted(p.name for p in API.glob("*check.py"))
        self.assertGreaterEqual(
            len(drivers),
            9,
            "expected aarch64, x86, stream, hasher, extra, threads, inc, tree, and batch check drivers",
        )
        for drv_name in drivers:
            src = (API / drv_name).read_text(encoding="utf-8")
            self.assertIn(f"RUST = '{api_run.RUST_COMMIT}'", src, f"RUST commit drift in {drv_name}")
            self.assertIn(f"LEAN = '{api_run.LEAN_COMMIT}'", src, f"LEAN commit drift in {drv_name}")
            self.assertIn(f"AENEAS = '{api_run.AENEAS_TAG}'", src, f"AENEAS tag drift in {drv_name}")

    def test_resolve_suites_includes_all_nine_proof_suites(self):
        self.assertEqual(
            api_run.resolve_suites("all"),
            ["aarch64", "x86-linux", "stream-x86", "hasher", "extra", "threads", "inc", "tree", "batch"],
        )
        self.assertEqual(
            api_run.resolve_suites("all-targets"),
            [
                "aarch64",
                "x86-linux",
                "x86-macos",
                "stream-x86",
                "stream-x86-macos",
                "hasher",
                "extra",
                "threads",
                "inc",
                "tree",
                "batch",
            ],
        )
        for s in ("stream-x86", "hasher", "extra", "threads", "inc", "tree", "batch"):
            self.assertEqual(api_run.resolve_suites(s), [s])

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
