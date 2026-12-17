#!/usr/bin/env python3
"""One-command, hash-pinned runner for BLAKE3-Servil's Rust-to-C2SP Lean 4 API proofs.

Used identically by normal users and GitHub Actions CI so formal verification
stays automated, reproducible, and free of maintainer-only setup steps:

    python3 tools/verify/api/run.py                 # all default suites, dev + release
    python3 tools/verify/api/run.py --suite all-targets  # also both x86-64 macOS suites
    python3 tools/verify/api/run.py --arm-chunk --x86-chunk  # also check release chunk kernels (requires Z3)
    python3 tools/verify/api/run.py --guarantee     # list each C2SP result for a public function and what it still assumes
    python3 tools/verify/api/run.py --controls      # also run all planted semantic Rust fault controls
    python3 tools/verify/api/run.py --bootstrap-only

Downloads are verified by SHA-256 before extraction into `--toolchain-dir`
(default: ~/.cache/blake3-servil-api-verify) and cached across runs.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, as_completed, wait
from hashlib import sha256
from importlib import import_module
from itertools import islice
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / "tools" / "verify" / "api"

# Single pinned toolchain manifest (verified against check.py / x86_check.py in unit tests).
RUST_TOOLCHAIN = "nightly-2026-11-25"
RUST_COMMIT = "739adecd444342128b4ef32cbbd8352856cb1651"
RUST_COMPONENTS = ("rustc-dev", "rust-src", "llvm-tools")

LEAN_VERSION = "4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
AENEAS_TAG = "nightly-2026.12.12-b89ab1e"

ARCHIVES: dict[tuple[str, str], dict[str, tuple[str, str]]] = {
    ("Linux", "x86_64"): {
        "aeneas": (
            f"https://github.com/AeneasVerif/aeneas/releases/download/{AENEAS_TAG}/aeneas-linux-x86_64.tar.gz",
            "acb55c886c4a2619a37b00efa012c93d07e8b23edc1f3fc43c50a3d2fa121f52",
        ),
        "lean": (
            f"https://releases.lean-lang.org/lean4/v{LEAN_VERSION}/lean-{LEAN_VERSION}-linux.tar.zst",
            "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
        ),
    },
    ("Linux", "aarch64"): {
        "aeneas": (
            f"https://github.com/AeneasVerif/aeneas/releases/download/{AENEAS_TAG}/aeneas-linux-aarch64.tar.gz",
            "774e98b1d53b2a2f0df3fe85c1fa8df45c69ae9b7c3880732d44e3e38e98f06a",
        ),
        "lean": (
            f"https://releases.lean-lang.org/lean4/v{LEAN_VERSION}/lean-{LEAN_VERSION}-linux_aarch64.tar.zst",
            "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726",
        ),
    },
    ("Darwin", "arm64"): {
        "aeneas": (
            f"https://github.com/AeneasVerif/aeneas/releases/download/{AENEAS_TAG}/aeneas-macos-aarch64.tar.gz",
            "df6a7d041d5a6f38edb1a664895b1218e8f7861674f2f5376e53e59122eee720",
        ),
        "lean": (
            f"https://releases.lean-lang.org/lean4/v{LEAN_VERSION}/lean-{LEAN_VERSION}-darwin_aarch64.tar.zst",
            "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd",
        ),
    },
}

SUITES: dict[str, tuple[str, ...]] = {
    "aarch64": ("check.py",),
    "x86-linux": ("x86_check.py", "x86_64-unknown-linux-gnu"),
    "x86-macos": ("x86_check.py", "x86_64-apple-darwin"),
    "stream-x86": ("stream_check.py", "x86_64-unknown-linux-gnu"),
    "stream-x86-macos": ("stream_check.py", "x86_64-apple-darwin"),
    "hasher": ("hasher_check.py",),
    "extra": ("extra_check.py",),
    "threads": ("threads_check.py",),
    "inc": ("inc_check.py",),
    "tree": ("tree_check.py",),
    "batch": ("batch_check.py",),
    "stdio": ("stdio_check.py",),
}
# A suite with no explicit target uses AArch64 Darwin. Don't assume a
# Linux x86-64 host: two default suites cross-compile to that target too.
RUST_TARGETS = sorted({"aarch64-apple-darwin"} | {spec[1] for spec in SUITES.values() if len(spec) > 1})

ENV_STRIP_EXACT = frozenset({
    "RUSTFLAGS",
    "RUSTC",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "RUSTC_BOOTSTRAP",
    "LEAN_PATH",
    "LEAN_SRC_PATH",
    "LEAN_SYSROOT",
})
ENV_STRIP_PREFIXES = (
    "CARGO_PROFILE_",
    "CARGO_BUILD_RUST",
    "CARGO_ENCODED_RUST",
)


def host_key(system: str | None = None, machine: str | None = None) -> tuple[str, str]:
    sys_name = system or platform.system()
    mach = (machine or platform.machine()).lower()
    if mach in ("amd64", "x86_64"):
        mach = "x86_64"
    elif mach in ("arm64", "aarch64"):
        mach = "arm64" if sys_name == "Darwin" else "aarch64"
    key = (sys_name, mach)
    if key not in ARCHIVES:
        supported = ", ".join(f"{s}/{m}" for s, m in sorted(ARCHIVES))
        raise RuntimeError(f"unsupported host {sys_name}/{mach} (supported: {supported})")
    return key


def file_sha256(path: Path) -> str:
    h = sha256()
    with path.open("rb") as fh:
        while chunk := fh.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def verify_sha256(path: Path, expected: str, label: str = "") -> None:
    got = file_sha256(path)
    if got != expected:
        raise RuntimeError(
            f"SHA-256 mismatch for {label or path.name}: expected {expected}, got {got}"
        )


def download_verified(url: str, dest: Path, expected_sha256: str) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_file():
        try:
            verify_sha256(dest, expected_sha256, dest.name)
            return dest
        except RuntimeError:
            dest.unlink()
    part = dest.with_name(dest.name + ".part")
    try:
        subprocess.run(
            ["curl", "-fsSL", "--retry", "3", "-o", str(part), url],
            check=True,
        )
        verify_sha256(part, expected_sha256, url)
        part.replace(dest)
    except Exception:
        part.unlink(missing_ok=True)
        raise
    return dest


def extract_zstd_tar(archive: Path, dest: Path) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    res = subprocess.run(
        ["tar", "--zstd", "--strip-components=1", "-xf", str(archive), "-C", str(dest)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if res.returncode == 0:
        return
    zstd = shutil.which("zstd")
    if not zstd:
        raise RuntimeError(
            f"failed to extract {archive.name} with `tar --zstd` and `zstd` is not on PATH: "
            f"{res.stderr.decode(errors='replace').strip()}"
        )
    with subprocess.Popen([zstd, "-dc", str(archive)], stdout=subprocess.PIPE) as dec:
        assert dec.stdout is not None
        subprocess.run(
            ["tar", "--strip-components=1", "-xf", "-", "-C", str(dest)],
            stdin=dec.stdout,
            check=True,
        )
        dec.stdout.close()
        if dec.wait() != 0:
            raise RuntimeError(f"zstd decompression failed for {archive.name}")


def ensure_gnu_timeout(shim_dir: Path, base_path: str) -> Path | None:
    def supports_k(cmd: str) -> bool:
        try:
            r = subprocess.run([cmd, "-k", "1s", "5s", "true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return r.returncode == 0
        except OSError:
            return False

    timeout_bin = shutil.which("timeout", path=base_path)
    if timeout_bin and supports_k(timeout_bin):
        return None
    gtimeout = shutil.which("gtimeout", path=base_path)
    if gtimeout and supports_k(gtimeout):
        shim_dir.mkdir(parents=True, exist_ok=True)
        link = shim_dir / "timeout"
        if link.is_symlink() or link.exists():
            link.unlink()
        link.symlink_to(gtimeout)
        return shim_dir
    raise RuntimeError(
        "GNU `timeout -k` is required by the proof drivers "
        "(on macOS, install via `brew install coreutils`)."
    )


def proof_env(
    base_env: dict[str, str],
    aeneas_dir: Path,
    lean_bin: Path,
    cargo_home: Path,
    extra_bin: Path | None = None,
) -> dict[str, str]:
    env: dict[str, str] = {}
    for k, v in base_env.items():
        if k in ENV_STRIP_EXACT or k.startswith(ENV_STRIP_PREFIXES):
            continue
        if k.startswith("CARGO_TARGET_") and k.endswith("_RUSTFLAGS"):
            continue
        env[k] = v
    env["RUSTUP_TOOLCHAIN"] = RUST_TOOLCHAIN
    env["AEB"] = str((aeneas_dir / "backends" / "lean").resolve())
    env["LEANBIN"] = str(lean_bin.resolve())
    env["CARGO_HOME"] = str(cargo_home.resolve())
    prefix = [str(aeneas_dir.resolve()), str(lean_bin.resolve())]
    if extra_bin is not None:
        prefix.append(str(extra_bin.resolve()))
    old_path = env.get("PATH", "")
    env["PATH"] = os.pathsep.join(prefix + ([old_path] if old_path else []))
    return env


def ensure_rust_toolchain() -> None:
    if not shutil.which("rustup"):
        raise RuntimeError("`rustup` is required on PATH to install pinned " + RUST_TOOLCHAIN)
    have = subprocess.run(
        ["rustc", f"+{RUST_TOOLCHAIN}", "-vV"],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
    )
    need_install = have.returncode != 0 or f"commit-hash: {RUST_COMMIT}" not in have.stdout
    if need_install:
        print(f"[bootstrap] installing rustup toolchain {RUST_TOOLCHAIN}...", flush=True)
        subprocess.run(
            [
                "rustup",
                "toolchain",
                "install",
                RUST_TOOLCHAIN,
                "--profile",
                "minimal",
                "--component",
                ",".join(RUST_COMPONENTS),
            ],
            check=True,
        )
    else:
        comp_out = subprocess.check_output(
            ["rustup", "component", "list", "--toolchain", RUST_TOOLCHAIN, "--installed"],
            text=True,
        )
        missing_comp = [c for c in RUST_COMPONENTS if not any(line.startswith(c) for line in comp_out.splitlines())]
        if missing_comp:
            subprocess.run(
                ["rustup", "component", "add", "--toolchain", RUST_TOOLCHAIN, *missing_comp],
                check=True,
            )

    tgt_out = subprocess.check_output(
        ["rustup", "target", "list", "--toolchain", RUST_TOOLCHAIN, "--installed"],
        text=True,
    )
    installed_tgts = set(tgt_out.splitlines())
    missing_tgts = [t for t in RUST_TARGETS if t not in installed_tgts]
    if missing_tgts:
        subprocess.run(
            ["rustup", "target", "add", "--toolchain", RUST_TOOLCHAIN, *missing_tgts],
            check=True,
        )

    vv = subprocess.check_output(["rustc", f"+{RUST_TOOLCHAIN}", "-vV"], text=True)
    if f"commit-hash: {RUST_COMMIT}" not in vv:
        raise RuntimeError(f"rustc +{RUST_TOOLCHAIN} commit mismatch; expected {RUST_COMMIT}:\n{vv}")


def ensure_lean(toolchain_dir: Path, url: str, expected_sha256: str) -> Path:
    lean_root = toolchain_dir / f"lean-{LEAN_VERSION}"
    lean_bin = lean_root / "bin"
    marker = lean_root / ".verified-sha256"
    required = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid")
    if (marker.is_file() and marker.read_text().strip() == expected_sha256
            and all((lean_bin / tool).is_file() for tool in required)):
        ver = subprocess.check_output([str(lean_bin / "lean"), "--version"], text=True)
        if LEAN_COMMIT in ver:
            return lean_bin
    dl = toolchain_dir / "downloads" / Path(url).name
    print(f"[bootstrap] downloading & verifying Lean {LEAN_VERSION}...", flush=True)
    download_verified(url, dl, expected_sha256)
    tmp_dir = toolchain_dir / f".lean-{LEAN_VERSION}.tmp"
    shutil.rmtree(tmp_dir, ignore_errors=True)
    extract_zstd_tar(dl, tmp_dir)
    shutil.rmtree(lean_root, ignore_errors=True)
    tmp_dir.replace(lean_root)
    ver = subprocess.check_output([str(lean_bin / "lean"), "--version"], text=True)
    if LEAN_COMMIT not in ver:
        raise RuntimeError(f"Lean commit mismatch; expected {LEAN_COMMIT}, got: {ver.strip()}")
    if not all((lean_bin / tool).is_file() for tool in required):
        raise RuntimeError("Lean distribution is missing an export or kernel tool")
    marker.write_text(expected_sha256 + "\n")
    return lean_bin


def _run_lake_bootstrap(cmd: list[str], cwd: Path, env: dict[str, str], *, check: bool) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if res.stdout:
        print(res.stdout, end="", flush=True)
    if res.returncode != 0:
        out = res.stdout or ""
        if "git-bolt" in out and ("partial" in out or "promisor" in out):
            raise RuntimeError(
                "lake failed to fetch pinned Mathlib because git-bolt's global hook rejects partial/promisor clones.\n"
                "Run bootstrap once without global git config to populate the third-party toolchain cache, then retry:\n"
                "  GIT_CONFIG_GLOBAL=/dev/null python3 -I -B tools/verify/api/run.py --bootstrap-only"
            )
        if check:
            raise subprocess.CalledProcessError(res.returncode, cmd, output=res.stdout)
    return res


def ensure_aeneas(toolchain_dir: Path, lean_bin: Path, url: str, expected_sha256: str) -> Path:
    aeneas_root = toolchain_dir / f"aeneas-{AENEAS_TAG}"
    lean_backend = aeneas_root / "backends" / "lean"
    marker = aeneas_root / ".ready.json"
    if marker.is_file():
        try:
            meta = json.loads(marker.read_text())
            if (
                meta.get("sha256") == expected_sha256
                and meta.get("lean_commit") == LEAN_COMMIT
                and (aeneas_root / "aeneas").is_file()
                and (lean_backend / ".lake" / "packages" / "mathlib").is_dir()
                and (lean_backend / ".lake" / "build" / "lib" / "lean" / "Aeneas.olean").is_file()
            ):
                return aeneas_root
        except (ValueError, OSError):
            pass

    dl = toolchain_dir / "downloads" / Path(url).name
    print(f"[bootstrap] downloading & verifying Aeneas {AENEAS_TAG}...", flush=True)
    download_verified(url, dl, expected_sha256)
    tmp_dir = toolchain_dir / f".aeneas-{AENEAS_TAG}.tmp"
    shutil.rmtree(tmp_dir, ignore_errors=True)
    tmp_dir.mkdir(parents=True)
    subprocess.run(["tar", "-xzf", str(dl), "-C", str(tmp_dir)], check=True)
    shutil.rmtree(aeneas_root, ignore_errors=True)
    tmp_dir.replace(aeneas_root)

    lake = str(lean_bin / "lake")
    env = os.environ.copy()
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(k, None)
    env["PATH"] = f"{lean_bin}{os.pathsep}{env.get('PATH', '')}"
    print("[bootstrap] fetching pinned Mathlib cache & building Aeneas Lean prelude...", flush=True)
    _run_lake_bootstrap([lake, "exe", "cache", "get"], lean_backend, env, check=False)
    _run_lake_bootstrap([lake, "build", "Aeneas"], lean_backend, env, check=True)
    marker.write_text(json.dumps({"sha256": expected_sha256, "lean_commit": LEAN_COMMIT}) + "\n")
    return aeneas_root


def ensure_cargo_cache(cargo_home: Path) -> None:
    cargo_home.mkdir(parents=True, exist_ok=True)
    lock_src = ROOT / "tools" / "release" / "Cargo.lock"
    lock_hash = file_sha256(lock_src)
    marker = cargo_home / ".fetched-lock-sha256"
    if marker.is_file() and marker.read_text().strip() == lock_hash:
        return
    print("[bootstrap] populating clean Cargo cache from tools/release/Cargo.lock...", flush=True)
    with tempfile.TemporaryDirectory(prefix="blake3-cargo-fetch-") as td:
        stage = Path(td) / "repo"
        shutil.copytree(
            ROOT,
            stage,
            symlinks=True,
            ignore=shutil.ignore_patterns(".git", ".lake", "target", "tmp", "__pycache__"),
        )
        shutil.copy2(lock_src, stage / "Cargo.lock")
        env = os.environ.copy()
        env["CARGO_HOME"] = str(cargo_home.resolve())
        subprocess.run(
            ["cargo", f"+{RUST_TOOLCHAIN}", "fetch", "--locked", "--manifest-path", str(stage / "Cargo.toml")],
            env=env,
            check=True,
        )
    marker.write_text(lock_hash + "\n")


def resolve_suites(choice: str) -> list[str]:
    if choice == "all":
        return [name for name in SUITES if name not in ("x86-macos", "stream-x86-macos")]
    if choice == "all-targets":
        return list(SUITES)
    return [choice]


def run_suite(name: str, out_dir: Path, env: dict[str, str]) -> tuple[str, float, dict[str, str]]:
    script, *extra = SUITES[name]
    target_dir = out_dir / name
    cmd = [sys.executable, "-I", "-B", "-u", str(API / script), str(target_dir), *extra]
    t0 = time.monotonic()
    res = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    elapsed = time.monotonic() - t0
    if res.returncode != 0:
        sys.stderr.write(f"\n=== FAILED suite {name} ({elapsed:.1f}s) ===\n{res.stdout}\n")
        raise RuntimeError(f"proof suite {name} failed (exit {res.returncode})")
    digests = {
        prof: file_sha256(target_dir / prof / "proof.ndjson")
        for prof in ("dev", "release")
    }
    return name, elapsed, digests


def control_tasks(out_dir: Path):
    """Pair each default *check.py driver with its *controls.py exactly once."""
    sys.path.insert(0, str(API))
    tasks = []
    for name in resolve_suites("all"):
        prefix = SUITES[name][0].removesuffix("check.py")
        controls = import_module(prefix + "controls")
        group = prefix.rstrip("_") or "aarch64"
        root = out_dir / f"controls-{group}"
        root.mkdir()
        for case in controls.CASES:
            tasks.append((f"{group}/{case[0]}", controls.reject, root / case[0], case))
    return tasks


def run_controls(out_dir: Path, env: dict[str, str], jobs: int, *, discard: bool = False) -> None:
    tasks = control_tasks(out_dir)

    old_env = os.environ.copy()
    os.environ.clear()
    os.environ.update(env)
    try:
        print(f"[controls] running {len(tasks)} planted semantic Rust fault controls (jobs={jobs})...", flush=True)
        # Submit at most one case per worker. Reap its result and optional
        # workspace before admitting another. A failed run has no queued tail.
        remaining = iter(tasks)
        active = {}
        jobs = max(1, jobs)
        done = 0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while done < len(tasks):
                for label, fn, folder, case in islice(remaining, jobs - len(active)):
                    active[pool.submit(fn, folder, *case)] = (label, folder)
                finished, _ = wait(active, return_when=FIRST_COMPLETED)
                for fut in finished:
                    label, folder = active.pop(fut)
                    try:
                        fut.result()
                    except BaseException:
                        print(f"[controls] FAILED: {label}", file=sys.stderr, flush=True)
                        raise
                    if discard:
                        shutil.rmtree(folder)
                    done += 1
                    print(f"[controls] ({done}/{len(tasks)}) rejected: {label}", flush=True)
    finally:
        os.environ.clear()
        os.environ.update(old_env)


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        raise SystemExit("Proof controls require Python assertions; do not use -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--suite",
        choices=("all", "all-targets", *SUITES.keys()),
        default="all",
        help="proof suite(s) to run (default: one target per driver)",
    )
    parser.add_argument(
        "--toolchain-dir",
        type=Path,
        default=Path.home() / ".cache" / "blake3-servil-api-verify",
        help="cache directory for pinned Lean, Aeneas, and clean Cargo cache",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="fresh output directory outside the repository checkout (default: temporary dir)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(2, os.cpu_count() or 1),
        help="parallel workers for proof suites / controls",
    )
    parser.add_argument("--controls", action="store_true", help="also run all planted semantic fault controls, regardless of --suite")
    parser.add_argument("--bootstrap-only", action="store_true", help="only provision and verify the pinned toolchain")
    parser.add_argument('--arm-chunk', action='store_true', help='also prove the Darwin release chunk call and kernels (requires z3)')
    parser.add_argument('--x86-chunk', action='store_true', help='also prove the selected x86-64 release chunk kernels (requires z3)')
    parser.add_argument('--guarantee', action='store_true',
                        help='after the proofs, list each C2SP result for a public function and what it still assumes')
    parser.add_argument('--require-closed', action='store_true', help='with --guarantee, fail while any result has an assumed premise')
    args = parser.parse_args(argv)
    suites = resolve_suites(args.suite)
    chunks = {}
    if args.arm_chunk:
        if 'aarch64' not in suites or args.bootstrap_only:
            parser.error('--arm-chunk requires a run including the aarch64 suite')
        chunks['aarch64'] = 'aarch64-apple-darwin'
    if args.require_closed and not args.guarantee:
        parser.error('--require-closed needs --guarantee')
    if args.guarantee and (args.bootstrap_only or not any(SUITES[s][0] in ('check.py', 'x86_check.py') for s in suites)):
        parser.error('--guarantee requires a run including aarch64, x86-linux or x86-macos')
    if args.x86_chunk:
        selected = {s: SUITES[s][1] for s in suites if SUITES[s][0] == 'x86_check.py'}
        if not selected or args.bootstrap_only:
            parser.error('--x86-chunk requires a run including x86-linux or x86-macos')
        chunks.update(selected)

    tc_dir = args.toolchain_dir.expanduser().resolve()
    tc_dir.mkdir(parents=True, exist_ok=True)
    archives = ARCHIVES[host_key()]

    ensure_rust_toolchain()
    lean_bin = ensure_lean(tc_dir, *archives["lean"])
    aeneas_dir = ensure_aeneas(tc_dir, lean_bin, *archives["aeneas"])
    cargo_home = tc_dir / "cargo-home"
    ensure_cargo_cache(cargo_home)
    extra_bin = ensure_gnu_timeout(tc_dir / "bin", os.environ.get("PATH", ""))

    env = proof_env(os.environ, aeneas_dir, lean_bin, cargo_home, extra_bin=extra_bin)
    if args.bootstrap_only:
        print(f"[bootstrap] ready in {tc_dir}")
        return 0

    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    if args.out_dir is None:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="blake3-api-proofs-")
        out_dir = Path(tmp_ctx.name).resolve()
    else:
        out_dir = args.out_dir.expanduser().resolve()
        if out_dir.is_relative_to(ROOT):
            raise SystemExit(f"--out-dir must be outside the repository checkout ({ROOT})")
        out_dir.mkdir(parents=True, exist_ok=False)

    try:
        print(f"[verify] running suites {suites} -> {out_dir}", flush=True)
        results: list[tuple[str, float, dict[str, str]]] = []
        with ThreadPoolExecutor(max_workers=max(1, min(args.jobs, len(suites)))) as pool:
            futs = [pool.submit(run_suite, s, out_dir, env) for s in suites]
            for fut in as_completed(futs):
                name, elapsed, digests = fut.result()
                results.append((name, elapsed, digests))
                print(
                    f"[verify] PASS {name} ({elapsed:.1f}s) "
                    f"dev={digests['dev']} release={digests['release']}",
                    flush=True,
                )
        for suite, target in chunks.items():
            subprocess.run([sys.executable, '-I', '-B', API / 'chunk_call.py', out_dir / suite / 'release',
                            str(max(1, args.jobs)), target], env=env, check=True, timeout=1200)
        if args.controls:
            run_controls(out_dir, env, max(1, args.jobs), discard=tmp_ctx is not None)
        if args.guarantee:
            sys.path.insert(0, str(API))
            import guarantee
            # Per suite: the archive check of one target says nothing about another.
            ran = {suite: {'arm-chunk' if suite == 'aarch64' else 'x86-chunk'} if suite in chunks else set() for suite in suites}
            guarantee.main(out_dir, suites, ran, SUITES, args.require_closed)
        print(f"[verify] ALL {len(results)} suite(s) PASSED (dev + release + leanchecker + leanchecker-paranoid).")
        return 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
