"""Extract unmodified blake3-servil-core public Hasher / HasherCore lifecycle
functions with Charon and Aeneas, prove all 27 Lean 4.36.0 claims against
C2SP Blake3.lean, and replay the exported proof certificate with leanchecker
in both Cargo dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/inc_check.py [OUTPUT_DIR] [TARGET]
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

API = Path(__file__).resolve().parent
INC_DIR = API / 'inc'
ROOT = API.parents[2]
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'inc_api'

START_FROM = (
    'crate::incremental::Hasher::from_core',
    'crate::incremental::Hasher::is_plain',
    'crate::incremental::Hasher::reset',
    'crate::incremental::Hasher::take_held',
    'crate::incremental::Hasher::root_output',
    'crate::incremental::Hasher::finalize',
    'crate::incremental::Hasher::finalize_xof',
    'crate::incremental::Hasher::update',
    'crate::incremental::HasherCore::reset',
    'crate::incremental::HasherCore::push_group',
    'crate::incremental::HasherCore::update',
    'crate::incremental::HasherCore::final_output',
)

OPAQUE = (
    'crate::incremental::stage::Stage',
    'crate::incremental::stage::_::_',
    'crate::incremental::HasherKernels',
    'crate::incremental::HasherHooks',
    'crate::incremental::Pool',
    'crate::incremental::_::assert_not_poisoned',
    'crate::incremental::_::check_room',
    'crate::incremental::_::gather_part',
    'crate::incremental::_::update_groups_guarded',
    'crate::incremental::_::flush_stage_guarded',
    'crate::incremental::_::update_groups',
    'crate::incremental::_::update_pooled',
    'crate::incremental::_::kernels',
    'crate::incremental::kernels_on',
    'crate::incremental::_::subtree_cv',
    'crate::incremental::_::children',
    'crate::incremental::_::cuts',
    'crate::incremental::_::cut',
    'crate::incremental::_::parents',
    'crate::incremental::_::buffer_cap',
    'crate::hasher::CvStack',
    'crate::hasher::ChunkState',
    'crate::hasher::Output',
    'crate::hasher::Kernels',
    'crate::hasher::_::_',
    'crate::hasher::le_bytes',
    'crate::hasher::final_node',
    'crate::hasher::above',
    'crate::hasher::feed',
    'crate::hasher::fill',
    'crate::hasher::push',
    'crate::hasher::parent_output',
    'crate::platform::_::_',
    'crate::platform::_',
    'crate::sme2::_',
    'crate::neon_hybrid::_',
    'crate::tree::_',
    'crate::tree::_::_',
    'crate::hash_one_chunk_root',
    'crate::hash_serial_from',
    'crate::hash_serial_cold',
    'crate::hash_serial_on',
    'crate::compress_chunks_parallel',
    'crate::compress_parents_parallel',
    'crate::prefetch_cold',
    'crate::prefetch_kernels',
    'crate::prefetch_update_kernels',
    'crate::OutputReader',
    'crate::_::new',
    'core::fmt::_',
)

MODULES = ('Contract', 'GroupPush', 'Lifecycle', 'Claims')

CLAIMS = (
    'IncVerify.runtime_consistent',
    'IncVerify.from_core_state_exact',
    'IncVerify.from_core_exact',
    'IncVerify.is_plain_exact',
    'IncVerify.fresh_key_ok',
    'IncVerify.fresh_key_nonfresh_refused',
    'IncVerify.push_group_overflow_refused',
    'IncVerify.push_group_nonempty_chunk_refused',
    'IncVerify.push_group_unaligned_counter_refused',
    'IncVerify.push_group_first_group_two_halves',
    'IncVerify.push_group_later_group_single_cv',
    'IncVerify.take_held_exact',
    'IncVerify.take_held_short_stage_refused',
    'IncVerify.hasher_core_reset_exact',
    'IncVerify.hasher_reset_exact',
    'IncVerify.hasher_reset_recovers_poison',
    'IncVerify.root_output_empty_stage_c2sp',
    'IncVerify.root_output_partial_chunk_c2sp',
    'IncVerify.root_output_unaligned_counter_c2sp',
    'IncVerify.root_output_tail_apart_zero_c2sp',
    'IncVerify.root_output_tail_apart_above_c2sp',
    'IncVerify.finalize_poisoned_refused',
    'IncVerify.finalize_c2sp',
    'IncVerify.finalize_xof_poisoned_refused',
    'IncVerify.finalize_xof_c2sp',
    'IncVerify.update_c2sp',
    'IncVerify.update_split_c2sp',
)

DEFINITIONS = (
    'inc_api.incremental.Hasher.from_core_state',
    'inc_api.incremental.Hasher.from_core',
    'inc_api.incremental.Hasher.is_plain',
    'inc_api.incremental.Hasher.fresh_key',
    'inc_api.incremental.Hasher.take_held',
    'inc_api.incremental.Hasher.root_output',
    'inc_api.incremental.Hasher.finalize',
    'inc_api.incremental.Hasher.finalize_xof',
    'inc_api.incremental.Hasher.update',
    'inc_api.incremental.Hasher.update_longer',
    'inc_api.incremental.Hasher.gather',
    'inc_api.incremental.Hasher.reset',
    'inc_api.incremental.Hasher.count',
    'inc_api.incremental.HasherCore.reset',
    'inc_api.incremental.HasherCore.count',
    'inc_api.incremental.HasherCore.merge_cv_stack',
    'inc_api.incremental.HasherCore.push_cv',
    'inc_api.incremental.HasherCore.push_group',
    'inc_api.incremental.HasherCore.update',
    'inc_api.incremental.HasherCore.final_output',
    'inc_api.incremental.check_input_room',
    'inc_api.hasher.ones',
)


def run(cmd, cwd=None, env=None, out=None, timeout=180):
    p = subprocess.run(
        cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, timeout=timeout,
    )
    if out:
        Path(out).write_text(p.stdout)
    if p.returncode != 0:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def stage_workspace(src_root: Path, dst: Path) -> Path:
    shutil.copytree(
        src_root, dst, symlinks=True,
        ignore=shutil.ignore_patterns('.git', 'target', '.lake', '__pycache__', 'tmp'),
    )
    shutil.copy2(src_root / 'tools' / 'release' / 'Cargo.lock', dst / 'Cargo.lock')
    return dst


def pinned(env, aeb, leanbin):
    assert f'commit-hash: {RUST}' in run(['rustc', '-vV'], env=env)
    assert CHARON in run(['charon', 'version'], env=env)
    assert AENEAS in run(['aeneas', '-version'], env=env)
    assert LEAN in run([str(leanbin / 'lean'), '--version'], env=env)
    spec = ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean'
    assert sha256(spec.read_bytes()).hexdigest() == SPEC_SHA256
    assert (aeb / '.lake/build/lib/lean/Aeneas.olean').is_file()


def check_axioms(text):
    seen = {}
    for line in text.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            seen[m.group(1)] = {x.strip() for x in m.group(2).split(',') if x.strip()}
        elif 'does not depend on any axioms' in line:
            seen[line.split("'")[1]] = set()
    missing = [c for c in CLAIMS if c not in seen]
    assert not missing, f'missing #print axioms for: {missing}'
    for c in CLAIMS:
        bad = seen[c] - certificate.AXIOMS
        assert not bad, f'{c} depends on non-standard axioms: {bad}'
    return {c: sorted(seen[c]) for c in CLAIMS}


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    # Both dev and release preserve both assert!(chunk.count() == 0) and assert!(counter % CHUNKS == 0) in push_group.
    assert dm == 2 and rm == 2, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    # dev has 1 explicit wrapping_add in update_longer (CHUNK_LEN + 1); release adds 4 wrapping ops in
    # check_input_room (1), HasherCore::count (2), and Hasher::count (1).
    assert dw == 1 and rw == 5, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def extract_and_stage(prof: str, target: str, w: Path, staged_src: Path, c_env: dict):
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in START_FROM:
        charon_cmd += ['--start-from', s]
    for o in OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    run(charon_cmd, cwd=staged_src, env=c_env, out=w / 'charon.log', timeout=180)
    run([
        'aeneas', '-backend', 'lean', '-namespace', NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '4000000',
        '-max-recdepth', '4000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)

    shutil.copy2(INC_DIR / 'Api' / 'TypesExternal.lean', w / 'gen' / 'Api' / 'TypesExternal.lean')
    shutil.copy2(INC_DIR / 'Api' / 'FunsExternal.lean', w / 'gen' / 'Api' / 'FunsExternal.lean')
    types_text = (w / 'raw' / 'Types.lean').read_text()
    funs_text = (w / 'raw' / 'Funs.lean').read_text().replace('Aeneas.Std.toStr', 'toStr')
    funs_text = funs_text.replace(f'namespace {NS}\n', f'namespace {NS}\nvariable [IncRuntime]\n', 1)
    (w / 'gen' / 'Api' / 'Types.lean').write_text(types_text)
    (w / 'gen' / 'Api' / 'Funs.lean').write_text(funs_text)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, replay: bool = True) -> dict:
    t0 = time.monotonic()
    w = out_dir / prof
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'))
    extract_and_stage(prof, target, w, staged_src, c_env)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def lean_build(src: Path, obj: Path, root: Path, log: Path):
        return run([
            'timeout', '-k', '2s', '180s', str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=190)

    lean_build(ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', ROOT / 'c2sp' / 'BLAKE3', w / 'blake3.log')
    lean_build(API / 'Checked.lean', w / 'obj' / 'Checked.olean', API, w / 'checked.log')
    for mod in ('TypesExternal', 'Types', 'FunsExternal', 'Funs'):
        lean_build(w / 'gen' / 'Api' / f'{mod}.lean', w / 'obj' / 'Api' / f'{mod}.olean', w / 'gen', w / f'{mod}.log')
    claims_out = ''
    for mod in MODULES:
        out = lean_build(INC_DIR / f'{mod}.lean', w / 'obj' / f'{mod}.olean', INC_DIR, w / f'{mod}.log')
        if mod == 'Claims':
            claims_out = out

    axioms = check_axioms(claims_out)
    rec = {'profile': prof, 'target': target, 'seconds': round(time.monotonic() - t0, 2), 'axioms': axioms}
    if replay:
        ndjson = w / 'proof.ndjson'
        with ndjson.open('wb') as fh:
            p = subprocess.run(
                ['timeout', '-k', '2s', '180s', str(leanbin / 'leanexport'), 'Claims', '--', *CLAIMS],
                env=l_env, stdout=fh, stderr=subprocess.PIPE,
            )
        if p.returncode != 0:
            sys.stderr.write(p.stderr.decode(errors='replace'))
            raise SystemExit(p.returncode)
        digest = sha256(ndjson.read_bytes()).hexdigest()
        rec['certificate'] = certificate.replay(ndjson, digest, CLAIMS, DEFINITIONS)
    print(f'[{target}][inc] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / 'target' / 'verify-inc')
    target = sys.argv[2] if len(sys.argv) > 2 else 'aarch64-apple-darwin'
    shutil.rmtree(out_dir, ignore_errors=True)
    out_dir.mkdir(parents=True)
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)
    staged = stage_workspace(ROOT, out_dir / 'src')
    res = {p: verify_profile(p, target, out_dir, staged, env, aeb, leanbin, replay=True) for p in ('dev', 'release')}
    delta = check_profile_delta(out_dir / 'dev', out_dir / 'release')
    summary = {'target': target, 'claims': len(CLAIMS), 'definitions': len(DEFINITIONS), 'profile_delta': delta, 'profiles': res}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[inc-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
