"""Extract unmodified blake3-servil-core hasher/incremental/Hash/convenience APIs
with Charon + Aeneas, prove 21 Lean claims against C2SP Blake3.lean, and replay
the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/hasher_check.py [OUTPUT_DIR] [TARGET]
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

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
HASHER_DIR = API / 'hasher'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'hasher_api'

START_FROM = (
    'crate::hasher::push',
    'crate::hasher::fill',
    'crate::Hash::from_slice',
    'crate::Hash::from_bytes',
    'crate::Hash::as_bytes',
    'crate::convenience::hash',
    'crate::incremental::check_input_room',
    'crate::incremental::Hasher::mark_finishing',
    'crate::incremental::Hasher::clear_finishing',
    'crate::incremental::Hasher::count',
    'crate::incremental::Hasher::is_plain_single_chunk_staged',
    'crate::incremental::HasherState::encode',
    'crate::incremental::HasherState::decode',
    'crate::incremental::HasherState::from_hint',
)

OPAQUE = (
    'crate::hasher::CvStack',
    'crate::hasher::_::merge',
    'crate::hasher::_::push',
    'crate::incremental::stage::Stage',
    'crate::incremental::stage::_::len',
    'crate::incremental::_::assert_not_poisoned',
    'crate::hash_serial_cold',
    'crate::platform::_::compress_in_place',
    'crate::platform::_::compress_blocks',
    'crate::platform::_::compress_xof',
    'crate::platform::_::xof_many',
    'crate::platform::_::simd_degree',
    'crate::platform::_::hash_many',
    'crate::platform::_::detect',
    'core::fmt::_',
)

MODULES = ('Contract', 'HashApi', 'State', 'StackFill', 'Claims')

CLAIMS = (
    'HasherVerify.runtime_consistent',
    'HasherVerify.hash_bytes_roundtrip',
    'HasherVerify.hash_from_slice_ok',
    'HasherVerify.hash_from_slice_err',
    'HasherVerify.convenience_hash_c2sp',
    'HasherVerify.hint_code_from_hint_exact',
    'HasherVerify.hasher_state_decode_encode',
    'HasherVerify.hasher_state_from_hint_ready',
    'HasherVerify.check_input_room_ok',
    'HasherVerify.check_input_room_overflow',
    'HasherVerify.mark_finishing_exact',
    'HasherVerify.clear_finishing_exact',
    'HasherVerify.domain_is_plain_exact',
    'HasherVerify.hasher_core_count_exact',
    'HasherVerify.hasher_count_exact',
    'HasherVerify.is_plain_single_chunk_staged_exact',
    'HasherVerify.hasher_ones_exact',
    'HasherVerify.hasher_push_exact',
    'HasherVerify.hasher_fill_empty_noop',
    'HasherVerify.hasher_fill_partial_no_rollover',
    'HasherVerify.hasher_fill_rollover_exact',
)

DEFINITIONS = (
    'hasher_api.Hash.as_bytes',
    'hasher_api.Hash.from_bytes',
    'hasher_api.Hash.from_slice',
    'hasher_api.convenience.hash',
    'hasher_api.incremental.HintCode.from_hint',
    'hasher_api.incremental.HasherState.encode',
    'hasher_api.incremental.HasherState.decode',
    'hasher_api.incremental.HasherState.from_hint',
    'hasher_api.incremental.check_input_room',
    'hasher_api.incremental.Hasher.mark_finishing',
    'hasher_api.incremental.Hasher.clear_finishing',
    'hasher_api.domain.Domain.is_plain',
    'hasher_api.incremental.HasherCore.count',
    'hasher_api.incremental.Hasher.count',
    'hasher_api.incremental.Hasher.is_plain_single_chunk_staged',
    'hasher_api.hasher.ones',
    'hasher_api.hasher.push',
    'hasher_api.hasher.fill',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result hasher_api HasherVerify

#check (runtime_consistent : ∃ rt : HasherRuntime, RuntimeContract rt)
#check (hash_from_slice_ok :
    ∀ [HasherRuntime] (s : S U8), s.val.length = 32 →
      ∃ h : Hash, Hash.from_slice s = ok (.Ok h) ∧ h.val = s.val)
#check (convenience_hash_c2sp :
    ∀ [rt : HasherRuntime], RuntimeContract rt → ∀ (input : S U8),
      ∃ h : Hash, convenience.hash input = ok h ∧ h.val.map byte = c2spHash input.val)
#check (hint_code_from_hint_exact :
    ∀ [HasherRuntime] (hint : Option U64),
      ∃ c : incremental.HintCode,
        incremental.HintCode.from_hint hint = ok c ∧
        c.val = hintCodeSpec (hint.map UScalar.val) ∧ c.val ≤ 253)
#check (hasher_state_decode_encode :
    ∀ [HasherRuntime] (ps : incremental.PackedState),
      (match ps with | .Ready c => c.val ≤ 253 | .Finishing c => c.val ≤ 253 | .Poisoned => True) →
      (do let s ← incremental.HasherState.encode ps; incremental.HasherState.decode s) = ok ps)
#check (check_input_room_ok :
    ∀ [HasherRuntime] (count : U64) (incoming : Usize),
      count.val + incoming.val < 2 ^ 64 → incremental.check_input_room count incoming = ok ())
#check (check_input_room_overflow :
    ∀ [HasherRuntime] (count : U64) (incoming : Usize),
      2 ^ 64 ≤ count.val + incoming.val → incremental.check_input_room count incoming = fail .panic)
#check (mark_finishing_exact :
    ∀ [rt : HasherRuntime], RuntimeContract rt → ∀ (h : incremental.Hasher),
      (h.state = 512#u16 → incremental.Hasher.mark_finishing h = fail .panic) ∧
      (h.state ≠ 512#u16 →
        incremental.Hasher.mark_finishing h =
          ok (decide ((h.state &&& 256#u16) ≠ 0#u16), { h with state := h.state ||| 256#u16 })))
#check (clear_finishing_exact :
    ∀ [rt : HasherRuntime], RuntimeContract rt → ∀ (h : incremental.Hasher),
      incremental.Hasher.clear_finishing h = ok { h with state := h.state &&& ~~~256#u16 } ∧
      ((h.state &&& 256#u16) = 0#u16 → h.state ≠ 512#u16 →
        (do let (was, h1) ← incremental.Hasher.mark_finishing h
            let h2 ← incremental.Hasher.clear_finishing h1
            ok (was, h2)) = ok (false, h)) ∧
      (h.state = 512#u16 → incremental.Hasher.clear_finishing h = ok h))
#check (hasher_push_exact :
    ∀ [rt : HasherRuntime], RuntimeContract rt →
      ∀ {H : Type} (hi : hasher.Hooks H) (k : hasher.Kernels H)
        (stack : hasher.CvStack) (initial counter : U64),
        initial.val ≤ counter.val → ∀ (cv : CvBytes),
        ∃ (diff : U64) (merged : hasher.CvStack),
          diff.val = counter.val - initial.val ∧
          hasher.push hi k stack initial cv counter = ok (merged ++ [cv]) ∧
          merged.length ≤ max (popcount64 diff) stack.length ∧
          (popcount64 diff ≤ stack.length → (merged ++ [cv]).length = popcount64 diff + 1))
"""


def run(cmd, *, cwd=None, env=None, out=None, timeout=None):
    if timeout is not None:
        cmd = ['timeout', '-k', '2s', f'{timeout}s', *cmd]
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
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
    assert dm == 1 and rm == 1, (dm, rm)
    dw = sum(df.count(w) for w in ('wrapping_add', 'wrapping_sub', 'wrapping_mul'))
    rw = sum(rf.count(w) for w in ('wrapping_add', 'wrapping_sub', 'wrapping_mul'))
    assert dw == 0 and rw == 18, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    t0 = time.monotonic()
    w = out_dir / prof
    shutil.rmtree(w, ignore_errors=True)
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'))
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
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)

    shutil.copy2(HASHER_DIR / 'Api' / 'TypesExternal.lean', w / 'gen' / 'Api' / 'TypesExternal.lean')
    shutil.copy2(HASHER_DIR / 'Api' / 'FunsExternal.lean', w / 'gen' / 'Api' / 'FunsExternal.lean')
    (w / 'gen' / 'Api' / 'Types.lean').write_text(
        (w / 'raw' / 'Types.lean').read_text().replace('public import TypesExternal', 'public import Api.TypesExternal')
    )
    funs = (w / 'raw' / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : HasherRuntime]\n', 1)
    (w / 'gen' / 'Api' / 'Funs.lean').write_text(funs)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def compile_lean(src: Path, obj: Path, log: Path, *, root: Path):
        return run([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=120)

    compile_lean(ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', w / 'Blake3.log', root=ROOT / 'c2sp' / 'BLAKE3')
    compile_lean(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    for m in ('TypesExternal', 'Types', 'FunsExternal', 'Funs'):
        compile_lean(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(HASHER_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=HASHER_DIR)
        if m == 'Claims':
            axioms = check_axioms(out)

    sig = w / 'Signatures.lean'
    sig.write_text(SIGNATURES)
    compile_lean(sig, w / 'obj' / 'Signatures.olean', w / 'Signatures.log', root=w)

    rec = {'profile': prof, 'target': target, 'claims': len(CLAIMS), 'axioms': axioms, 'seconds': round(time.monotonic() - t0, 2)}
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
    print(f'[{target}][hasher] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / 'target' / 'verify-hasher')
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
    print(f'[hasher-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
