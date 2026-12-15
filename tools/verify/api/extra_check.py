"""Extract unmodified blake3-servil-core constant-time, C ABI descriptor,
Domain/Mode key-derivation, and parallel Merkle-tree algebra APIs with
Charon + Aeneas, prove 27 Lean claims against C2SP Blake3.lean, and replay
the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/extra_check.py [OUTPUT_DIR] [TARGET]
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
EXTRA_DIR = API / 'extra'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'extra_api'

START_FROM = (
    'crate::ct::eq_slice_32',
    'crate::throughput::level_of',
    'crate::throughput::subtree_place',
    'crate::throughput::half_places',
    'crate::throughput::Cv::halves_bytes',
    'crate::throughput::Cv::as_bytes',
    'crate::throughput::Cv::level',
    'crate::throughput::Cv::index',
    'crate::throughput::LastCv::as_bytes',
    'crate::throughput::LastCv::first_chunk',
    'crate::throughput::LastCv::len',
    'crate::throughput::TreeHasher::of_domain',
    'crate::throughput::TreeHasher::last_parent_cv',
    'crate::throughput::context_key',
    'crate::domain::Domain::from_mode',
    'crate::domain::Domain::key',
    'crate::domain::Domain::flags',
    'crate::ContextKey::as_bytes',
    'crate::ContextKey::from_bytes',
    'crate::HexHash::as_bytes',
    'crate::Hash::as_slice',
    'crate::output_common::Input::new',
)

OPAQUE = (
    'crate::ct::eq_32',
    'crate::throughput::_::bare_parent_cv',
    'crate::hash_serial',
    'crate::platform::words_from_le_bytes_32',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'CtDesc', 'DomainMode', 'TreeAlgebra', 'Claims')

CLAIMS = (
    'ExtraVerify.runtime_consistent',
    'ExtraVerify.eq_slice_32_wrong_len',
    'ExtraVerify.eq_slice_32_exact',
    'ExtraVerify.context_key_roundtrip',
    'ExtraVerify.hash_as_slice_exact',
    'ExtraVerify.hex_hash_as_bytes_exact',
    'ExtraVerify.input_new_zero_pad',
    'ExtraVerify.context_key_c2sp',
    'ExtraVerify.domain_plain_c2sp',
    'ExtraVerify.domain_from_mode_plain',
    'ExtraVerify.domain_from_mode_keyed',
    'ExtraVerify.domain_from_mode_derive_key',
    'ExtraVerify.domain_from_mode_derive_key_with',
    'ExtraVerify.tree_hasher_of_domain_exact',
    'ExtraVerify.level_of_exact',
    'ExtraVerify.level_of_refuses',
    'ExtraVerify.place_exact',
    'ExtraVerify.place_invalid',
    'ExtraVerify.subtree_place_exact',
    'ExtraVerify.subtree_place_refuses_bad_len',
    'ExtraVerify.half_places_exact',
    'ExtraVerify.cv_accessors_exact',
    'ExtraVerify.last_cv_accessors_exact',
    'ExtraVerify.halves_bytes_exact',
    'ExtraVerify.halves_bytes_refuses',
    'ExtraVerify.last_parent_cv_c2sp',
    'ExtraVerify.last_parent_cv_refuses_non_siblings',
)

DEFINITIONS = (
    'extra_api.ct.eq_slice_32',
    'extra_api.ContextKey.from_bytes',
    'extra_api.ContextKey.as_bytes',
    'extra_api.Hash.as_slice',
    'extra_api.HexHash.as_bytes',
    'extra_api.output_common.Input.new',
    'extra_api.throughput.context_key',
    'extra_api.domain.Domain.plain',
    'extra_api.domain.Domain.from_mode',
    'extra_api.domain.Domain.impl.key',
    'extra_api.domain.Domain.impl.flags',
    'extra_api.throughput.TreeHasher.of_domain',
    'extra_api.throughput.level_of',
    'extra_api.throughput.place',
    'extra_api.throughput.subtree_place',
    'extra_api.throughput.half_places',
    'extra_api.throughput.Cv.as_bytes',
    'extra_api.throughput.Cv.level',
    'extra_api.throughput.Cv.index',
    'extra_api.throughput.Cv.halves_bytes',
    'extra_api.throughput.LastCv.as_bytes',
    'extra_api.throughput.LastCv.impl.first_chunk',
    'extra_api.throughput.LastCv.impl.len',
    'extra_api.throughput.TreeHasher.last_parent_cv',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result extra_api ExtraVerify

#check (runtime_consistent : ∃ rt : ExtraRuntime, ExtraContract rt)
#check (eq_slice_32_exact :
    ∀ [rt : ExtraRuntime], ExtraContract rt → ∀ (a : CvBytes) (b : Slice U8),
      ct.eq_slice_32 a b = ok (decide (b.val = a.val)))
#check (input_new_zero_pad :
    ∀ [ExtraRuntime] (block : Std.Array U8 64#usize) (cv : CV) (len flags : U8),
      ∃ inp : output_common.Input,
        output_common.Input.new block cv len flags = ok inp ∧
        inp.block = block ∧ inp.cv = cv ∧ inp.len = len ∧ inp.flags = flags ∧
        inp._pad.val = [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
#check (context_key_c2sp :
    ∀ [rt : ExtraRuntime], ExtraContract rt → ∀ (context : Str),
      ∃ ck : ContextKey,
        throughput.context_key context = ok ck ∧
        bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes context.val) 32)
#check (domain_from_mode_derive_key :
    ∀ [rt : ExtraRuntime], ExtraContract rt → ∀ (ctx : Str),
      ∃ d : domain.Domain,
        domain.Domain.from_mode (.DeriveKey ctx) = ok d ∧
        cvWords d.key = Blake3.wordsLE (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32) 0 8 ∧
        UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL)
#check (level_of_exact :
    ∀ [ExtraRuntime] (len : U64) (k : Nat), k ≤ 53 → len.val = 1024 * 2 ^ k →
      ∃ out : U32, throughput.level_of len = ok out ∧ out.val = k)
#check (last_parent_cv_c2sp :
    ∀ [rt : ExtraRuntime], ExtraContract rt →
      ∀ (th : throughput.TreeHasher) (left : throughput.Cv) (right : throughput.LastCv) (l k : Nat),
        ValidPlace l (2 * k) → left.place.val = placeNat l (2 * k) →
        right.first_chunk.val = (2 * k + 1) * 2 ^ l → 1024 * 2 ^ l + right.len.val < 2 ^ 64 →
        ∃ out : throughput.LastCv,
          throughput.TreeHasher.last_parent_cv th left right = ok out ∧
          out.first_chunk.val = 2 * k * 2 ^ l ∧
          out.len.val = 1024 * 2 ^ l + right.len.val ∧
          (bytes out.value.val).data.toList =
            c2spParentCv (cvWords th.domain.key)
              (UInt32.ofBitVec (th.domain.flags.bv.zeroExtend 32)) left.value right.value)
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
    assert dm == 6 and rm == 6, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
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

    shutil.copy2(EXTRA_DIR / 'Api' / 'FunsExternal.lean', w / 'gen' / 'Api' / 'FunsExternal.lean')
    shutil.copy2(w / 'raw' / 'Types.lean', w / 'gen' / 'Api' / 'Types.lean')
    funs = (w / 'raw' / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : ExtraRuntime]\n', 1)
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
    for m in ('Types', 'FunsExternal', 'Funs'):
        compile_lean(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(EXTRA_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=EXTRA_DIR)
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
    print(f'[{target}][extra] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / 'target' / 'verify-extra')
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
    print(f'[extra-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
