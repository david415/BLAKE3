"""Extract unmodified blake3-servil-core public TreeHasher and convenience::hash_xof
APIs with Charon + Aeneas, prove 29 Lean claims against C2SP Blake3.lean, and
replay the exported proof certificate with leanchecker in both dev and release
profiles.

Run from the repository root:
    python3 tools/verify/api/tree_check.py [OUTPUT_DIR] [TARGET]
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
TREE_DIR = API / 'tree'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'tree_api'

START_FROM = (
    'crate::convenience::hash_xof',
    'crate::throughput::TreeHasher::new',
    'crate::throughput::TreeHasher::on_this_core',
    'crate::throughput::TreeHasher::platform',
    'crate::throughput::TreeHasher::turn',
    'crate::throughput::TreeHasher::turn_if',
    'crate::throughput::TreeHasher::hash',
    'crate::throughput::TreeHasher::subtree_cv',
    'crate::throughput::TreeHasher::subtree_cv_under',
    'crate::throughput::TreeHasher::subtree_halves',
    'crate::throughput::TreeHasher::last_cv',
    'crate::throughput::TreeHasher::root_children',
    'crate::throughput::TreeHasher::root_hash',
    'crate::throughput::last_max',
    'crate::throughput::left_len',
)

OPAQUE = (
    'crate::domain::_::from_mode',
    'crate::platform::_',
    'crate::platform::_::_',
    'crate::neon_hybrid::_',
    'crate::throughput::aarch64_parent_compress',
    'crate::throughput::_::cv_on',
    'crate::throughput::_::halves_on',
    'crate::hash_one_block_root',
    'crate::hash_serial_on',
    'crate::incremental::_',
    'crate::incremental::_::_',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'LeftAndLast', 'RootAndApi', 'Claims')

CLAIMS = (
    'TreeVerify.runtime_consistent',
    'TreeVerify.left_len_c2sp',
    'TreeVerify.left_len_bounds',
    'TreeVerify.left_len_refuses',
    'TreeVerify.last_max_zero',
    'TreeVerify.last_max_pos',
    'TreeVerify.last_max_refuses',
    'TreeVerify.tree_hasher_new_c2sp',
    'TreeVerify.tree_hasher_on_this_core_exact',
    'TreeVerify.tree_hasher_platform_dispatch',
    'TreeVerify.tree_hasher_turn_threshold',
    'TreeVerify.tree_hasher_hash_c2sp',
    'TreeVerify.subtree_cv_c2sp',
    'TreeVerify.subtree_cv_refuses_bad_len',
    'TreeVerify.subtree_cv_under_pins_core',
    'TreeVerify.subtree_cv_under_c2sp',
    'TreeVerify.subtree_halves_c2sp',
    'TreeVerify.subtree_halves_refuses_level_zero',
    'TreeVerify.last_cv_c2sp',
    'TreeVerify.last_cv_refuses_empty',
    'TreeVerify.last_cv_refuses_oversized',
    'TreeVerify.root_children_valid',
    'TreeVerify.root_children_refuses_unset',
    'TreeVerify.root_children_refuses_nonzero_index',
    'TreeVerify.root_children_refuses_chunk_mismatch',
    'TreeVerify.root_children_refuses_len_mismatch',
    'TreeVerify.root_hash_c2sp',
    'TreeVerify.root_hash_refuses_truncation',
    'TreeVerify.hash_xof_c2sp',
)

DEFINITIONS = (
    'tree_api.convenience.hash_xof',
    'tree_api.throughput.TreeHasher.new',
    'tree_api.throughput.TreeHasher.impl.on_this_core',
    'tree_api.throughput.TreeHasher.platform',
    'tree_api.throughput.TreeHasher.turn_if',
    'tree_api.throughput.TreeHasher.turn',
    'tree_api.throughput.TreeHasher.hash',
    'tree_api.throughput.TreeHasher.hash_long',
    'tree_api.throughput.TreeHasher.bare_root_hash',
    'tree_api.throughput.TreeHasher.subtree_cv_on_platform',
    'tree_api.throughput.TreeHasher.subtree_cv',
    'tree_api.throughput.TreeHasher.subtree_cv_under',
    'tree_api.throughput.TreeHasher.subtree_halves',
    'tree_api.throughput.TreeHasher.last_cv',
    'tree_api.throughput.TreeHasher.root_children',
    'tree_api.throughput.TreeHasher.root_hash',
    'tree_api.throughput.last_max',
    'tree_api.throughput.left_len',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result tree_api TreeVerify

#check (runtime_consistent : ∃ rt : TreeRuntime, TreeContract rt)
#check (left_len_c2sp :
    ∀ [TreeRuntime] (len : U64), 1024 < len.val →
      ∃ out : U64, throughput.left_len len = ok out ∧
        out.val = 1024 * Blake3.leftCount ((len.val + 1023) / 1024))
#check (tree_hasher_hash_c2sp :
    ∀ [rt : TreeRuntime], TreeContract rt →
      ∀ (th : throughput.TreeHasher) (input : Slice U8),
        ∃ out : Hash,
          throughput.TreeHasher.hash th input = ok out ∧
          bytes out.val =
            Blake3.blake3 (cvWords th.domain.key) (u8ToWord th.domain.flags) (bytes input.val) 32)
#check (root_hash_c2sp :
    ∀ [rt : TreeRuntime], TreeContract rt →
      ∀ (th : throughput.TreeHasher) (left : throughput.Cv) (right : throughput.LastCv)
        (len : U64) (l : Nat),
        l ≤ 53 → left.place.val = placeNat l 0 → right.first_chunk.val = 2 ^ l →
        1024 * 2 ^ l + right.len.val = len.val →
        ∃ out : Hash,
          throughput.TreeHasher.root_hash th left right len = ok out ∧
          bytes out.val =
            c2spParentRootBytes (cvWords th.domain.key) (u8ToWord th.domain.flags)
              left.value right.value)
#check (hash_xof_c2sp :
    ∀ [rt : TreeRuntime], TreeContract rt → ∀ (mode : Mode) (input : Slice U8),
      ∃ r : OutputReader,
        convenience.hash_xof mode input = ok r ∧
        r.position_within_block = 0#u8 ∧
        r.cache_valid = false ∧
        ∀ outLen : Nat,
          Blake3.output (outputToNode r.inner) outLen =
            Blake3.blake3 (modeKey mode) (modeFlags mode) (bytes input.val) outLen)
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
    assert dw == 0 and rw == 27, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(TREE_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(TREE_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    types = (raw_dir / 'Types.lean').read_text()
    types = types.replace('public import TypesExternal', 'public import Api.TypesExternal')
    (gen_api / 'Types.lean').write_text(types)
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : TreeRuntime]\n', 1)
    (gen_api / 'Funs.lean').write_text(funs)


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

    prepare_generated(w / 'raw', w / 'gen' / 'Api')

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
        out = compile_lean(TREE_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=TREE_DIR)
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
    print(f'[{target}][tree] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / 'target' / 'verify-tree')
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
    print(f'[tree-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
