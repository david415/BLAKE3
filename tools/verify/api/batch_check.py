"""Extract unmodified blake3-servil-core batch/slot/Prepared/SME2-sizing APIs
(src/block.rs and src/many.rs) with Charon + Aeneas, prove 27 zero-runtime-axiom
Lean claims, and replay the exported proof certificate with leanchecker in both
dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/batch_check.py [OUTPUT_DIR] [TARGET]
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
BATCH_DIR = API / 'batch'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'batch_api'

START_FROM = (
    'crate::block::blocks_per',
    'crate::block::batch_slot_bytes',
    'crate::block::Batch::from_blocks',
    'crate::block::Batch::message_len',
    'crate::block::Batch::len',
    'crate::block::Batch::is_empty',
    'crate::block::Batch::blocks',
    'crate::block::Part::from_checked_slots',
    'crate::block::Prepared::part',
    'crate::many::slot_len',
    'crate::many::packed',
    'crate::many::assert_slots',
    'crate::many::chunked',
    'crate::many::sme2_chunked_min',
    'crate::many::sme2_sized',
)

OPAQUE = (
    'crate::block::_::bytes',
    'core::fmt',
    'core::panicking::assert_failed',
)

MODULES = ('BlockSlots', 'ManySlots', 'Claims')

CLAIMS = (
    'BatchVerify.blocks_per_exact',
    'BatchVerify.batch_slot_bytes_exact',
    'BatchVerify.batch_slot_bytes_refuses_overflow',
    'BatchVerify.batch_slot_bytes_refuses_partial',
    'BatchVerify.batch_from_blocks_valid',
    'BatchVerify.batch_from_blocks_refuses_unaligned',
    'BatchVerify.batch_accessors_exact',
    'BatchVerify.part_from_checked_slots_valid',
    'BatchVerify.part_from_checked_slots_refuses',
    'BatchVerify.part_from_checked_slots_refuses_overflow',
    'BatchVerify.prepared_part_exact',
    'BatchVerify.prepared_part_refuses_inverted',
    'BatchVerify.prepared_part_refuses_oob',
    'BatchVerify.slot_len_exact',
    'BatchVerify.slot_len_refuses_overflow',
    'BatchVerify.packed_exact',
    'BatchVerify.assert_slots_valid',
    'BatchVerify.assert_slots_refuses_bad_slot',
    'BatchVerify.assert_slots_refuses_wrong_len',
    'BatchVerify.chunked_exact',
    'BatchVerify.sme2_chunked_min_exact',
    'BatchVerify.sme2_sized_zero_false',
    'BatchVerify.sme2_sized_packed',
    'BatchVerify.sme2_sized_one_block',
    'BatchVerify.sme2_sized_single_chunk',
    'BatchVerify.sme2_sized_chunked',
    'BatchVerify.sme2_sized_long',
)

DEFINITIONS = (
    'batch_api.block.blocks_per',
    'batch_api.block.batch_slot_bytes',
    'batch_api.block.Batch.from_blocks',
    'batch_api.block.Batch.impl.message_len',
    'batch_api.block.Batch.len',
    'batch_api.block.Batch.is_empty',
    'batch_api.block.Batch.impl.blocks',
    'batch_api.block.Part.from_checked_slots',
    'batch_api.block.Prepared.part.default',
    'batch_api.many.slot_len',
    'batch_api.many.packed',
    'batch_api.many.assert_slots',
    'batch_api.many.chunked',
    'batch_api.many.sme2_chunked_min',
    'batch_api.many.sme2_sized',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result batch_api BatchVerify

#check (blocks_per_exact :
    ∀ len : Usize, ∃ out : Usize, block.blocks_per len = ok out ∧ out.val = blocksPerNat len.val)
#check (part_from_checked_slots_valid :
    ∀ (bytes : Slice U8) (message_len slot : Usize),
      message_len.val ≤ UScalar.max .Usize - 63 →
      (slot.val = slotLenNat message_len.val ∨ packedProp message_len.val slot.val) →
      bytes.val.length % slot.val = 0 →
      block.Part.from_checked_slots bytes message_len slot = ok { bytes, message_len, slot })
#check (part_from_checked_slots_refuses_overflow :
    ∀ (bytes : Slice U8) (message_len slot : Usize),
      UScalar.max .Usize - 63 < message_len.val →
      block.Part.from_checked_slots bytes message_len slot = fail .assertionFailure)
#check (assert_slots_valid :
    ∀ (input : Slice U8) (len slot count : Usize),
      len.val ≤ UScalar.max .Usize - 63 →
      (slot.val = slotLenNat len.val ∨ packedProp len.val slot.val) →
      input.val.length = slot.val * count.val →
      ZeroPadded input.val len.val slot.val →
      many.assert_slots input len slot count = ok ())
#check (assert_slots_refuses_wrong_len :
    ∀ (input : Slice U8) (len slot count : Usize),
      len.val ≤ UScalar.max .Usize - 63 →
      (slot.val = slotLenNat len.val ∨ packedProp len.val slot.val) →
      input.val.length ≠ slot.val * count.val →
      many.assert_slots input len slot count = fail .panic)
#check (sme2_sized_chunked :
    ∀ (len slot count : Usize), 1025 ≤ len.val → len.val ≤ 15360 → 0 < count.val →
      many.sme2_sized len slot count =
        ok (decide (sme2ChunkedMinSpec ((len.val + 1023) / 1024) ≤ count.val)))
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
    assert dm == 5 and rm == 4, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    assert dw == 2 and rw == 4, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(BATCH_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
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
            '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
            '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=120)

    compile_lean(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    for m in ('Types', 'FunsExternal', 'Funs'):
        compile_lean(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(BATCH_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=BATCH_DIR)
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
    print(f'[{target}][batch] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / 'target' / 'verify-batch')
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
    print(f'[batch-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
