"""Extract unmodified blake3-servil (threads/) std::io wrappers (OutputReader::read,
Hasher::{new, update, update_reader, finalize, finalize_xof, write, flush}), progressive streaming
I/O (io::{fill, stream_heap, copy_wide}), and heap-backed owning batches (OwnedBatch,
Packed<N>) with Charon + Aeneas, prove 25 Lean claims against C2SP Blake3.lean, and
replay the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/stdio_check.py NEW_DIRECTORY [aarch64-apple-darwin]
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
STDIO_DIR = API / 'stdio'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'threads_std'
TARGET = 'aarch64-apple-darwin'

START_FROM = (
    'crate::wrappers',
    'crate::io::fill',
    'crate::io::stream_heap',
    'crate::io::copy_wide',
    'crate::block::OwnedBatch::new',
    'crate::block::OwnedBatch::message_len',
    'crate::block::OwnedBatch::len',
    'crate::block::OwnedBatch::is_empty',
    'crate::block::OwnedBatch::blocks',
    'crate::block::OwnedBatch::into_blocks',
    'crate::block::OwnedBatch::blocks_mut',
    'crate::block::Packed::new',
)

EXCLUDE = (
    'crate::wrappers::_::update_with_internal',
    'crate::wrappers::_::as_core_slice_mut',
    'crate::wrappers::{core::io::seek::Seek for crate::wrappers::OutputReader}',
)

OPAQUE = (
    'blake3_servil_core::_',
    'blake3_servil_core::_::_',
    'blake3_servil_core::_::_::_',
    'core::io::error::Error',
    'core::io::error::_::kind',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'OwnedAndPacked', 'WrappersAndIo', 'Claims')

CLAIMS = (
    'StdioVerify.runtime_consistent',
    'StdioVerify.capped_reader_model',
    'StdioVerify.owned_batch_new_exact',
    'StdioVerify.owned_batch_new_refuses_slot_overflow',
    'StdioVerify.owned_batch_new_refuses_mul_overflow',
    'StdioVerify.owned_batch_accessors_exact',
    'StdioVerify.owned_batch_blocks_mut_valid',
    'StdioVerify.owned_batch_blocks_mut_refuses',
    'StdioVerify.packed_fits_exact',
    'StdioVerify.packed_new_exact',
    'StdioVerify.packed_new_refuses_overflow',
    'StdioVerify.output_reader_read_exact',
    'StdioVerify.output_reader_read_eof_zero',
    'StdioVerify.hasher_new_update_finalize_c2sp',
    'StdioVerify.hasher_finalize_xof_c2sp',
    'StdioVerify.hasher_write_exact',
    'StdioVerify.hasher_flush_noop',
    'StdioVerify.io_fill_exact',
    'StdioVerify.io_fill_refuses_lying_reader',
    'StdioVerify.io_stream_heap_exact',
    'StdioVerify.io_copy_wide_unhinted_exact',
    'StdioVerify.io_copy_wide_hinted_exact',
    'StdioVerify.io_copy_wide_c2sp_compose',
    'StdioVerify.hasher_update_reader_precheck',
    'StdioVerify.hasher_update_reader_c2sp',
)

DEFINITIONS = (
    'threads_std.block.OwnedBatch.new',
    'threads_std.block.OwnedBatch.impl.message_len',
    'threads_std.block.OwnedBatch.len',
    'threads_std.block.OwnedBatch.is_empty',
    'threads_std.block.OwnedBatch.impl.blocks',
    'threads_std.block.OwnedBatch.into_blocks',
    'threads_std.block.OwnedBatch.blocks_mut',
    'threads_std.block.Packed.FITS',
    'threads_std.block.Packed.new',
    'threads_std.io.fill',
    'threads_std.io.stream_heap',
    'threads_std.io.copy_wide',
    'threads_std.wrappers.OutputReader.Insts.AllocIoReadRead.read',
    'threads_std.wrappers.Hasher.new',
    'threads_std.wrappers.Hasher.update',
    'threads_std.wrappers.Hasher.update_reader',
    'threads_std.wrappers.Hasher.finalize',
    'threads_std.wrappers.Hasher.finalize_xof',
    'threads_std.wrappers.Hasher.Insts.CoreIoWriteWrite.write',
    'threads_std.wrappers.Hasher.Insts.CoreIoWriteWrite.flush',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result threads_std StdioVerify

#check (runtime_consistent : ∃ rt : StdioRuntime, StdioContract rt)
#check (capped_reader_model :
    ∀ (e : core.io.error.Error), e.is_interrupted = false → ∀ (b : U8) (bs : List U8),
      ReadModel (cappedReader e) (some (b :: bs)) [.chunk (b :: bs), .err e])
#check (packed_fits_exact :
    ∀ [StdioRuntime] (N : Usize),
      (N.val = 16 ∨ N.val = 32 ∨ N.val = 64 → block.Packed.FITS N = ok ()) ∧
      (N.val ≠ 16 ∧ N.val ≠ 32 ∧ N.val ≠ 64 → block.Packed.FITS N = fail .assertionFailure))
#check (output_reader_read_exact :
    ∀ [rt : StdioRuntime], StdioContract rt → ∀ (r : wrappers.OutputReader) (buf : Slice U8),
      let n := min buf.val.length (2 ^ 64 - 1 - r.pos.val)
      ∃ (len : Usize) (r' : wrappers.OutputReader) (buf' : Slice U8),
        wrappers.OutputReader.Insts.AllocIoReadRead.read r buf = ok (.Ok len, r', buf') ∧
        len.val = n ∧ r'.stream = r.stream ∧ r'.pos.val = r.pos.val + n ∧
        buf'.val = (List.range n).map (fun i => u8of (r.stream (r.pos.val + i))) ++ buf.val.drop n)
#check (hasher_update_reader_precheck :
    ∀ [rt : StdioRuntime] {R : Type _} (inst : alloc.io.read.Read R)
      (h : wrappers.Hasher) (r : R) (e : Aeneas.Std.Error),
      rt.hasher_update h (Std.Array.to_slice (Std.Array.empty U8)) = fail e →
      wrappers.Hasher.update_reader inst h r = fail e)
#check (hasher_update_reader_c2sp :
    ∀ [rt : StdioRuntime], StdioContract rt → ∀ {R : Type _} (inst : alloc.io.read.Read R)
      (h : wrappers.Hasher) (r : R) (steps : List ReadStep),
      ReadModel inst r steps → h.poisoned = false →
      (∀ c : U64, h.hint = some c → 0 < c.val) →
      (h.absorbed ++ streamBytes steps).length < 2 ^ 64 →
      let saved := { h with absorbed := h.absorbed ++ streamBytes steps }
      ∃ (res : core.result.Result wrappers.Hasher core.io.error.Error)
        (back : core.result.Result wrappers.Hasher core.io.error.Error → wrappers.Hasher)
        (out : blake3_servil_core.Hash),
        wrappers.Hasher.update_reader inst h r = ok (res, back) ∧
        (match streamOutcome steps with
         | .Ok _ => res = .Ok saved ∧ ∀ changed, back (.Ok changed) = changed
         | .Err e => res = .Err e) ∧
        back res = saved ∧ wrappers.Hasher.finalize (back res) = ok out ∧
        bytes out.val = Blake3.blake3 (cvWords h.key) (u8ToWord h.flags)
          (bytes (h.absorbed ++ streamBytes steps)) 32)
#check (io_copy_wide_c2sp_compose :
    ∀ [rt : StdioRuntime], StdioContract rt → ∀ {R : Type _} (inst : alloc.io.read.Read R)
      (h : wrappers.Hasher) (r : R) (steps : List ReadStep),
      ReadModel inst r steps → h.poisoned = false →
      (∀ c : U64, h.hint = some c → 0 < c.val) →
      (h.absorbed ++ streamBytes steps).length < 2 ^ 64 → streamOutcome steps = .Ok () →
      ∃ (h' : wrappers.Hasher) (out : blake3_servil_core.Hash),
        io.copy_wide inst r h = ok (.Ok (), h') ∧
        wrappers.Hasher.finalize h' = ok out ∧
        bytes out.val = Blake3.blake3 (cvWords h.key) (u8ToWord h.flags)
          (bytes (h.absorbed ++ streamBytes steps)) 32)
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
    assert dm == 2 and rm == 2, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    assert dw == 0 and rw == 6, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def bind_reader_residual(funs: str) -> str:
    """Bind only the discarded writeback of update_reader's error conversion."""
    start = 'def wrappers.Hasher.update_reader\n'
    assert funs.count(start) == 1
    before, sep, rest = funs.partition(start)
    reader, end, after = rest.partition('\n\n')
    op = 'core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual'
    args = 'wrappers.Hasher (core.convert.FromSame core.io.error.Error) residual'
    assert reader.count(op) == 1 and re.search(
        r'let \(\w+, _\) ←\n +' + re.escape(op) + r'\n +' + re.escape(args) + r'\n', reader)
    bound = reader.replace(op, 'fromResidualBorrow')
    assert bound.replace('fromResidualBorrow', op) == reader
    return before + sep + bound + end + after


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(STDIO_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(STDIO_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    types = (raw_dir / 'Types.lean').read_text()
    types = types.replace('public import TypesExternal', 'public import Api.TypesExternal')
    (gen_api / 'Types.lean').write_text(types)
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : StdioRuntime]\n', 1)
    (gen_api / 'Funs.lean').write_text(bind_reader_residual(funs))


def extract_and_stage(prof: str, target: str, w: Path, staged_src: Path, c_env: dict):
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in START_FROM:
        charon_cmd += ['--start-from', s]
    for e in EXCLUDE:
        charon_cmd += ['--exclude', e]
    for o in OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--manifest-path', 'threads/Cargo.toml', '--lib', '--locked', '--target', target]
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


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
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

    def compile_lean(src: Path, obj: Path, log: Path, *, root: Path):
        return run([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
            '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=120)

    compile_lean(ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', w / 'Blake3.log', root=ROOT / 'c2sp' / 'BLAKE3')
    compile_lean(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    for m in ('TypesExternal', 'Types', 'FunsExternal', 'Funs'):
        compile_lean(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(STDIO_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=STDIO_DIR)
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
    print(f'[{target}][stdio] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit(f'Usage: python3 -I -B stdio_check.py NEW_DIRECTORY [{TARGET}]')
    out_dir = Path(sys.argv[1]).resolve()
    if out_dir.is_relative_to(ROOT):
        raise SystemExit('stdio_check: choose a new directory outside the checkout')
    target = sys.argv[2] if len(sys.argv) > 2 else TARGET
    if target != TARGET:
        raise SystemExit(f'stdio_check: only {TARGET} is extracted (1 MiB heap cap)')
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
    print(f'[stdio-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
