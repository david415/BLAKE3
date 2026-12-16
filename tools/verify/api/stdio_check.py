"""Extract unmodified blake3-servil (threads/) std::io wrappers (OutputReader::{read, seek},
Hasher::{new, update, update_reader, finalize, finalize_xof, write, flush}), progressive streaming
I/O (io::{fill, stream_heap, copy_wide}), and heap-backed owning batches (OwnedBatch,
Packed<N>) with Charon + Aeneas, prove 41 Lean claims against C2SP Blake3.lean, and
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
import seek_error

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
)

OPAQUE = (
    'blake3_servil_core::_',
    'blake3_servil_core::_::_',
    'blake3_servil_core::_::_::_',
    'core::io::error::Error',
    'core::io::error::_::kind',
    'alloc::io::error::_',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'OwnedAndPacked', 'WrappersAndIo', 'Seek', 'SeekRead', 'Claims')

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
    'StdioVerify.Seek.relative',
    'StdioVerify.Seek.from_end',
    'StdioVerify.Seek.absolute',
    'StdioVerify.Seek.current',
    'StdioVerify.Seek.before_start',
    'StdioVerify.Seek.consistent',
    'StdioVerify.Seek.cursor',
    'StdioVerify.Seek.clamped',
    'StdioVerify.Seek.inverse',
    'StdioVerify.Seek.stream_length',
    'StdioVerify.Seek.stream_prefix',
    'StdioVerify.Seek.window',
    'StdioVerify.Seek.one',
    'StdioVerify.Seek.at_eof',
    'StdioVerify.Seek.history',
    'StdioVerify.Seek.finalized',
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
    'threads_std.wrappers.OutputReader.Insts.CoreIoSeekSeek.seek',
    'threads_std.wrappers.OutputReader.set_position',
    'threads_std.wrappers.OutputReader.position',
    'threads_std.blake3_servil_core.OutputReader.set_position',
    'threads_std.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from',
    'threads_std.alloc.io.error.Error.new',
    'StdioVerify.Seek.Sets',
    'StdioVerify.Seek.target',
    'StdioVerify.Seek.after',
    'StdioVerify.Seek.answer',
    'StdioVerify.Seek.output',
    'StdioVerify.Seek.issue',
    'StdioVerify.Seek.predict',
    'StdioVerify.Seek.play',
    'StdioVerify.Seek.plan',
    'Blake3.blake3',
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
#check (Seek.consistent : ∃ lib, StdioContract lib ∧ Seek.Sets lib)
#check (Seek.from_end :
    ∀ [rt : StdioRuntime] (r : wrappers.OutputReader) (d : I64),
      wrappers.OutputReader.Insts.CoreIoSeekSeek.seek r (.End d) =
        ok (.Err (rt.io_error .InvalidInput (threads_std.toStr "seek from end not supported")),r))
#check (Seek.absolute :
    ∀ [StdioRuntime] (r : wrappers.OutputReader) (p : U64),
      wrappers.OutputReader.Insts.CoreIoSeekSeek.seek r (.Start p) = Seek.move r p)
#check (Seek.current :
    ∀ [rt : StdioRuntime] (r : wrappers.OutputReader) (d : I64),
      wrappers.OutputReader.Insts.CoreIoSeekSeek.seek r (.Current d) =
        Std.bind (rt.xof_position r) fun now =>
          if (now.val : Int) + d.val < 0 then
            ok (.Err (rt.io_error .InvalidInput (threads_std.toStr "seek before start")),r)
          else Seek.move r (Seek.clip ((now.val : Int) + d.val).toNat))
#check (Seek.cursor :
    ∀ [rt : StdioRuntime], (∀ r, rt.xof_position r = ok r.pos) → Seek.Sets rt →
      ∀ (r : wrappers.OutputReader) (q : core.io.seek.SeekFrom),
        wrappers.OutputReader.Insts.CoreIoSeekSeek.seek r q =
          ok (Seek.answer r.pos q,{ r with pos := Seek.after r.pos q }))
#check (Seek.finalized :
    ∀ [rt : StdioRuntime], StdioContract rt → Seek.Sets rt → ∀ h : wrappers.Hasher,
      h.poisoned = false → ∀ requests : List Seek.Request,
        ∃ r last, wrappers.Hasher.finalize_xof h = ok r ∧ r.pos = 0#u64 ∧
          Seek.play r requests = ok ((Seek.plan h 0#u64 requests).1,last) ∧
          last.pos = (Seek.plan h 0#u64 requests).2 ∧ Seek.Matches h last)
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
    dw, rw = df.count('wrapping_'), rf.count('wrapping_')
    assert dw == 0 and rw == 7, (dw, rw)
    # Compare operands and widths, not only counts. This comparison is
    # never fed to Lean: both lowered forms have to pass their own proofs.
    for wrapped, checked in (
        ('lift (Std.Usize.wrapping_sub i1 filled)', 'i1 - filled'),
        ('lift (Std.Usize.wrapping_sub i3 filled)', 'i3 - filled'),
        ('lift (Std.Usize.wrapping_add filled n)', 'filled + n'),
        ('lift (Std.Usize.wrapping_add start filled)', 'start + filled'),
        ('lift (Std.Usize.wrapping_mul i3 4#usize)', 'i3 * 4#usize'),
        ('ok (Std.U64.wrapping_sub core.num.U64.MAX i)', 'core.num.U64.MAX - i'),
        ('lift (Std.I128.wrapping_add i1 i2)', 'i1 + i2'),
    ):
        assert rf.count(wrapped) == 1, wrapped
        rf = rf.replace(wrapped, checked)
    assert rf.split() == df.split(), 'unaudited stdio profile difference'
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
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    funs = (raw_dir / 'Funs.lean').read_text()
    marker = f'namespace {NS}\n'
    param = 'variable [rt : StdioRuntime]\n'
    assert funs.count(marker) == 1 and param not in funs and 'fromResidualBorrow' not in funs
    bound = bind_reader_residual(funs.replace(marker, marker + param))
    op = 'core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual'
    assert bound.replace('fromResidualBorrow', op).replace(param, '') == funs
    (gen_api / 'Funs.lean').write_text(bound)


def check_seek(raw: Path):
    meta = json.loads((raw / 'translation.json').read_bytes())
    assert (meta['charon_version'], meta['aeneas_version'], meta['crate']) == (CHARON, AENEAS, 'blake3_servil')
    seek, = [f for f in meta['functions'] if f['lean_name'] == NS + '.wrappers.OutputReader.Insts.CoreIoSeekSeek.seek']
    assert seek['is_local'] and not seek['is_opaque'] and seek['lean_file'] == 'Funs.lean'
    assert seek['source']['file'] == 'threads/src/wrappers.rs'
    templates = (raw / 'FunsExternal_Template.lean').read_text()
    text = ' '.join(re.sub(r'/-.*?-/', '', templates, flags=re.S).split())
    for signature in (
        'axiom U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from '
        ': Std.I128 → Result (core.result.Result Std.U64 core.num.error.TryFromIntError)',
        'axiom alloc.io.error.Error.new {E : Type _} : core.io.error.ErrorKind → E → Result core.io.error.Error',
    ):
        assert text.count(signature) == 1, signature


def template_digests(raw: Path) -> dict:
    # Templates are reviewed, never imported. Ignore source locations.
    expected = {
        'TypesExternal_Template.lean': 'ecef6cc3764f244591c8d50170c4fb959d760a4590263ec88b6c262979b06a66',
        'FunsExternal_Template.lean': '0eb1d81079ba16db0cf25d45603262d6028549a042922318ecf87608bd2ad6a4',
    }
    assert {p.name for p in raw.glob('*_Template.lean')} == expected.keys()
    for file, digest in expected.items():
        text = re.sub(r'/-.*?-/', '', (raw / file).read_text(), flags=re.S)
        actual = sha256(' '.join(text.split()).encode()).hexdigest()
        assert actual == digest, f'review {file}: {actual}'
    return expected


def extract_and_stage(prof: str, target: str, w: Path, staged_src: Path, c_env: dict):
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--no-dedup-serialized-ast', '--dest-file', str(w / 'charon.llbc'),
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
    info = seek_error.adapt(w / 'charon.llbc', w / 'api.llbc', staged_src, target, prof, CHARON)
    translated = run([
        'aeneas', '-backend', 'lean', '-namespace', NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)
    assert 'partial file' not in translated and '[Error' not in re.sub(r'\033\[[0-9;]*m', '', translated)
    check_seek(w / 'raw')
    prepare_generated(w / 'raw', w / 'gen' / 'Api')
    return info


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    t0 = time.monotonic()
    w = out_dir / prof
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'))
    extraction = extract_and_stage(prof, target, w, staged_src, c_env)
    extraction['external_templates'] = template_digests(w / 'raw')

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

    rec = {'profile': prof, 'target': target, 'claims': len(CLAIMS), 'axioms': axioms,
           'extraction': extraction, 'seconds': round(time.monotonic() - t0, 2)}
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
    inputs = res['dev']['extraction']['inputs']
    assert res['release']['extraction']['inputs'] == inputs
    assert all(sha256((ROOT / path).read_bytes()).hexdigest() == value for path, value in inputs.items())
    delta = check_profile_delta(out_dir / 'dev', out_dir / 'release')
    summary = {'target': target, 'claims': len(CLAIMS), 'definitions': len(DEFINITIONS), 'profile_delta': delta, 'profiles': res}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[stdio-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
