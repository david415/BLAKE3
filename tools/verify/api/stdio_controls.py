"""Planted semantic Rust fault controls for tools/verify/api/stdio_check.py (Rule #6).

Each control mutates one line of blake3-servil (`threads/src/{block,io,wrappers}.rs`)
in a temporary copy and verifies Lean rejects the proof cleanly at the exact
intended module.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
STDIO_DIR = API / 'stdio'
sys.path.insert(0, str(API))
import stdio_check
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'owned_batch_new_drops_slot_overflow',
        'threads/src/block.rs',
        '        let slot = message_len.checked_next_multiple_of(BLOCK_LEN);',
        '        let slot = Some(message_len);',
        'OwnedAndPacked',
        'dev',
    ),
    (
        'owned_batch_is_empty_inverted',
        'threads/src/block.rs',
        '    pub fn is_empty(&self) -> bool {\n        self.blocks.is_empty()\n    }',
        '    pub fn is_empty(&self) -> bool {\n        !self.blocks.is_empty()\n    }',
        'OwnedAndPacked',
        'dev',
    ),
    (
        'owned_batch_blocks_mut_allows_zero',
        'threads/src/block.rs',
        '        assert!(self.message_len % BLOCK_LEN == 0 && self.message_len > 0, "a batch whose messages leave no bytes past their ends ({} B)", self.message_len);',
        '        assert!(self.message_len % BLOCK_LEN == 0, "a batch whose messages leave no bytes past their ends ({} B)", self.message_len);',
        'OwnedAndPacked',
        'release',
    ),
    (
        'packed_fits_allows_retired_48',
        'threads/src/block.rs',
        '    const FITS: () = assert!(N == 16 || N == 32 || N == 64, "Packed holds messages of 16, 32, or 64 bytes");',
        '    const FITS: () = assert!(N == 16 || N == 32 || N == 48 || N == 64, "Packed holds messages of 16, 32, or 64 bytes");',
        'OwnedAndPacked',
        'dev',
    ),
    (
        'packed_new_truncating_div',
        'threads/src/block.rs',
        '        let lines = bytes.div_ceil(128);',
        '        let lines = bytes / 128;',
        'OwnedAndPacked',
        'release',
    ),
    (
        'output_reader_read_ignores_remaining',
        'threads/src/wrappers.rs',
        '        let len = usize::try_from(cmp::min(buf.len() as u64, self.remaining())).expect("bounded by buf.len()");',
        '        let len = usize::try_from(buf.len() as u64).expect("bounded by buf.len()");',
        'WrappersAndIo',
        'dev',
    ),
    (
        'hasher_write_returns_zero',
        'threads/src/wrappers.rs',
        '        self.update(input);\n        Ok(input.len())',
        '        self.update(input);\n        Ok(0)',
        'WrappersAndIo',
        'release',
    ),
    (
        'hasher_write_drops_update',
        'threads/src/wrappers.rs',
        '        self.update(input);\n        Ok(input.len())',
        '        Ok(input.len())',
        'WrappersAndIo',
        'dev',
    ),
    (
        'update_reader_skips_precheck',
        'threads/src/wrappers.rs',
        '        self.0.update(&[]);',
        '        #[cfg(debug_assertions)]\n        self.0.update(&[]);',
        'WrappersAndIo',
        'release',
    ),
    (
        'update_reader_swallows_error',
        'threads/src/wrappers.rs',
        '        crate::io::copy_wide(reader, self)?;',
        '        let read = crate::io::copy_wide(reader, self);\n'
        '        if read.is_err() { return Ok(self); }\n        read?;',
        'WrappersAndIo',
        'dev',
    ),
    (
        'update_reader_rolls_back_on_error',
        'threads/src/wrappers.rs',
        '        crate::io::copy_wide(reader, self)?;',
        '        let mut staged = self.clone();\n'
        '        crate::io::copy_wide(reader, &mut staged)?;\n        *self = staged;',
        'WrappersAndIo',
        'dev',
    ),
    (
        'io_fill_stops_on_interrupted',
        'threads/src/io.rs',
        '            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,',
        '            Err(e) if e.kind() == io::ErrorKind::Interrupted => return (filled, Err(e)),',
        'WrappersAndIo',
        'release',
    ),
    (
        'io_fill_skips_lying_reader_check',
        'threads/src/io.rs',
        '                assert!(n <= buffer.len() - filled, "Read returned {n} bytes for a {}-byte slice", buffer.len() - filled);',
        '                let _ = buffer.len() - filled;',
        'WrappersAndIo',
        'dev',
    ),
    (
        'io_stream_heap_skips_update_before_err',
        'threads/src/io.rs',
        '        hasher.update(&buffer[..n]);\n        read?;',
        '        read?;\n        hasher.update(&buffer[..n]);',
        'WrappersAndIo',
        'release',
    ),
    (
        'io_copy_wide_skips_small_update',
        'threads/src/io.rs',
        '        hasher.update(&small[..n]);\n        return read;',
        '        return read;',
        'WrappersAndIo',
        'dev',
    ),
)


SEEK_CASES = (
    ('seek_signed_start', 'threads/src/wrappers.rs',
     'SeekFrom::Start(x) => x as i128,', 'SeekFrom::Start(x) => x as i64 as i128,', 'Seek', 'dev'),
    ('seek_unsigned_offset', 'threads/src/wrappers.rs',
     'self.position() as i128 + x as i128,', 'self.position() as i128 + x as u64 as i128,', 'Seek', 'dev'),
    ('seek_wrong_delta', 'threads/src/wrappers.rs',
     'self.position() as i128 + x as i128,', 'self.position() as i128 - x as i128,', 'Seek', 'release'),
    ('seek_end_kind', 'threads/src/wrappers.rs',
     'ErrorKind::InvalidInput, "seek from end not supported"',
     'ErrorKind::Other, "seek from end not supported"', 'Seek', 'dev'),
    ('seek_before_mutates', 'threads/src/wrappers.rs',
     'if target_position < 0 {', 'if target_position < 0 { self.set_position(0);', 'Seek', 'release'),
    ('seek_wrong_clamp', 'threads/src/wrappers.rs',
     'cmp::min(target_position, max_position)', 'cmp::max(target_position, max_position)', 'Seek', 'release'),
    ('seek_zero_refused', 'threads/src/wrappers.rs',
     'if target_position < 0 {', 'if target_position <= 0 {', 'Seek', 'dev'),
    ('seek_wrong_reply', 'threads/src/wrappers.rs',
     'Ok(self.position())', 'Ok(0)', 'Seek', 'release'),
)
CASES += SEEK_CASES


# One pair per primary proof error: an offending value and the
# corresponding outcome in that same failed goal. Absolute followed by
# negative/nonnegative relative cases, when those branches are affected.
_SET_START = 'let t ← StdioRuntime.xof_set_position r x'
_SET_RELATIVE = 'let t ← StdioRuntime.xof_set_position r (clip (↑↑now + ↑d).toNat)'
_REFUSAL = '"seek before start")), r)'
SEEK_GOALS = {
    'seek_signed_start': [('UScalar.hcast IScalarTy.I64 x', _SET_START)],
    'seek_unsigned_offset': [('IScalar.hcast UScalarTy.U64 d', outcome) for outcome in (_REFUSAL, _SET_RELATIVE)],
    'seek_wrong_delta': [('I128.wrapping_sub', outcome) for outcome in (_REFUSAL, _SET_RELATIVE)],
    'seek_end_kind': [('io_error core.io.error.ErrorKind.Other', 'io_error core.io.error.ErrorKind.InvalidInput')],
    'seek_before_mutates': [('wrappers.OutputReader.set_position r 0#u64', _REFUSAL)],
    'seek_wrong_clamp': [('core.cmp.max core.cmp.OrdI128', outcome) for outcome in (_SET_START, _SET_RELATIVE)],
    'seek_zero_refused': [('≤ 0#i128', outcome) for outcome in (_SET_START, _REFUSAL, _SET_RELATIVE)],
    'seek_wrong_reply': [('core.result.Result.Ok 0#u64', 'let j ← StdioRuntime.xof_position t')] * 2,
}


def seek_evidence(name: str, errors: str) -> None:
    # `require_rejection` first checks the module, exit status and mixed
    # diagnostics. Additionally refuse a missing goal, an extra proof
    # error or an operand printed only in an earlier hypothesis.
    entries = re.split(r'(?m)^.+\.lean:\d+:\d+: error(?:\([^)]*\))?: ', errors)[1:]
    goals = []
    for detail in entries:
        if detail.startswith('This simp argument is unused:'):
            continue
        assert detail.startswith('unsolved goals\n'), name
        _, sep, goal = detail.partition('⊢')
        assert sep and '⊢' not in goal, name
        goals.append(' '.join(goal.split()))
    expected = SEEK_GOALS[name]
    assert len(goals) == len(expected), name
    for goal, (operand, result) in zip(goals, expected):
        left, eq, right = goal.rpartition(' = ')
        assert eq and operand in left and result in right, (name, goal[:950])


def reader_evidence(name: str, errors: str) -> None:
    # Require the affected branch, not just an earlier simplification failure.
    if name == 'update_reader_skips_precheck':
        goal = ' '.join(errors.partition('⊢ ')[2].split())
        assert 'io.copy_wide inst r h' in goal and '= fail e' in goal, name
    else:
        expected = 'ok (core.result.Result.Err e, fun x => saved)'
        operand = {
            'update_reader_swallows_error': 'core.result.Result.is_err (core.result.Result.Err e)',
            'update_reader_rolls_back_on_error': 'ok (r1, fun r2 => h)',
        }[name]
        assert expected in errors and operand in errors, name


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str) -> dict:
    t0 = time.monotonic()
    staged = stdio_check.stage_workspace(ROOT, folder / 'src')
    fpath = staged / rel
    text = fpath.read_text()
    assert text.count(old) == 1, f'{name}: expected 1 match in {rel}, got {text.count(old)}'
    fpath.write_text(text.replace(old, new, 1))

    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    w = folder / prof
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(folder / 'cargo-target'))
    receipt = stdio_check.extract_and_stage(prof, stdio_check.TARGET, w, staged, c_env)
    if name.startswith('seek_'):
        assert receipt['inputs'][rel] != sha256((ROOT / rel).read_bytes()).hexdigest()
        stdio_check.template_digests(w / 'raw')

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def try_lean(src: Path, obj: Path, root: Path):
        return subprocess.run(
            ['timeout', '-k', '2s', '120s', str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
             '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
             '-DwarningAsError=true', '-o', str(obj), str(src)],
            env=l_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )

    prereqs = [
        (ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', ROOT / 'c2sp' / 'BLAKE3'),
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', API),
        (w / 'gen' / 'Api' / 'TypesExternal.lean', w / 'obj' / 'Api' / 'TypesExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
        (STDIO_DIR / 'Contract.lean', w / 'obj' / 'Contract.olean', STDIO_DIR),
    ]
    if expected_mod == 'WrappersAndIo':
        prereqs.append((STDIO_DIR / 'OwnedAndPacked.lean', w / 'obj' / 'OwnedAndPacked.olean', STDIO_DIR))

    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        assert p.returncode == 0, f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'

    p = try_lean(STDIO_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', STDIO_DIR)
    (folder / 'rejection.log').write_text(p.stdout)
    diagnostic = require_rejection(name, expected_mod, p.returncode, p.stdout)
    if name.startswith('update_reader_'):
        reader_evidence(name, p.stdout)
    if name.startswith('seek_'):
        seek_evidence(name, p.stdout)
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[stdio-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed,
            'diagnostic': diagnostic, 'rc': p.returncode}


def main():
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit('Usage: python3 -I -B stdio_controls.py NEW_DIRECTORY [JOBS]')
    out_dir = Path(sys.argv[1]).resolve()
    if out_dir.is_relative_to(ROOT):
        raise SystemExit(f'stdio_controls: work directory {out_dir} must be outside repository root {ROOT}')
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else min(4, os.cpu_count() or 2)
    out_dir.mkdir(parents=True)
    results = []
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futs = {pool.submit(reject, out_dir / c[0], *c): c[0] for c in CASES}
        for fut in as_completed(futs):
            results.append(fut.result())
    results.sort(key=lambda r: r['name'])
    summary = {'passed': len(results), 'total': len(CASES), 'seconds': round(time.monotonic() - t0, 2), 'controls': results}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[stdio-controls] PASS {len(results)}/{len(CASES)} planted faults rejected cleanly ({summary["seconds"]}s)')


if __name__ == '__main__':
    main()
