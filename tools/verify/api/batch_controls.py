"""Planted semantic Rust fault controls for tools/verify/api/batch_check.py (Rule #6).

Each control mutates one line of blake3-servil-core in a temporary copy and
verifies Lean rejects the proof cleanly at the exact intended module.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
BATCH_DIR = API / 'batch'
sys.path.insert(0, str(API))
import batch_check
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'blocks_per_drop_max_one',
        'src/block.rs',
        '    message_len.div_ceil(BLOCK_LEN).max(1)',
        '    message_len.div_ceil(BLOCK_LEN)',
        'BlockSlots',
        'dev',
    ),
    (
        'batch_slot_bytes_drop_mod_check',
        'src/block.rs',
        '    assert!(blocks_len % per == 0, "{blocks_len} blocks hold no whole number of {message_len}-byte messages");',
        '    assert!(blocks_len % per <= per, "{blocks_len} blocks hold no whole number of {message_len}-byte messages");',
        'BlockSlots',
        'release',
    ),
    (
        'batch_from_blocks_allow_unaligned',
        'src/block.rs',
        '            message_len % BLOCK_LEN == 0,',
        '            message_len % 32 == 0,',
        'BlockSlots',
        'dev',
    ),
    (
        'part_from_checked_slots_allow_48',
        'src/block.rs',
        '        let valid_layout = (blocks_per(message_len).checked_mul(BLOCK_LEN) == Some(slot)) || (slot == message_len && matches!(message_len, 16 | 32));',
        '        let valid_layout = (blocks_per(message_len).checked_mul(BLOCK_LEN) == Some(slot)) || (slot == message_len && matches!(message_len, 16 | 32 | 48));',
        'BlockSlots',
        'dev',
    ),
    (
        'part_from_checked_slots_unchecked_mul',
        'src/block.rs',
        '        let valid_layout = (blocks_per(message_len).checked_mul(BLOCK_LEN) == Some(slot)) || (slot == message_len && matches!(message_len, 16 | 32));',
        '        let valid_layout = (slot == blocks_per(message_len) * BLOCK_LEN) || (slot == message_len && matches!(message_len, 16 | 32));',
        'BlockSlots',
        'dev',
    ),
    (
        'part_from_checked_slots_drop_mod',
        'src/block.rs',
        '        assert!(slot > 0 && valid_layout && bytes.len() % slot == 0, "checked part must hold whole valid slots");',
        '        assert!(slot > 0 && valid_layout, "checked part must hold whole valid slots");',
        'BlockSlots',
        'release',
    ),
    (
        'prepared_part_allow_oob',
        'src/block.rs',
        '        assert!(messages.start <= messages.end && messages.end <= self.bytes().len() / slot, "the part {messages:?} lies within the batch");',
        '        assert!(messages.start <= messages.end, "the part {messages:?} lies within the batch");',
        'BlockSlots',
        'dev',
    ),
    (
        'slot_len_drop_max_block',
        'src/many.rs',
        '    len.checked_next_multiple_of(BLOCK_LEN).expect("batch slot length overflow").max(BLOCK_LEN)',
        '    len.checked_next_multiple_of(BLOCK_LEN).expect("batch slot length overflow")',
        'ManySlots',
        'dev',
    ),
    (
        'packed_allow_64',
        'src/many.rs',
        '    matches!(len, 16 | 32) && slot == len',
        '    matches!(len, 16 | 32 | 64) && slot == len',
        'ManySlots',
        'release',
    ),
    (
        'assert_slots_skip_len_eq',
        'src/many.rs',
        '    assert_eq!(Some(input.len()), slot.checked_mul(count), "input holds one slot per output");',
        '    assert!(slot.checked_mul(count).is_some(), "input holds one slot per output");',
        'ManySlots',
        'release',
    ),
    (
        'chunked_include_single_chunk',
        'src/many.rs',
        '    cfg!(target_arch = "aarch64") && (CHUNK_LEN + 1..=15 * CHUNK_LEN).contains(&len)',
        '    cfg!(target_arch = "aarch64") && (CHUNK_LEN..=15 * CHUNK_LEN).contains(&len)',
        'ManySlots',
        'dev',
    ),
    (
        'sme2_chunked_min_wrong_entry',
        'src/many.rs',
        'const SME2_CHUNKED_MIN: [usize; 16] = [0, 0, 7, 9, 9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12];',
        'const SME2_CHUNKED_MIN: [usize; 16] = [0, 0, 8, 9, 9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12];',
        'ManySlots',
        'release',
    ),
    (
        'sme2_sized_wrong_packed_gate',
        'src/many.rs',
        '    if packed(len, slot) {\n        return count >= crate::SME2_SIZED_BATCH;\n    }',
        '    if packed(len, slot) {\n        return count >= ONE_BLOCK_PAD_MIN;\n    }',
        'ManySlots',
        'dev',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    shutil.rmtree(folder, ignore_errors=True)
    staged = batch_check.stage_workspace(ROOT, folder / 'src')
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

    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in batch_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in batch_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    batch_check.run(charon_cmd, cwd=staged, env=c_env, out=w / 'charon.log', timeout=180)
    batch_check.run([
        'aeneas', '-backend', 'lean', '-namespace', batch_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged, env=c_env, out=w / 'aeneas.log', timeout=120)

    batch_check.prepare_generated(w / 'raw', w / 'gen' / 'Api')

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
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', API),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
    ]
    if expected_mod == 'ManySlots':
        prereqs.append((BATCH_DIR / 'BlockSlots.lean', w / 'obj' / 'BlockSlots.olean', BATCH_DIR))

    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        assert p.returncode == 0, f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'

    p = try_lean(BATCH_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', BATCH_DIR)
    require_rejection(name, expected_mod, p.returncode, p.stdout)
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[batch-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed}


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix='blake3-batch-controls-'))
    if out_dir.is_relative_to(ROOT):
        raise SystemExit(f'batch_controls: work directory {out_dir} must be outside repository root {ROOT}')
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else min(4, os.cpu_count() or 2)
    shutil.rmtree(out_dir, ignore_errors=True)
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
    print(f'[batch-controls] PASS {len(results)}/{len(CASES)} controls in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
