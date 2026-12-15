"""Planted semantic Rust fault controls for tools/verify/api/threads_check.py (Rule #6).

Each control mutates one line of blake3-servil (`threads/src/`) in a temporary
copy and verifies Lean rejects the proof cleanly at the exact intended module.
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
THREADS_DIR = API / 'threads'
sys.path.insert(0, str(API))
import threads_check
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'lanes_parts_keyed_drops_key',
        'threads/src/lanes.rs',
        '        crate::Mode::Keyed(key) => (Kind::Keyed, Some(key), None, ""),',
        '        crate::Mode::Keyed(_key) => (Kind::Keyed, None, None, ""),',
        'Lanes',
        'dev',
    ),
    (
        'lanes_next_piece_len_wrong_shift',
        'threads/src/lanes.rs',
        '    1 << (usize::BITS - 1 - want.leading_zeros())',
        '    1 << (usize::BITS - 2 - want.leading_zeros())',
        'Lanes',
        'release',
    ),
    (
        'index_ring_is_empty_inverted',
        'threads/src/pipeline_wire.rs',
        '    pub(crate) fn is_empty(&self) -> bool {\n        self.len == 0\n    }',
        '    pub(crate) fn is_empty(&self) -> bool {\n        self.len != 0\n    }',
        'Wire',
        'dev',
    ),
    (
        'index_ring_push_back_off_by_one_wrap',
        'threads/src/pipeline_wire.rs',
        '        if idx >= cap {\n            idx -= cap;\n        }',
        '        if idx > cap {\n            idx -= cap;\n        }',
        'Wire',
        'release',
    ),
    (
        'index_ring_pop_front_skip_wrap',
        'threads/src/pipeline_wire.rs',
        '        self.head = if next as usize == self.buf.len() { 0 } else { next };',
        '        self.head = next;',
        'Wire',
        'dev',
    ),
    (
        'room_refword_credits_keeps_closing_bit',
        'threads/src/pipeline_wire.rs',
        '    pub(crate) const fn credits(self) -> usize {\n        self.0 & !ROOM_CLOSING_BIT\n    }',
        '    pub(crate) const fn credits(self) -> usize {\n        self.0\n    }',
        'Wire',
        'dev',
    ),
    (
        'action_exec_is_custom_misses_sme2',
        'threads/src/pipeline_wire.rs',
        '        matches!(self, Self::Custom | Self::Sme2Custom)',
        '        matches!(self, Self::Custom)',
        'Wire',
        'release',
    ),
    (
        'park_split_double_wakes',
        'threads/src/park.rs',
        '    (now, need - now)',
        '    (now, need)',
        'Wire',
        'dev',
    ),
    (
        'merge_pieces_swapped_children',
        'threads/src/pipeline.rs',
        '        stack[used - 2] = tree.parent_cv(&stack[used - 2], &stack[used - 1]);',
        '        stack[used - 2] = tree.parent_cv(&stack[used - 1], &stack[used - 2]);',
        'Fold',
        'dev',
    ),
    (
        'finish_pieces_wrong_fold_order',
        'threads/src/pipeline.rs',
        '    for left in rest.iter().rev() {',
        '    for left in rest.iter() {',
        'Fold',
        'release',
    ),
    (
        'fold_multi_cvs_wrong_preceding',
        'threads/src/pipeline.rs',
        '        push_piece(tree, &mut stack, &mut used, i as u64, value);',
        '        push_piece(tree, &mut stack, &mut used, (i + 1) as u64, value);',
        'Fold',
        'dev',
    ),
    (
        'output_reader_remaining_wrong',
        'threads/src/wrappers.rs',
        '        u64::MAX - self.position()',
        '        self.position()',
        'Wire',
        'release',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    shutil.rmtree(folder, ignore_errors=True)
    staged = threads_check.stage_workspace(ROOT, folder / 'src')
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
    threads_check.extract_and_stage(prof, target, w, staged, c_env)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def try_lean(src: Path, obj: Path, root: Path):
        return subprocess.run(
            ['timeout', '-k', '2s', '120s', str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
             '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true', '-o', str(obj), str(src)],
            env=l_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )

    prereqs = [
        (ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', ROOT / 'c2sp' / 'BLAKE3'),
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', API),
        (w / 'gen' / 'Api' / 'TypesExternal.lean', w / 'obj' / 'Api' / 'TypesExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
        (THREADS_DIR / 'Contract.lean', w / 'obj' / 'Contract.olean', THREADS_DIR),
    ]
    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        assert p.returncode == 0, f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'

    p = try_lean(THREADS_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', THREADS_DIR)
    require_rejection(name, expected_mod, p.returncode, p.stdout)
    if name == 'finish_pieces_wrong_fold_order':
        # An iterator type mismatch alone is not the goal: the caller must
        # still be trying to fold the remaining stack in the wrong direction.
        assert 'pipeline.finish_pieces_loop { slice := rest, i := 0 } th last' in p.stdout, name
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[threads-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed}


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix='blake3-threads-controls-'))
    if out_dir.is_relative_to(ROOT):
        raise SystemExit(f'threads_controls: work directory {out_dir} must be outside repository root {ROOT}')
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
    print(f'[threads-controls] PASS {len(results)}/{len(CASES)} planted faults rejected cleanly ({summary["seconds"]}s)')


if __name__ == '__main__':
    main()
