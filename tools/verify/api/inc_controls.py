"""Planted semantic Rust fault controls for the blake3-servil-core public
Hasher / HasherCore lifecycle verification suite (`tools/verify/api/inc/`).

Each control injects a single semantic bug into a disposable staged copy of
`src/incremental.rs`, confirms Charon + Aeneas extract cleanly, and asserts
that Lean 4 rejects the proof in the exact target module.

Run from the repository root:
    python3 tools/verify/api/inc_controls.py [OUTPUT_DIR] [JOBS]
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

API = Path(__file__).resolve().parent
INC_DIR = API / 'inc'
ROOT = API.parents[2]
sys.path.insert(0, str(API))
import inc_check

CASES = (
    (
        'from_core_wrong_state',
        'src/incremental.rs',
        '        Self::from_core_state(core, HasherState::READY_NONE)',
        '        Self::from_core_state(core, HasherState::POISONED)',
        'GroupPush',
        'dev',
    ),
    (
        'fresh_key_drops_guard',
        'src/incremental.rs',
        '        assert_eq!(self.core.count(), 0, "a fresh core\'s chaining value is its key");',
        '        let _ = self.core.count();',
        'GroupPush',
        'dev',
    ),
    (
        'push_group_swapped_halves',
        'src/incremental.rs',
        '            self.push_cv(result[..OUT_LEN].try_into().unwrap(), 0);\n'
        '            self.push_cv(result[OUT_LEN..].try_into().unwrap(), CHUNKS / 2);',
        '            self.push_cv(result[OUT_LEN..].try_into().unwrap(), 0);\n'
        '            self.push_cv(result[..OUT_LEN].try_into().unwrap(), CHUNKS / 2);',
        'GroupPush',
        'dev',
    ),
    (
        'push_group_wrong_second_counter',
        'src/incremental.rs',
        '            self.push_cv(result[OUT_LEN..].try_into().unwrap(), CHUNKS / 2);',
        '            self.push_cv(result[OUT_LEN..].try_into().unwrap(), CHUNKS);',
        'GroupPush',
        'release',
    ),
    (
        'push_group_missing_alignment_assert',
        'src/incremental.rs',
        '        assert!(self.chunk_state.count() == 0 && counter % CHUNKS == 0, "a held group starts at a group boundary, the core\'s chunk empty");',
        '        assert!(self.chunk_state.count() == 0, "a held group starts at a group boundary, the core\'s chunk empty");',
        'GroupPush',
        'release',
    ),
    (
        'take_held_skips_stage_clear',
        'src/incremental.rs',
        '        assert_eq!(self.stage.len(), STAGE_LEN, "a held group fills the stage");\n'
        '        self.stage.clear();\n'
        '        self.core.push_group(result);',
        '        assert_eq!(self.stage.len(), STAGE_LEN, "a held group fills the stage");\n'
        '        self.core.push_group(result);',
        'GroupPush',
        'dev',
    ),
    (
        'reset_forgets_ready_none',
        'src/incremental.rs',
        '        self.core.reset();\n'
        '        self.stage.clear();\n'
        '        self.state = HasherState::READY_NONE;',
        '        self.core.reset();\n'
        '        self.stage.clear();',
        'Lifecycle',
        'dev',
    ),
    (
        'root_output_wrong_tail_counter',
        'src/incremental.rs',
        '        hasher::feed(&kernels, &mut tail_chunk, &mut tail_stack, counter, self.stage.as_bytes());',
        '        hasher::feed(&kernels, &mut tail_chunk, &mut tail_stack, 0, self.stage.as_bytes());',
        'Lifecycle',
        'dev',
    ),
    (
        'root_output_wrong_above_target',
        'src/incremental.rs',
        '        hasher::above(&kernels, &core.cv_stack, hasher::ones(counter), node)',
        '        hasher::above(&kernels, &core.cv_stack, 0, node)',
        'Lifecycle',
        'release',
    ),
    (
        'finalize_drops_poison_guard',
        'src/incremental.rs',
        '    pub fn finalize(&self) -> Hash {\n'
        '        self.assert_not_poisoned();',
        '    pub fn finalize(&self) -> Hash {\n'
        '        let _ = self.state;',
        'Lifecycle',
        'dev',
    ),
    (
        'finalize_wrong_domain_flags',
        'src/incremental.rs',
        '            return crate::hash_serial_from(self.core.chunk_state.platform(), self.stage.as_bytes(), self.fresh_key(), self.core.domain.flags(), false);',
        '            return crate::hash_serial_from(self.core.chunk_state.platform(), self.stage.as_bytes(), self.fresh_key(), 0, false);',
        'Lifecycle',
        'release',
    ),
    (
        'finalize_xof_drops_poison_guard',
        'src/incremental.rs',
        '    pub fn finalize_xof(&self) -> OutputReader {\n'
        '        self.assert_not_poisoned();',
        '    pub fn finalize_xof(&self) -> OutputReader {\n'
        '        let _ = self.state;',
        'Lifecycle',
        'release',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    shutil.rmtree(folder, ignore_errors=True)
    staged = inc_check.stage_workspace(ROOT, folder / 'src')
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
    inc_check.extract_and_stage(prof, target, w, staged, c_env)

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
        (INC_DIR / 'Contract.lean', w / 'obj' / 'Contract.olean', INC_DIR),
    ]
    if expected_mod == 'Lifecycle':
        prereqs.append((INC_DIR / 'GroupPush.lean', w / 'obj' / 'GroupPush.olean', INC_DIR))
    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        assert p.returncode == 0, f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'

    p = try_lean(INC_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', INC_DIR)
    assert p.returncode not in (0, 124), f'{name}: expected Lean rejection in {expected_mod}, got rc={p.returncode}'
    assert 'error:' in p.stdout or 'error(' in p.stdout, f'{name}: missing Lean error in {expected_mod}:\n{p.stdout[-1200:]}'
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[inc-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed}


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix='blake3-inc-controls-'))
    if out_dir.is_relative_to(ROOT):
        raise SystemExit(f'inc_controls: work directory {out_dir} must be outside repository root {ROOT}')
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
    print(f'[inc-controls] PASS {len(results)}/{len(CASES)} planted faults rejected cleanly ({summary["seconds"]}s)')


if __name__ == '__main__':
    main()
