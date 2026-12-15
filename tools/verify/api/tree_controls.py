"""Planted semantic Rust fault controls for tools/verify/api/tree_check.py (Rule #6).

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
TREE_DIR = API / 'tree'
sys.path.insert(0, str(API))
import tree_check

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'left_len_allow_single_chunk',
        'src/throughput.rs',
        '    assert!(len > CHUNK_LEN as u64, "a chunk or less does not split");',
        '    assert!(len >= CHUNK_LEN as u64, "a chunk or less does not split");',
        'LeftAndLast',
        'dev',
    ),
    (
        'left_len_wrong_bits_minus_two',
        'src/throughput.rs',
        '    (1u64 << (u64::BITS - 1 - chunks.leading_zeros())) * CHUNK_LEN as u64',
        '    (1u64 << (u64::BITS - 2 - chunks.leading_zeros())) * CHUNK_LEN as u64',
        'LeftAndLast',
        'release',
    ),
    (
        'last_max_wrong_zero_return',
        'src/throughput.rs',
        '    if first_chunk == 0 {\n        return room;\n    }',
        '    if first_chunk == 0 {\n        return CHUNK;\n    }',
        'LeftAndLast',
        'dev',
    ),
    (
        'last_max_pick_larger_branch',
        'src/throughput.rs',
        '    if whole < room { whole } else { room }',
        '    if whole > room { whole } else { room }',
        'LeftAndLast',
        'release',
    ),
    (
        'tree_hasher_new_sets_on_this_core',
        'src/throughput.rs',
        '        Self { domain: crate::Domain::from_mode(mode), on_this_core: false }',
        '        Self { domain: crate::Domain::from_mode(mode), on_this_core: true }',
        'RootAndApi',
        'dev',
    ),
    (
        'tree_hasher_platform_inverted',
        'src/throughput.rs',
        '        if self.on_this_core { crate::platform::Platform::own_core() } else { crate::platform::Platform::detect() }',
        '        if self.on_this_core { crate::platform::Platform::detect() } else { crate::platform::Platform::own_core() }',
        'RootAndApi',
        'dev',
    ),
    (
        'tree_hasher_turn_wrong_threshold',
        'src/throughput.rs',
        '        self.turn_if(len >= crate::SME2_SIZED_LEN)',
        '        self.turn_if(len > crate::SME2_SIZED_LEN)',
        'RootAndApi',
        'release',
    ),
    (
        'tree_hasher_hash_long_drop_root_flag',
        'src/throughput.rs',
        '            crate::neon_hybrid::hash_chunk_slice_unrolled(input, self.domain.key(), 0, self.domain.flags(), crate::CHUNK_END | crate::ROOT, &mut out);',
        '            crate::neon_hybrid::hash_chunk_slice_unrolled(input, self.domain.key(), 0, self.domain.flags(), crate::CHUNK_END, &mut out);',
        'RootAndApi',
        'dev',
    ),
    (
        'tree_hasher_bare_root_hash_drop_parent',
        'src/throughput.rs',
        '            return Hash(aarch64_parent_compress(self.domain.key(), self.domain.flags() | crate::PARENT | crate::ROOT, left, right));',
        '            return Hash(aarch64_parent_compress(self.domain.key(), self.domain.flags() | crate::ROOT, left, right));',
        'RootAndApi',
        'release',
    ),
    (
        'subtree_cv_under_ignore_on_this_core',
        'src/throughput.rs',
        '        let platform = if self.on_this_core { crate::platform::Platform::own_core() } else { turn.platform() };',
        '        let platform = turn.platform();',
        'RootAndApi',
        'release',
    ),
    (
        'subtree_halves_allow_level_zero',
        'src/throughput.rs',
        '        assert!(level > 0, "a subtree of one chunk has no halves");',
        '        assert!(level <= MAX_LEVEL, "a subtree of one chunk has no halves");',
        'RootAndApi',
        'dev',
    ),
    (
        'last_cv_allow_empty',
        'src/throughput.rs',
        '        assert!(len >= 1 && len <= max, "the last subtree at chunk {first_chunk} holds 1 to {max} bytes (found {len})");',
        '        assert!(len <= max, "the last subtree at chunk {first_chunk} holds 1 to {max} bytes (found {len})");',
        'RootAndApi',
        'dev',
    ),
    (
        'root_children_skip_len_check',
        'src/throughput.rs',
        '        assert!(held == len, "the root\'s children hold {held} bytes, and the message {len}");',
        '        assert!(held <= len, "the root\'s children hold {held} bytes, and the message {len}");',
        'RootAndApi',
        'release',
    ),
    (
        'hash_xof_drop_update',
        'src/convenience.rs',
        '    let mut hasher = crate::Hasher::new(mode, None);\n    hasher.update(input);\n    hasher.finalize_xof()',
        '    let _ = input;\n    let hasher = crate::Hasher::new(mode, None);\n    hasher.finalize_xof()',
        'RootAndApi',
        'dev',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    shutil.rmtree(folder, ignore_errors=True)
    staged = tree_check.stage_workspace(ROOT, folder / 'src')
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
    for s in tree_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in tree_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    tree_check.run(charon_cmd, cwd=staged, env=c_env, out=w / 'charon.log', timeout=180)
    tree_check.run([
        'aeneas', '-backend', 'lean', '-namespace', tree_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged, env=c_env, out=w / 'aeneas.log', timeout=120)

    tree_check.prepare_generated(w / 'raw', w / 'gen' / 'Api')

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
        (TREE_DIR / 'Contract.lean', w / 'obj' / 'Contract.olean', TREE_DIR),
    ]
    if expected_mod == 'RootAndApi':
        prereqs.append((TREE_DIR / 'LeftAndLast.lean', w / 'obj' / 'LeftAndLast.olean', TREE_DIR))

    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        assert p.returncode == 0, f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'

    p = try_lean(TREE_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', TREE_DIR)
    assert p.returncode not in (0, 124), f'{name}: expected Lean rejection in {expected_mod}, got rc={p.returncode}'
    assert 'error:' in p.stdout or 'error(' in p.stdout, f'{name}: missing Lean error in {expected_mod}:\n{p.stdout[-1200:]}'
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[tree-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed}


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix='blake3-tree-controls-'))
    if out_dir.is_relative_to(ROOT):
        raise SystemExit(f'tree_controls: work directory {out_dir} must be outside repository root {ROOT}')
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
    print(f'[tree-controls] PASS {len(results)}/{len(CASES)} controls in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
