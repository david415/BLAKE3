"""Planted semantic Rust fault controls for tools/verify/api/extra_check.py (Rule #6).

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
EXTRA_DIR = API / 'extra'
sys.path.insert(0, str(API))
import extra_check

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'eq_slice_32_wrong_len_true',
        'src/ct.rs',
        '        return false;',
        '        return true;',
        'CtDesc',
        'dev',
    ),
    (
        'input_new_nonzero_pad',
        'src/output_common.rs',
        '        Self { block, cv, len, flags, _pad: [0; 6] }',
        '        Self { block, cv, len, flags, _pad: [1; 6] }',
        'CtDesc',
        'dev',
    ),
    (
        'context_key_wrong_flag',
        'src/throughput.rs',
        '    ContextKey::from_bytes(crate::hash_serial(context.as_bytes(), IV, DERIVE_KEY_CONTEXT).0)',
        '    ContextKey::from_bytes(crate::hash_serial(context.as_bytes(), IV, DERIVE_KEY_CONTEXT ^ 1).0)',
        'DomainMode',
        'dev',
    ),
    (
        'domain_keyed_wrong_flag',
        'src/lib.rs',
        '                Mode::Keyed(key) => Self { key: platform::words_from_le_bytes_32(key), flags: KEYED_HASH },',
        '                Mode::Keyed(key) => Self { key: platform::words_from_le_bytes_32(key), flags: 0 },',
        'DomainMode',
        'dev',
    ),
    (
        'domain_derive_key_wrong_flag',
        'src/lib.rs',
        '                    Self { key: platform::words_from_le_bytes_32(throughput::context_key(context).as_bytes()), flags: DERIVE_KEY_MATERIAL }',
        '                    Self { key: platform::words_from_le_bytes_32(throughput::context_key(context).as_bytes()), flags: KEYED_HASH }',
        'DomainMode',
        'release',
    ),
    (
        'level_of_skip_power_of_two',
        'src/throughput.rs',
        '    assert!(len >= CHUNK && len % CHUNK == 0 && (len / CHUNK).is_power_of_two(), "a whole subtree holds a power of two of chunks");',
        '    assert!(len >= CHUNK && len % CHUNK == 0, "a whole subtree holds a power of two of chunks");',
        'TreeAlgebra',
        'dev',
    ),
    (
        'place_wrong_max_level',
        'src/throughput.rs',
        'const MAX_LEVEL: u32 = 53;',
        'const MAX_LEVEL: u32 = 52;',
        'TreeAlgebra',
        'dev',
    ),
    (
        'subtree_place_accept_shorter',
        'src/throughput.rs',
        '    assert!(len as u64 == CHUNK << level, "a whole subtree at level {level} holds {} bytes (found {len})", CHUNK << level);',
        '    assert!(len as u64 <= CHUNK << level, "a whole subtree at level {level} holds {} bytes (found {len})", CHUNK << level);',
        'TreeAlgebra',
        'release',
    ),
    (
        'halves_bytes_swap_check',
        'src/throughput.rs',
        '        assert!(left.place == a && right.place == b, "not the halves of level {level} index {index}: {left:?} and {right:?}");',
        '        assert!(left.place == b && right.place == a, "not the halves of level {level} index {index}: {left:?} and {right:?}");',
        'TreeAlgebra',
        'dev',
    ),
    (
        'last_parent_cv_skip_even_check',
        'src/throughput.rs',
        '        assert!(index & 1 == 0 && right.first_chunk == (index + 1) << level, "the children are not siblings: {left:?} and {right:?}");',
        '        assert!(right.first_chunk == (index + 1) << level, "the children are not siblings: {left:?} and {right:?}");',
        'TreeAlgebra',
        'release',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    shutil.rmtree(folder, ignore_errors=True)
    staged = extra_check.stage_workspace(ROOT, folder / 'src')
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
    for s in extra_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in extra_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    extra_check.run(charon_cmd, cwd=staged, env=c_env, out=w / 'charon.log', timeout=180)
    extra_check.run([
        'aeneas', '-backend', 'lean', '-namespace', extra_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged, env=c_env, out=w / 'aeneas.log', timeout=120)

    shutil.copy2(EXTRA_DIR / 'Api' / 'FunsExternal.lean', w / 'gen' / 'Api' / 'FunsExternal.lean')
    shutil.copy2(w / 'raw' / 'Types.lean', w / 'gen' / 'Api' / 'Types.lean')
    funs = (w / 'raw' / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {extra_check.NS}\n'
    funs = funs.replace(marker, marker + 'variable [rt : ExtraRuntime]\n', 1)
    (w / 'gen' / 'Api' / 'Funs.lean').write_text(funs)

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
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
        (EXTRA_DIR / 'Contract.lean', w / 'obj' / 'Contract.olean', EXTRA_DIR),
    ]
    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        assert p.returncode == 0, f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'

    p = try_lean(EXTRA_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', EXTRA_DIR)
    assert p.returncode not in (0, 124), f'{name}: expected Lean rejection in {expected_mod}, got rc={p.returncode}'
    assert 'error:' in p.stdout or 'error(' in p.stdout, f'{name}: missing Lean error in {expected_mod}:\n{p.stdout[-1200:]}'
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[extra-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed}


def main():
    out_dir = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix='blake3-extra-controls-'))
    if out_dir.is_relative_to(ROOT):
        raise SystemExit(f'extra_controls: work directory {out_dir} must be outside repository root {ROOT}')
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
    print(f'[extra-controls] PASS {len(results)}/{len(CASES)} planted faults rejected cleanly ({summary["seconds"]}s)')


if __name__ == '__main__':
    main()
