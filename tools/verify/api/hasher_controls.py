"""Planted semantic Rust fault controls for tools/verify/api/hasher_check.py (Rule #6).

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
HASHER_DIR = API / 'hasher'
sys.path.insert(0, str(API))
import hasher_check
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'convenience_hash_wrong_flags',
        'src/convenience.rs',
        '    crate::hash_serial_cold(input, IV, 0)',
        '    crate::hash_serial_cold(input, IV, 1)',
        'HashApi',
        'dev',
    ),
    (
        'hint_code_wrong_threshold',
        'src/incremental.rs',
        '            Some(n) if n < 8 * 1024 => Self::NONE,',
        '            Some(n) if n < 4 * 1024 => Self::NONE,',
        'State',
        'dev',
    ),
    (
        'hint_code_wrong_saturation',
        'src/incremental.rs',
        '    const SATURATED_1MIB: Self = Self(253);',
        '    const SATURATED_1MIB: Self = Self(252);',
        'State',
        'release',
    ),
    (
        'hasher_state_finishing_collision',
        'src/incremental.rs',
        '            PackedState::Finishing(code) => Self(Self::FINISHING_BIT | (code.0 as u16)),',
        '            PackedState::Finishing(code) => Self(code.0 as u16),',
        'State',
        'dev',
    ),
    (
        'check_input_room_off_by_one',
        'src/incremental.rs',
        '    assert!(incoming as u64 <= u64::MAX - count, "BLAKE3 messages contain at most 2^64 - 1 bytes (have {count}, adding {incoming})");',
        '    assert!((incoming as u64) < u64::MAX - count, "BLAKE3 messages contain at most 2^64 - 1 bytes (have {count}, adding {incoming})");',
        'State',
        'release',
    ),
    (
        'mark_finishing_invert_return',
        'src/incremental.rs',
        '        let was_finishing = (self.state.0 & HasherState::FINISHING_BIT) != 0;',
        '        let was_finishing = (self.state.0 & HasherState::FINISHING_BIT) == 0;',
        'State',
        'dev',
    ),
    (
        'clear_finishing_drops_hint',
        'src/incremental.rs',
        '        self.state.0 &= !HasherState::FINISHING_BIT;',
        '        self.state = HasherState::READY_NONE;',
        'State',
        'dev',
    ),
    (
        'domain_is_plain_invert',
        'src/lib.rs',
        '            self.flags == 0',
        '            self.flags != 0',
        'State',
        'dev',
    ),
    (
        'staged_single_chunk_wrong_bound',
        'src/incremental.rs',
        '        self.stage.len() <= CHUNK_LEN && self.core.count() == 0 && self.core.domain.is_plain()',
        '        self.stage.len() < CHUNK_LEN && self.core.count() == 0 && self.core.domain.is_plain()',
        'State',
        'release',
    ),
    (
        'hasher_push_wrong_target',
        'src/hasher.rs',
        'pub fn push<H: Hooks>(k: &Kernels<\'_, H>, stack: &mut CvStack, initial: u64, cv: Cv, counter: u64) {\n    stack.merge(k, ones(counter - initial));',
        'pub fn push<H: Hooks>(k: &Kernels<\'_, H>, stack: &mut CvStack, initial: u64, cv: Cv, counter: u64) {\n    stack.merge(k, ones(counter));',
        'StackFill',
        'dev',
    ),
    (
        'hasher_fill_bad_next_counter',
        'src/hasher.rs',
        '    *chunk = k.new_chunk(counter + 1);',
        '    *chunk = k.new_chunk(counter + 2);',
        'StackFill',
        'release',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    shutil.rmtree(folder, ignore_errors=True)
    staged = hasher_check.stage_workspace(ROOT, folder / 'src')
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

    def step(cmd, *, cwd, env_map, log, timeout=180):
        p = subprocess.run(
            ['timeout', '-k', '2s', f'{timeout}s', *cmd],
            cwd=cwd, env=env_map, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        log.write_text(p.stdout)
        return p.returncode, p.stdout

    charon_cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', str(w / 'api.llbc')]
    for s in hasher_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in hasher_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    rc, out = step(charon_cmd, cwd=staged, env_map=c_env, log=w / 'charon.log')
    assert rc == 0, f'{name}: charon failed (rc={rc}):\n{out[-1000:]}'

    rc, out = step([
        'aeneas', '-backend', 'lean', '-namespace', hasher_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged, env_map=c_env, log=w / 'aeneas.log', timeout=120)
    assert rc == 0, f'{name}: aeneas failed (rc={rc}):\n{out[-1000:]}'

    shutil.copy2(HASHER_DIR / 'Api' / 'TypesExternal.lean', w / 'gen' / 'Api' / 'TypesExternal.lean')
    shutil.copy2(HASHER_DIR / 'Api' / 'FunsExternal.lean', w / 'gen' / 'Api' / 'FunsExternal.lean')
    (w / 'gen' / 'Api' / 'Types.lean').write_text(
        (w / 'raw' / 'Types.lean').read_text().replace('public import TypesExternal', 'public import Api.TypesExternal')
    )
    funs = (w / 'raw' / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {hasher_check.NS}\n'
    funs = funs.replace(marker, marker + 'variable [rt : HasherRuntime]\n', 1)
    (w / 'gen' / 'Api' / 'Funs.lean').write_text(funs)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        if (pkg / '.lake/build/lib/lean').is_dir():
            libs.append(str(pkg / '.lake/build/lib/lean'))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def lean_mod(src: Path, obj: Path, log: Path, root: Path):
        return step([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], cwd=ROOT, env_map=l_env, log=log, timeout=90)

    for src, obj, log, root in [
        (ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', w / 'Blake3.log', ROOT / 'c2sp' / 'BLAKE3'),
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', API),
        *((w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', w / 'gen')
          for m in ('TypesExternal', 'Types', 'FunsExternal', 'Funs')),
    ]:
        rc, out = lean_mod(src, obj, log, root)
        assert rc == 0, f'{name}: prereq {src.name} failed (rc={rc}):\n{out[-1000:]}'

    idx = hasher_check.MODULES.index(expected_mod)
    for m in hasher_check.MODULES[: idx + 1]:
        rc, out = lean_mod(HASHER_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', HASHER_DIR)
        if m != expected_mod:
            assert rc == 0, f'{name}: earlier module {m} failed (rc={rc}):\n{out[-1000:]}'
        else:
            require_rejection(name, m, rc, out)
            elapsed = round(time.monotonic() - t0, 2)
            print(f'[hasher-control] PASS {name} ({prof}) -> rejected in {m} ({elapsed}s)', flush=True)
            return {'name': name, 'profile': prof, 'rejected_in': m, 'seconds': elapsed}

    raise AssertionError(f'{name}: unreachable')


def main():
    work = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix='hasher-controls-'))
    if work.is_relative_to(ROOT):
        raise SystemExit(f'hasher_controls: work directory {work} must be outside repository root {ROOT}')
    work.mkdir(parents=True, exist_ok=True)
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    hasher_check.pinned(dict(os.environ), aeb, leanbin)
    t0 = time.monotonic()
    workers = min(4, max(1, (os.cpu_count() or 2) // 2))
    results = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = {pool.submit(reject, work / c[0], *c): c[0] for c in CASES}
        for fut in as_completed(futs):
            results.append(fut.result())
    results.sort(key=lambda r: [c[0] for c in CASES].index(r['name']))
    (work / 'controls_summary.json').write_text(json.dumps({'total': len(results), 'controls': results}, indent=2) + '\n')
    print(f'[hasher-controls] PASS: {len(results)}/{len(CASES)} planted faults rejected cleanly in {round(time.monotonic() - t0, 2)}s')


if __name__ == '__main__':
    main()
