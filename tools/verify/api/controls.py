"""Separate, disposable source mutations. Run after the positive check."""
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
API = Path('tools/verify/api')
SPLIT = '    assert!(len > CHUNK_LEN as u64, "a chunk or less does not split");'
CASES = [
    ('split', 'throughput.rs', 'let chunks = (len - 1) / CHUNK_LEN as u64;',
     'let chunks = (len - 2) / CHUNK_LEN as u64;', 'dev', 'Split'),
    ('release', 'throughput.rs', SPLIT, '    #[cfg(debug_assertions)]\n'+SPLIT, 'release', 'Split'),
    ('advance', 'tree.rs', 'counter + (l / CHUNK_LEN) as u64, hi', 'counter + l as u64, hi', 'dev', 'Walk-Wide'),
    ('early', 'tree.rs', 'while n > 2 {', 'while n > 3 {', 'dev', 'Walk-Children'),
    ('swap', 'tree.rs', '    [cvs[0], cvs[1]]\n}', '    [cvs[1], cvs[0]]\n}', 'dev', 'Walk-Children'),
    ('shortcut', 'tree.rs', '        if input.len().is_power_of_two() {\n'
     '            assert_eq!(n, degree, "a whole subtree cut fills degree values");\n        }\n',
     '', 'dev', 'Walk-Steps'),
    ('distance', 'tree.rs', 'wide(k, a, b.len() + ahead, counter, lo)',
     'wide(k, a, ahead, counter, lo)', 'dev', 'Walk-Wide'),
    ('root', 'lib.rs', 'const ROOT: u8 = 1 << 3;', 'const ROOT: u8 = 1 << 2;', 'dev', 'Packed'),
    ('counter', 'throughput.rs', 'compress_one_at::<OUT_LEN>(input, counter, self.domain.key()',
     'compress_one_at::<OUT_LEN>(input, 0, self.domain.key()', 'dev', 'Public'),
    ('length', 'ffi_neon_hybrid.rs', 'let packed = flags as u64 | (block_len as u64) << 24u32;\n    call_in_place',
     'let packed = flags as u64 | (block_len as u64) << 16u32;\n    call_in_place', 'dev', 'Kernel'),
    ('order', 'ffi_packed.rs', 'dst.copy_from_slice(&w.to_le_bytes());',
     'dst.copy_from_slice(&w.to_be_bytes());', 'dev', 'Encode'),
    ('pad', 'ffi_packed.rs', 'let mut block = [0u8; crate::BLOCK_LEN];\n    block[..input.len()]',
     'let mut block = [1u8; crate::BLOCK_LEN];\n    block[..input.len()]', 'dev', 'Packed'),
    ('width', 'ffi_packed.rs', 'OUT == 16 || OUT == 32, "compress_one_at',
     'OUT == 16 || OUT == 32 || OUT == 48, "compress_one_at', 'dev', 'Encode'),
    ('label', 'throughput.rs', '((level as u64 + 1) << LEVEL_SHIFT) + index',
     '((level as u64 + 2) << LEVEL_SHIFT) + index', 'dev', 'Root-Place'),
    ('last', 'throughput.rs', 'len >= 1 && len <= last_max(first_chunk)',
     'len >= 1 && len < last_max(first_chunk)', 'dev', 'Root-Last'),
    ('pair', 'throughput.rs', 'let pair = [*left, *right];',
     'let pair = [*right, *left];', 'dev', 'Root-Parent'),
    ('declared', 'throughput.rs', 'assert!(held == len, "the root\'s children hold',
     'assert!(held <= len, "the root\'s children hold', 'dev', 'Root-Join'),
    ('degree', 'platform.rs', 'Platform::NEON => const { checked_degree(16) },',
     'Platform::NEON => const { checked_degree(8) },', 'dev', 'Backend'),
    ('parent', 'tree.rs', '0, self.flags | crate::PARENT | crate::ROOT);',
     '0, self.flags | crate::PARENT);', 'dev', 'Backend'),
    ('tweak-counter', 'ffi_packed.rs', 'compress_one_at::<OUT>(&inputs[i], counters[i],',
     'compress_one_at::<OUT>(&inputs[i], counters[0],', 'dev', 'Tweak'),
    ('tweak-destination', 'ffi_packed.rs', 'outputs[i] = compress_one_at::<OUT>(&inputs[i],',
     'outputs[0] = compress_one_at::<OUT>(&inputs[i],', 'dev', 'Tweak'),
    ('tweak-no-tail', 'ffi_packed.rs', 'for i in done..outputs.len() {',
     'for i in done..done {', 'dev', 'Tweak'),
    ('tweak-length', 'ffi_packed.rs', '    assert_eq!(counters.len(), outputs.len(), "counters and outputs must have the same length");',
     '    #[cfg(debug_assertions)]\n    assert_eq!(counters.len(), outputs.len(), "counters and outputs must have the same length");',
     'release', 'Tweak'),
]


def reject(folder, name, file, old, new, profile, module):
    folder.mkdir()
    copy = folder/'candidate'
    shutil.copytree(ROOT, copy, symlinks=True, ignore=shutil.ignore_patterns(
        '.git', '.lake', 'target', 'tmp', '__pycache__', '*.olean*'))
    path = copy/'src'/file
    text = path.read_text()
    assert text.count(old) == 1, 'update control: '+name
    path.write_text(text.replace(old, new))
    work = folder/'check'
    with (folder/'run.log').open('xb') as log:
        result = subprocess.run(['timeout', '-k', '3s', '300s', sys.executable, '-I', '-B', '-u',
                                 copy/API/'check.py', work], timeout=307, stdout=log, stderr=log)
    # A different rejection (e.g. a compiler error, missing dependency,
    # failed signature binding, timeout, or a linter) does not pass.
    assert result.returncode == 1 and not (work/'passed.json').exists(), name
    if profile == 'release':
        assert (work/'dev/checked.json').exists(), 'dev should still pass'
    stage = work/profile
    assert (stage/'obj/Api/Funs.olean').exists() and (stage/'obj/Signatures.olean').exists()
    errors = (stage/'log'/(module+'.log')).read_text()
    assert 'timeout' not in errors.lower() and 'unknown identifier' not in errors.lower(), name
    proof_error = next(s for s in errors.splitlines() if '.lean:' in s and ': error:' in s and 'unused' not in s.lower())
    if name == 'degree':
        # The proof uses an equality constructor: require the disagreement
        # between the extracted NEON branch and the expected degree.
        assert 'Application type mismatch' in proof_error and 'rfl' in errors
        assert 'platform.Platform.NEON => ok 8#usize' in errors and 'ok (width platform.Platform.NEON)' in errors
    else:
        assert any(s in proof_error for s in ('unsolved goals','Tactic `','Type mismatch','omega could not')), proof_error
    if name == 'release':
        assert 'unsolved goals' in proof_error and 'fail Error.assertionFailure' in errors
    print(f'{name}: rejected in {profile} at {proof_error}', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        sys.exit('Usage: python3 -I -B controls.py NEW_DIRECTORY')
    out = Path(sys.argv[1]).resolve()
    assert not out.is_relative_to(ROOT)
    out.mkdir()
    for case in CASES:
        reject(out/case[0], *case)
