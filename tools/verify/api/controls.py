"""Separate, disposable source mutations. Run after the positive check."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from control_result import check_mutation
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
    ('dispatch-platform', 'ffi_packed.rs',
     'if matches!(platform, Platform::SME2 { .. }) {\n        let groups = total / 16;',
     'if matches!(platform, Platform::NEON { .. }) {\n        let groups = total / 16;', 'dev', 'Dispatch'),
    ('dispatch-stride', 'ffi_packed.rs', 'done += groups * 11;', 'done += groups * 10;', 'dev', 'Dispatch'),
    ('dispatch-overlap', 'ffi_packed.rs', 'run_neon(outputs, total - 11, 1);',
     'run_neon(outputs, total - 10, 1);', 'dev', 'Dispatch'),
    ('dispatch-threshold', 'ffi_packed.rs', 'if rem >= pad_min {',
     'if if cfg!(debug_assertions) { rem >= pad_min } else { rem > pad_min } {', 'release', 'Dispatch'),
    ('hot-pad', 'lib.rs', 'padded = [0u8; BLOCK_LEN];\n            padded[..input.len()]',
     'padded = [1u8; BLOCK_LEN];\n            padded[..input.len()]', 'dev', 'Hot'),
    ('hot-length', 'lib.rs', 'u8::try_from(input.len()).expect("block <= 64")',
     'u8::try_from(BLOCK_LEN).expect("block <= 64")', 'dev', 'Hot'),
    ('hot-end', 'lib.rs', '            CHUNK_END | ROOT,\n            &mut out,',
     '            CHUNK_END,\n            &mut out,', 'dev', 'Hot'),
    ('hot-kernel', 'ffi_neon_hybrid.rs', 'unsafe { hash_chunk_with::<true>(input, blocks, last,',
     'unsafe { hash_chunk_with::<false>(input, blocks, last,', 'dev', 'Hot'),
    ('hot-bounds', 'lib.rs', 'assert!(input.len() <= BLOCK_LEN, "one block or less");',
     'debug_assert!(input.len() <= BLOCK_LEN, "one block or less");', 'release', 'Hot'),
    ('hot-cut', 'throughput.rs', 'if input.len() <= crate::BLOCK_LEN {',
     'if if cfg!(debug_assertions) { input.len() <= crate::BLOCK_LEN } else { input.len() < crate::BLOCK_LEN } {',
     'release', 'Hot'),
]


def dispatch_failure(name, proof_error, errors):
    # The disputed operand must reach the proof goal, not just the translation.
    kind, operand = {
        'dispatch-platform': ('Application type mismatch', 'platform.Platform.SME2 => ok false'),
        'dispatch-stride': ('unsolved goals', 'q * 10#usize'),
        'dispatch-overlap': ('Application type mismatch', 'Slice.len row - 10#usize'),
        'dispatch-threshold': ('Application type mismatch', 'rem2 > threshold'),
    }[name]
    assert kind in proof_error and operand in errors, (name, proof_error, operand)


def hot_failure(name, profile, proof_error, errors):
    # Require a goal about the disputed handoff, not a match in a hint.
    expected, operands = {
        'hot-pad': ('dev', ('Array.repeat 64#usize 1#u8', 'token (padded x h)')),
        'hot-length': ('dev', ('TryFromIntError.try_from BLOCK_LEN', 'word ↑(Slice.len x)')),
        'hot-end': ('dev', ('cv 0#u64 f 1#u8 2#u8', 'cv 0#u64 f 1#u8 10#u8')),
        'hot-kernel': ('dev', ('RootCalls.chunk false', 'RootCalls.chunk true')),
        'hot-bounds': ('release', ('TryFromSharedArraySlice.try_from 64#usize x', 'fail Error.assertionFailure')),
        'hot-cut': ('release', ('Slice.len x < BLOCK_LEN', '(↑x).length ≤ 64')),
    }[name]
    assert profile == expected and proof_error.endswith('unsolved goals'), (name, proof_error)
    goal = errors.split(proof_error, 1)[1].split('\nHot.lean:', 1)[0].partition('⊢')[2]
    assert all(op in ' '.join(goal.split()) for op in operands), (name, operands, goal)


def reject(folder, name, file, old, new, profile, module):
    proof_error, errors = check_mutation('check.py', folder, name, file, old, new, profile, module, 300)
    if module == 'Hot':
        hot_failure(name, profile, proof_error, errors)
    elif module == 'Dispatch':
        dispatch_failure(name, proof_error, errors)
    elif name == 'degree':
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
