"""Separate, disposable source mutations. Run after the positive check."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from control_result import check_mutation, equalities
import entry_faults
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
    ('shortcut-min', 'tree.rs', 'assert!((2..=degree).contains(&n), "a multi-chunk subtree cut returns 2 to degree values");',
     'assert!((1..=degree).contains(&n), "a multi-chunk subtree cut returns 2 to degree values");',
     'dev', 'Walk-Steps'),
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
    ('tweak32-flags', 'throughput.rs',
     'crate::ffi_packed::compress_many_at_on::<N, OUT_LEN>(inputs, counters, self.domain.key(), self.domain.flags(), out, turn.platform());',
     'crate::ffi_packed::compress_many_at_on::<N, OUT_LEN>(inputs, counters, self.domain.key(), 0, out, turn.platform());',
     'dev', 'Tweak'),
    ('dispatch-platform', 'ffi_packed.rs',
     'if matches!(platform, Platform::SME2) {\n        let groups = total / 16;',
     'if matches!(platform, Platform::NEON) {\n        let groups = total / 16;', 'dev', 'Dispatch'),
    ('dispatch-stride', 'ffi_packed.rs', 'done += groups * 11;', 'done += groups * 10;', 'dev', 'Dispatch'),
    ('turn-returns', 'platform.rs', 'let held = !SME2_BUSY.0.load(Ordering::Relaxed);',
     'let held = !SME2_BUSY.0.load(Ordering::Relaxed);\n            assert!(held, "the turn is taken");', 'dev', 'HashAll'),
    ('dispatch-overlap', 'ffi_packed.rs', 'run_neon(outputs, total - 11, 1);',
     'run_neon(outputs, total - 10, 1);', 'dev', 'Dispatch'),
    ('dispatch-threshold', 'ffi_packed.rs', 'if rem >= pad_min {',
     'if if cfg!(debug_assertions) { rem >= pad_min } else { rem > pad_min } {', 'release', 'Dispatch'),
    ('dispatch-sme2-overlap', 'ffi_packed.rs', 'run_sme2(outputs, total - 16, 1)',
     'run_sme2(outputs, total - 15, 1)', 'dev', 'Dispatch'),
    ('dispatch-sme2-threshold', 'ffi_packed.rs',
     'if rem >= sme2_overlap_min && run_sme2(outputs, total - 16, 1) {',
     'if if cfg!(debug_assertions) { rem >= sme2_overlap_min } else { rem > sme2_overlap_min } && run_sme2(outputs, total - 16, 1) {',
     'release', 'Dispatch'),
    ('hot-pad', 'lib.rs', 'padded = [0u8; BLOCK_LEN];\n            padded[..input.len()]',
     'padded = [1u8; BLOCK_LEN];\n            padded[..input.len()]', 'dev', 'Hot'),
    ('hot-length', 'lib.rs', 'u8::try_from(len).expect("block <= 64")',
     'u8::try_from(BLOCK_LEN).expect("block <= 64")', 'dev', 'Hot'),
    ('hot-end', 'lib.rs', 'flags, CHUNK_START, CHUNK_END | ROOT, &mut out);',
     'flags, CHUNK_START, CHUNK_END, &mut out);', 'dev', 'Hot'),
    ('hot-kernel', 'lib.rs', 'neon_hybrid::hash_chunk_with::<true>(last.as_ptr(), 1, last,',
     'neon_hybrid::hash_chunk_with::<false>(last.as_ptr(), 1, last,', 'dev', 'Hot'),
    ('hot-bounds', 'lib.rs', 'assert!(input.len() <= BLOCK_LEN, "one block or less");',
     'debug_assert!(input.len() <= BLOCK_LEN, "one block or less");', 'release', 'Hot'),
    ('hot-cut', 'throughput.rs', 'if input.len() <= crate::BLOCK_LEN {',
     'if if cfg!(debug_assertions) { input.len() <= crate::BLOCK_LEN } else { input.len() < crate::BLOCK_LEN } {',
     'release', 'Hot'),
    ('chunk-prefix', 'ffi_neon_hybrid.rs', 'Ok(last) => hash_chunk_tail::<UNROLLED>(input, blocks, last,',
     'Ok(last) => hash_chunk_tail::<UNROLLED>(tail, blocks, last,', 'dev', 'ChunkInput'),
    ('chunk-count', 'ffi_neon_hybrid.rs', 'hash_chunk_with::<UNROLLED>(input.as_ptr(), blocks, last,',
     'hash_chunk_with::<UNROLLED>(input.as_ptr(), 1, last,', 'dev', 'ChunkInput'),
    ('chunk-pad', 'ffi_neon_hybrid.rs', 'padded = [0u8; BLOCK_LEN];\n            padded[..tail.len()]',
     'padded = [1u8; BLOCK_LEN];\n            padded[..tail.len()]', 'dev', 'ChunkInput'),
    ('chunk-length', 'ffi_neon_hybrid.rs', 'u8::try_from(tail_len).expect("tail block <= 64")',
     'u8::try_from(BLOCK_LEN).expect("tail block <= 64")', 'dev', 'ChunkInput'),
    ('chunk-start', 'ffi_neon_hybrid.rs', 'flags, crate::CHUNK_START, end_flags, out)',
     'flags, 0, end_flags, out)', 'dev', 'ChunkInput'),
    ('chunk-end', 'lib.rs', '0, flags, CHUNK_END | ROOT, &mut out);',
     '0, flags, CHUNK_END, &mut out);', 'dev', 'ChunkInput'),
    ('chunk-kernel', 'lib.rs', 'neon_hybrid::hash_chunk_slice::<false>(input, key,',
     'neon_hybrid::hash_chunk_slice::<true>(input, key,', 'dev', 'ChunkInput'),
    ('chunk-bounds', 'ffi_neon_hybrid.rs', 'assert!(input.len() <= CHUNK_LEN, "one chunk or less");',
     'debug_assert!(input.len() <= CHUNK_LEN, "one chunk or less");', 'release', 'ChunkInput'),
    ('chunk-adapter', 'tree.rs', 'return crate::hash_one_chunk_root(input, self.key, self.flags).0;',
     'return crate::hash_one_chunk_root(input, self.key, 0).0;', 'dev', 'Backend'),
    ('route-counter', 'throughput.rs', 'hash_chunk_slice_unrolled(input, self.domain.key(), 0,',
     'hash_chunk_slice_unrolled(input, self.domain.key(), 1,', 'dev', 'HashRoute'),
    ('route-chunk', 'throughput.rs', 'if input.len() <= CHUNK_LEN {\n            let _ =',
     'if input.len() < CHUNK_LEN {\n            let _ =', 'dev', 'HashRoute'),
    ('route-pair', 'throughput.rs', 'if input.len() <= 2 * CHUNK_LEN {\n            let _ =',
     'if input.len() < 2 * CHUNK_LEN {\n            let _ =', 'dev', 'HashRoute'),
    ('route-order', 'throughput.rs', '&children[0], &children[1]));',
     '&children[1], &children[0]));', 'dev', 'HashRoute'),
    ('route-threshold', 'throughput.rs', 'self.turn_if(len >= crate::SME2_SIZED_LEN)',
     'self.turn_if(if cfg!(debug_assertions) { len >= crate::SME2_SIZED_LEN } else { len > crate::SME2_SIZED_LEN })',
     'release', 'HashRoute'),
    ('route-platform', 'throughput.rs', 'Sme2Turn::take(self.platform(), sme2_sized)',
     'Sme2Turn::take(crate::platform::Platform::detect(), sme2_sized)', 'dev', 'HashRoute'),
] + entry_faults.cases(arm=True)


def dispatch_failure(name, proof_error, errors):
    # The disputed operand must reach the proof goal, not just the translation.
    kind, operand = {
        'dispatch-platform': ('Application type mismatch', 'platform.Platform.SME2 => ok false'),
        'dispatch-stride': ('unsolved goals', 'q * 10#usize'),
        'dispatch-overlap': ('Application type mismatch', 'Slice.len row - 10#usize'),
        'dispatch-threshold': ('Application type mismatch', 'rem2 > threshold'),
        'dispatch-sme2-overlap': ('unsolved goals', 'Slice.len row - 15#usize'),
        'dispatch-sme2-threshold': ('unsolved goals', 'rem > overlap'),
    }[name]
    assert kind in proof_error and operand in errors, (name, proof_error, operand)


def handoff_failure(name, profile, proof_error, errors):
    # Every failed goal must show the mutant on the left of the equality
    # and the expected call on the right. A wrong cutoff affects the arm at
    # the boundary *and* every subsequent proof that the arm was skipped.
    parent = 'platform.Platform.detect aarch64_parent_compress s.domain.key'
    serial = 'hash_serial_on x s.domain.key s.domain.flags turn.platform'
    expected, left, *right = {
        'hot-pad': ('dev', 'Array.repeat 64#usize 1#u8', 'token (padded x h)'),
        'hot-length': ('dev', 'TryFromIntError.try_from BLOCK_LEN', 'word ↑(Slice.len x)'),
        'hot-end': ('dev', 'cv 0#u64 f 1#u8 2#u8', 'cv 0#u64 f 1#u8 10#u8'),
        'hot-kernel': ('dev', 'RootCalls.chunk false', 'RootCalls.chunk true'),
        'hot-bounds': ('release', 'TryFromSharedArraySlice.try_from 64#usize x', 'fail Error.assertionFailure'),
        'hot-cut': ('release', 'Slice.len x < BLOCK_LEN', '(↑x).length ≤ 64'),
        'chunk-prefix': ('dev', 'source := suffix x', 'source := x'),
        'chunk-count': ('dev', '{ source := x } 1#usize', '{ source := x } (word (length x))'),
        'chunk-pad': ('dev', 'Array.repeat 64#usize 1#u8', '(word (length x)) (last x)'),
        'chunk-length': ('dev', 'TryFromIntError.try_from BLOCK_LEN', 'word ↑(Slice.len (suffix x))'),
        'chunk-start': ('dev', 'cv t f 0#u8 finish out', 'cv t f 1#u8 finish out'),
        'chunk-end': ('dev', 'cv 0#u64 f 1#u8 2#u8', 'cv 0#u64 f 1#u8 10#u8'),
        'chunk-kernel': ('dev', 'RootCalls.chunk true', 'RootCalls.chunk false'),
        'chunk-bounds': ('release', 'Usize.div_ceil (Slice.len x) BLOCK_LEN', 'fail Error.assertionFailure'),
        'chunk-adapter': ('dev', 'hash_one_chunk_root x k.key 0#u8', 'hash_one_chunk_root x k.key k.flags'),
        'route-counter': ('dev', 's.domain.key 1#u64 s.domain.flags', 's.domain.key 0#u64 s.domain.flags'),
        'route-chunk': ('dev', 'Slice.len x < CHUNK_LEN', 'platform.Platform.detect RootCalls.chunk true', parent, serial),
        'route-pair': ('dev', 'Slice.len x < 2048#usize', parent, serial),
        'route-order': ('dev', '4#u8 ||| 8#u8) r l', '4#u8 ||| 8#u8) l r'),
        'route-threshold': ('release', 'Slice.len x > 16384#usize', '16384 ≤ (↑x).length'),
        'route-platform': ('dev', 'platform.Platform.detect platform.Sme2Turn.take p',
                           'platform.Sme2Turn.take (if s.on_this_core = true then platform.Platform.NEON else p)'),
    }[name]
    assert profile == expected, (name, profile)
    goals = equalities(name, proof_error, errors)
    if len(right) == 1:
        right *= len(goals)  # the full and padded arms can fail identically
    assert len(goals) == len(right), (name, goals)
    for (_, lhs, rhs), wanted in zip(goals, right, strict=True):
        assert left in lhs and wanted in rhs, (name, left, wanted, lhs, rhs)


def reject(folder, name, file, old, new, profile, module):
    proof_error, errors = check_mutation('check.py', folder, name, file, old, new, profile, module, 300)
    if name.startswith('arm-entry-'):
        entry_faults.require(name, profile, proof_error, errors)
    elif name.startswith(('hot-', 'chunk-', 'route-')):
        handoff_failure(name, profile, proof_error, errors)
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
