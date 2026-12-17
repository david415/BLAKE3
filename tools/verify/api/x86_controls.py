"""Planted semantic Rust fault controls for the x86-64 proof suite (`x86_check.py`).
Every mutation must translate cleanly through Charon + Aeneas and fail in its
exact intended Lean proof module (never by compiler error or timeout).
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from control_result import check_mutation, equalities
import entry_faults
SPLIT = '    assert!(len > CHUNK_LEN as u64, "a chunk or less does not split");'

# Change the translated callers, never the two opaque services. In particular
# changing only `rem.is_empty()` must be visible in the generated closure.
CHUNK = (
    ('filter', 'filter(|_| rem.is_empty())', 'filter(|_| !rem.is_empty())', 'dev'),
    ('blocks', 'call(platform, prefix, key, last, u8::try_from(BLOCK_LEN)',
     'call(platform, whole, key, last, u8::try_from(BLOCK_LEN)', 'dev'),
    ('full', 'u8::try_from(BLOCK_LEN).unwrap()', '0', 'dev'),
    ('partial', 'return chunk_root_partial(platform, input, key, flags);',
     'return chunk_root_partial(platform, rem, key, flags);', 'dev'),
    ('pad', 'pad_block(&mut padded.0, tail)', 'pad_block(&mut padded.0, input)', 'dev'),
    ('length', 'u8::try_from(tail.len()).expect("tail < BLOCK_LEN")', '64', 'dev'),
    ('key', 'prefix, key, last, u8::try_from(tail.len())',
     'prefix, crate::IV, last, u8::try_from(tail.len())', 'dev'),
    ('flags', 'u8::try_from(BLOCK_LEN).unwrap(), flags)',
     'u8::try_from(BLOCK_LEN).unwrap(), if cfg!(debug_assertions) { flags } else { 0 })', 'release'),
    ('bounds', 'assert!(input.len() <= CHUNK_LEN, "one chunk or less");',
     'debug_assert!(input.len() <= CHUNK_LEN, "one chunk or less");', 'release'),
)

CASES = [
    ('g_rot16', 'platform.rs',
     's[d] = (s[d] ^ s[a]).rotate_right(16);',
     's[d] = (s[d] ^ s[a]).rotate_right(15);', 'dev', 'ScalarCompress'),
    ('sched_r3', 'platform.rs',
     '[10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],',
     '[7, 10, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],', 'dev', 'ScalarCompress'),
    ('ff_xor', 'platform.rs',
     'cv[7] = s[7] ^ s[15];',
     'cv[7] = s[7] ^ s[14];', 'dev', 'ScalarCompress'),
    ('le32_guard', 'platform.rs',
     'if wide_avx512() && block_len <= 32 {',
     'if wide_avx512() && block_len < 32 {', 'dev', 'Kernel'),
    ('xcr0_zmm', 'platform.rs',
     'let (ymm, zmm) = (0b110, 0b1110_0110);',
     'let (ymm, zmm) = (0b110, 0b0110_0110);', 'dev', 'Features'),
    ('wide_fam', 'platform.rs',
     'const fn wide_cpu(amd: bool, family: u32) -> bool {\n    amd && family >= 0x1A\n}',
     'const fn wide_cpu(amd: bool, family: u32) -> bool {\n    amd && family >= 0x19\n}', 'dev', 'Features'),
    ('x86_plat_avx2', 'platform.rs',
     'if sse41 && avx2 && avx512 {',
     'if sse41 && avx512 {', 'dev', 'Features'),
    ('left_chunks_shift', 'tree.rs',
     '1usize << (usize::BITS - 1 - (n - 1).leading_zeros())',
     '1usize << (usize::BITS - 1 - n.leading_zeros())', 'dev', 'Helpers'),
    ('level_of_pow2', 'throughput.rs',
     'assert!(len >= CHUNK && len % CHUNK == 0 && (len / CHUNK).is_power_of_two(), "a whole subtree holds a power of two of chunks");',
     'assert!(len >= CHUNK && len % CHUNK == 0, "a whole subtree holds a power of two of chunks");', 'dev', 'Helpers'),
    ('degree_avx2', 'platform.rs',
     'Platform::AVX2 => const { checked_degree(8) },',
     'Platform::AVX2 => const { checked_degree(4) },', 'dev', 'Backend'),
    ('parent_root_flag', 'tree.rs',
     '0, self.flags | crate::PARENT | crate::ROOT);',
     '0, self.flags | crate::PARENT);', 'dev', 'Backend'),
    ('release_split', 'throughput.rs', SPLIT, '    #[cfg(debug_assertions)]\n' + SPLIT, 'release', 'Split'),
    ('parents_flag', 'lib.rs', '    let parents_so_far = parent_blocks.len();\n    let flags = flags | PARENT;',
     '    let parents_so_far = parent_blocks.len();\n    let flags = flags;', 'dev', 'Rows'),
    ('parents_counter', 'lib.rs', '0, // Parents always use counter 0.', '1, // Parents always use counter 0.', 'dev', 'Rows'),
    ('parents_odd', 'lib.rs', 'out[parents_so_far * OUT_LEN..][..OUT_LEN].copy_from_slice(remainder);',
     'out[..OUT_LEN].copy_from_slice(remainder);', 'dev', 'Rows'),
    ('parents_count', 'lib.rs', 'copy_from_slice(remainder);\n        parents_so_far + 1',
     'copy_from_slice(remainder);\n        parents_so_far', 'dev', 'Rows'),
    ('stack_push', 'stack_vec.rs', 'self.buf[self.len].write(value);\n        self.len += 1;',
     'self.buf[self.len].write(value);\n        self.len += 2;', 'dev', 'Rows'),
] + entry_faults.cases(arm=False) + [
    ('x86-chunk-' + name, 'ffi_chunk_root.rs', old, new, profile, 'Blocks') for name, old, new, profile in CHUNK
]


# Normalize whitespace but require the whole failed equation. In particular,
# the dropped-prefix control must fail on a nonempty prefix and remainder;
# a stuck equality on the empty-prefix case alone would prove nothing.
FULL = 'RootCalls.kernel p pre key b 64#u8 f'
TAIL = '(word (↑(rem x)).length)'
REMAINDER = ('left : (↑(rem x)).length = (↑x).length % 64',)


def padded(src='(rem x)', key='key', n=TAIL, var='last'):
    return (f'do let ({var}, _) ← RootCalls.pad (Array.repeat 64#usize none) {src} '
            f'RootCalls.kernel p (blocks x) {key} {var} {n} f')


CHUNK_GOALS = {
    'filter': ('ok (if ¬(↑s).length = 0 then some (b, pre) else none)',
               'ok (if (↑s).length = 0 then some (b, pre) else none)', ('s : S U8',)),
    'blocks': ('RootCalls.kernel p (blocks x) key b 64#u8 f', FULL, ('eq : ↑pre ++ [b] = ↑(blocks x)',)),
    'full': ('RootCalls.kernel p pre key b 0#u8 f', FULL, ('zero : (↑(rem x)).length = 0',)),
    'partial': ('chunk_root.chunk_root_partial p (rem x) key f', 'chunk_root.chunk_root_partial p x key f',
                ('empty : ↑(blocks x) = []', 'empty : ¬↑(blocks x) = []\nnonzero : (↑(rem x)).length ≠ 0')),
    'pad': ('(' + padded(src='x') + ')', padded(), REMAINDER),
    'length': ('(' + padded(n='64#u8') + ')', padded(var='b'), REMAINDER),
    'key': ('(' + padded(key='IV') + ')', padded(var='b'), REMAINDER),
    'flags': ('RootCalls.kernel p pre key b 64#u8 0#u8', FULL, ('f : U8',)),
    'bounds': ('(do let (whole, rem) ← core.slice.Slice.as_chunks 64#usize x '
               'let o ← core.slice.Slice.split_last whole let o1 ← core.option.Option.filter '
               'chunk_root.chunk_root.closure.Insts.CoreOpsFunctionFnOnceTupleShared5PairShared2ArrayU864Shared3SliceArrayU864Bool '
               'o rem match o1 with | none => chunk_root.chunk_root_partial p x key f '
               '| some p_1 => let (last, «prefix») := p_1 do '
               'let r ← U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN '
               'let i ← core.result.Result.unwrap core.num.error.TryFromIntError.Insts.CoreFmtDebug r '
               'chunk_root.call p «prefix» key last i f)', 'fail Error.assertionFailure', ('h : 1024 < (↑x).length',)),
}


def handoff_failure(name, profile, proof_error, errors):
    tag = name.removeprefix('x86-chunk-')
    assert profile == ('release' if tag in ('bounds', 'flags') else 'dev'), name
    left, right, facts = CHUNK_GOALS[tag]
    goals = equalities(name, proof_error, errors)
    assert len(goals) == len(facts), (name, goals)
    for (context, lhs, rhs), fact in zip(goals, facts, strict=True):
        assert (lhs, rhs) == (left, right), (name, lhs, rhs)
        assert set(fact.splitlines()) <= set(context.splitlines()), (name, fact)


def reject(folder, name, file, old, new, profile, module):
    proof_error, errors = check_mutation('x86_check.py', folder, name, file, old, new, profile, module, 360)
    if name.startswith('x86-entry-'):
        entry_faults.require(name, profile, proof_error, errors)
    elif name.startswith('x86-chunk-'):
        handoff_failure(name, profile, proof_error, errors)
    print(f'{name}: rejected in {profile} at {proof_error}', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        sys.exit('Usage: python3 -I -B x86_controls.py NEW_DIRECTORY')
    out = Path(sys.argv[1]).resolve()
    assert not out.is_relative_to(ROOT)
    out.mkdir()
    for case in CASES:
        reject(out / case[0], *case)
