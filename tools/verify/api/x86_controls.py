"""Planted semantic Rust fault controls for the x86-64 proof suite (`x86_check.py`).
Every mutation must translate cleanly through Charon + Aeneas and fail in its
exact intended Lean proof module (never by compiler error or timeout).
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from control_result import check_mutation
import entry_faults
SPLIT = '    assert!(len > CHUNK_LEN as u64, "a chunk or less does not split");'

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
] + entry_faults.cases(arm=False)


def reject(folder, name, file, old, new, profile, module):
    proof_error, errors = check_mutation('x86_check.py', folder, name, file, old, new, profile, module, 360)
    if name.startswith('x86-entry-'):
        entry_faults.require(name, profile, proof_error, errors)
    print(f'{name}: rejected in {profile} at {proof_error}', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        sys.exit('Usage: python3 -I -B x86_controls.py NEW_DIRECTORY')
    out = Path(sys.argv[1]).resolve()
    assert not out.is_relative_to(ROOT)
    out.mkdir()
    for case in CASES:
        reject(out / case[0], *case)
