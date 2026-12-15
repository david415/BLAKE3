"""Planted semantic Rust fault controls for the streaming/XOF proof suite (`stream_check.py`).
Every mutation must translate cleanly through Charon + Aeneas and fail in its
exact intended Lean proof module (never by compiler error or timeout).
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
API = Path('tools/verify/api')

XOF_END = '        assert!(buf.len() as u64 <= self.remaining(), "BLAKE3\'s output ends at 2^64 - 1 bytes");'
CHUNK_CAP = '        assert!(input.len() <= CHUNK_LEN - self.count(), "ChunkState::update exceeded one chunk");'

CASES = [
    ('xof_past_end_release', 'lib.rs',
     XOF_END, '        #[cfg(debug_assertions)]\n' + XOF_END, 'release', 'Xof'),
    ('xof_set_pos_stale_cache', 'lib.rs',
     '        self.inner.counter = position / BLOCK_LEN as u64;\n        self.cache_valid = false;',
     '        self.inner.counter = position / BLOCK_LEN as u64;\n        self.cache_valid = true;', 'dev', 'Xof'),
    ('xof_boundary_stale_cache', 'lib.rs',
     '            self.inner.counter += 1;\n            self.position_within_block = 0;\n            self.cache_valid = false;',
     '            self.inner.counter += 1;\n            self.position_within_block = 0;', 'dev', 'Xof'),
    ('xof_missing_root_flag', 'hasher.rs',
     'self.platform.compress_xof(&self.input_chaining_value, &self.block, self.block_len, self.counter, self.flags | ROOT)',
     'self.platform.compress_xof(&self.input_chaining_value, &self.block, self.block_len, self.counter, self.flags)', 'dev', 'Xof'),
    ('chunk_missing_start_flag', 'hasher.rs',
     'if self.blocks_compressed == 0 { CHUNK_START } else { 0 }',
     'if self.blocks_compressed == 1 { CHUNK_START } else { 0 }', 'dev', 'Chunk'),
    ('chunk_wrong_end_flag', 'hasher.rs',
     '(&self.buf, &self.cv, self.buf_len, self.flags | self.start_flag() | CHUNK_END)',
     '(&self.buf, &self.cv, self.buf_len, self.flags | self.start_flag() | (CHUNK_END >> 1))', 'dev', 'Chunk'),
    ('chunk_overflow_release', 'hasher.rs',
     CHUNK_CAP, '        #[cfg(debug_assertions)]\n' + CHUNK_CAP, 'release', 'Chunk'),
    ('chunk_zero_tail_stale_buf', 'hasher.rs',
     '                self.buf_len = 0;\n                self.buf = [0; BLOCK_LEN];\n                self.blocks_compressed += 1;',
     '                self.buf_len = 0;\n                self.blocks_compressed += 1;', 'dev', 'Chunk'),
    ('output_root_missing_flag', 'hasher.rs',
     'self.platform.compress_in_place(&mut cv, &self.block, self.block_len, 0, self.flags | ROOT);',
     'self.platform.compress_in_place(&mut cv, &self.block, self.block_len, 0, self.flags);', 'dev', 'Chunk'),
    ('le_bytes_be', 'hasher.rs',
     'bytes.copy_from_slice(&word.to_le_bytes());',
     'bytes.copy_from_slice(&word.to_be_bytes());', 'dev', 'Kernel'),
    ('subtree_len_shift_off1', 'hasher.rs',
     'let len = 1usize << (usize::BITS - 1 - remaining.leading_zeros());',
     'let len = 1usize << (usize::BITS - 2 - remaining.leading_zeros());', 'dev', 'Extra'),
    ('subtree_len_wrong_lowbit_op', 'hasher.rs',
     'usize::try_from((len as u64).min(so_far & so_far.wrapping_neg())).expect("bounded by len: usize")',
     'usize::try_from((len as u64).min(so_far | so_far.wrapping_neg())).expect("bounded by len: usize")', 'dev', 'Extra'),
    ('parent_output_swap_children', 'hasher.rs',
     '    block[..32].copy_from_slice(left);\n    block[32..].copy_from_slice(right);',
     '    block[..32].copy_from_slice(right);\n    block[32..].copy_from_slice(left);', 'dev', 'Extra'),
    ('saturate_count_short', 'hasher.rs',
     '        self.buf_len = MAX_BUF_LEN;',
     '        self.buf_len = MAX_BUF_LEN - 1;', 'dev', 'Extra'),
]


def reject(folder, name, file, old, new, profile, module):
    folder.mkdir()
    copy = folder / 'candidate'
    shutil.copytree(ROOT, copy, symlinks=True, ignore=shutil.ignore_patterns(
        '.git', '.lake', 'target', 'tmp', '__pycache__', '*.olean*'))
    path = copy / 'src' / file
    text = path.read_text()
    assert text.count(old) == 1, 'update control: ' + name
    path.write_text(text.replace(old, new))
    work = folder / 'check'
    with (folder / 'run.log').open('xb') as log:
        result = subprocess.run(['timeout', '-k', '3s', '360s', sys.executable, '-I', '-B', '-u',
                                 copy / API / 'stream_check.py', work], timeout=370, stdout=log, stderr=log)
    assert result.returncode == 1 and not (work / 'passed.json').exists(), name
    if profile == 'release':
        assert (work / 'dev/checked.json').exists(), 'dev should still pass: ' + name
    stage = work / profile
    assert (stage / 'obj/Api/Funs.olean').exists() and (stage / 'obj/Signatures.olean').exists(), name
    errors = (stage / 'log' / (module + '.log')).read_text()
    assert 'timeout' not in errors.lower() and 'unknown identifier' not in errors.lower(), name
    proof_error = next(s for s in errors.splitlines() if '.lean:' in s and ': error:' in s and 'unused' not in s.lower())
    print(f'{name}: rejected in {profile} at {proof_error}', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        sys.exit('Usage: python3 -I -B stream_controls.py NEW_DIRECTORY')
    out = Path(sys.argv[1]).resolve()
    assert not out.is_relative_to(ROOT)
    out.mkdir()
    jobs = int(os.environ.get('STREAM_CONTROL_JOBS', '1'))
    if jobs <= 1:
        for case in CASES:
            reject(out / case[0], *case)
    else:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {pool.submit(reject, out / case[0], *case): case[0] for case in CASES}
            for fut in as_completed(futs):
                fut.result()
