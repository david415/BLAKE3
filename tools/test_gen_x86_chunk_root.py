#!/usr/bin/env python3
"""Unit tests for tools/gen_x86_chunk_root.py compact rolled kernels."""
import unittest
from pathlib import Path

import gen_x86_chunk_root as gen


class TestGenX86ChunkRoot(unittest.TestCase):
    def test_avx2_and_avx512_chunk_root_use_single_rolled_body(self):
        for isa in ("avx2", "avx512"):
            lines = [l.strip() for l in gen.kernel_chunk_root(isa)]
            self.assertEqual(lines.count("dec al"), 1, f"{isa}_chunk_root should have one rolled 7-round body")
            self.assertLess(len(lines), 200, f"{isa}_chunk_root should stay compact (<200 lines)")

    def test_avx2_and_avx512_root32_are_rolled(self):
        for isa in ("avx2", "avx512"):
            lines = [l.strip() for l in gen.kernel_root32(isa)]
            self.assertEqual(lines.count("dec al"), 1, f"{isa}_root32 should use a rolled 7-round loop")
            self.assertLess(len(lines), 150, f"{isa}_root32 should stay compact (<150 lines)")

    def test_checked_in_asm_matches_generator(self):
        import io
        from contextlib import redirect_stdout

        buf = io.StringIO()
        with redirect_stdout(buf):
            gen.main()
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_chunk_root_x86-64_unix.S"
        self.assertEqual(buf.getvalue(), asm.read_text())


if __name__ == "__main__":
    unittest.main()
