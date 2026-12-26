#!/usr/bin/env python3
"""Unit tests for tools/gen_x86.py and tools/gen_output8.py rolled kernels."""
import subprocess
import sys
import unittest
from pathlib import Path

import gen_x86 as gen


class TestGenX86(unittest.TestCase):
    def test_avx512_8_and_16_partial_kernels_are_rolled(self):
        for isa in ("avx512_8", "avx512_16"):
            k = gen.Kernel(isa)
            k.body(f"blake3_servil_partial_{isa}")
            stripped = [l.strip() for l in k.lines]
            self.assertEqual(stripped.count("dec al"), 1, f"{isa} should use a rolled 7-round loop")
            self.assertLess(len(stripped), 320, f"{isa} should stay compact (<320 lines)")

    def test_sse41_avx2_partial_and_output8_are_rolled(self):
        self.assertEqual(len(gen.sched_bytes()), 7 * 16 + 1)
        self.assertEqual(gen.sched_bytes()[-1], 0xFF)
        for isa in ("sse41", "avx2"):
            k = gen.Kernel(isa)
            k.body(f"blake3_servil_partial_{isa}")
            stripped = [l.strip() for l in k.lines]
            self.assertIn("lea rcx, [rip+.Lpartial_sched]", stripped, f"{isa} should load round schedule")
            self.assertIn("cmp byte ptr [rcx], 0xff", stripped, f"{isa} should use a rolled 7-round loop")
            self.assertLess(len(stripped), 420, f"{isa} should stay compact (<420 lines)")
        root = Path(__file__).resolve().parent.parent
        out8 = subprocess.check_output([sys.executable, str(root / "tools" / "gen_output8.py")], text=True)
        self.assertIn("lea rcx, [rip+.Lout8_sched]", out8)
        self.assertIn("cmp byte ptr [rcx], 0xff", out8)
        self.assertEqual(out8, (root / "c" / "blake3_output8.S").read_text())

    def test_checked_in_asm_matches_generator(self):
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_partial_x86-64_unix.S"
        self.assertEqual("\n".join(gen.unix()) + "\n", asm.read_text())


if __name__ == "__main__":
    unittest.main()
