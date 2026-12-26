#!/usr/bin/env python3
"""Unit tests for tools/gen_packed_x86.py rolled 64-byte AVX-512 kernels."""
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import gen_packed_x86 as gen


class TestGenPackedX86(unittest.TestCase):
    def test_avx512_tweak64_and_xof_many32_use_rolled_7_round_loops(self):
        for fn, name in (
            (lambda: gen.emit_avx512("blake3_servil_avx512_packed16", 16, tweak=False), "packed16"),
            (lambda: gen.emit_avx512("blake3_servil_avx512_packed32", 32, tweak=False), "packed32"),
            (lambda: gen.emit_avx512("blake3_servil_avx512_packed_tweak16", 16, tweak=True), "packed_tweak16"),
            (lambda: gen.emit_avx512("blake3_servil_avx512_packed_tweak32", 32, tweak=True), "packed_tweak32"),
            (lambda: gen.emit_avx512("blake3_servil_avx512_packed_tweak64", 64, tweak=True), "packed_tweak64"),
            (lambda: gen.emit_avx512_tweak_merkle16("blake3_servil_avx512_tweak_merkle16"), "tweak_merkle16"),
            (lambda: gen.emit_avx512_x32("blake3_servil_avx512_packed16_x32", 16, tweak=False), "packed16_x32"),
            (lambda: gen.emit_avx512_x32("blake3_servil_avx512_packed32_x32", 32, tweak=False), "packed32_x32"),
            (lambda: gen.emit_avx512_x32("blake3_servil_avx512_packed_tweak16_x32", 16, tweak=True), "packed_tweak16_x32"),
            (lambda: gen.emit_avx512_x32("blake3_servil_avx512_packed_tweak32_x32", 32, tweak=True), "packed_tweak32_x32"),
            (lambda: gen.emit_avx512_x32("blake3_servil_avx512_packed_tweak64_x32", 64, tweak=True), "packed_tweak64_x32"),
            (lambda: gen.emit_avx512_xof_many32("blake3_servil_xof_many32_avx512"), "xof_many32_avx512"),
        ):
            asm = fn()
            self.assertIn("dec r11d", asm, f"{name} should use a rolled 7-round loop")
            self.assertLess(len(asm.splitlines()), 750, f"{name} should stay compact (<750 lines)")

    def test_avx2_tweak64_and_xof_many_use_rolled_7_round_loops(self):
        for fn, name in (
            (lambda: gen.emit_avx2("blake3_servil_avx2_packed_tweak64", 64, tweak=True), "avx2_packed_tweak64"),
            (lambda: gen.emit_avx2_xof_many("blake3_servil_xof_many_avx2"), "xof_many_avx2"),
        ):
            asm = fn()
            self.assertIn("lea r10, [rip + .Lsched_avx2_64]", asm, f"{name} should load AVX2 round schedule")
            self.assertIn("cmp byte ptr [r10], 0xff", asm, f"{name} should use a rolled 7-round loop")
            self.assertLess(len(asm.splitlines()), 450, f"{name} should stay compact (<450 lines)")

    def test_zero_message_xof0_and_range0_use_rolled_6_round_loops(self):
        for fn, name, counter, limit in (
            (lambda: gen.emit_avx512_xof0("blake3_servil_avx512_xof0", x32=False, range0=False), "avx512_xof0", "mov eax, 6", 450),
            (lambda: gen.emit_avx512_xof0("blake3_servil_avx512_xof0_x32", x32=True, range0=False), "avx512_xof0_x32", "mov eax, 6", 800),
            (lambda: gen.emit_avx512_xof0("blake3_servil_avx512_tweak_range0", x32=False, range0=True), "avx512_tweak_range0", "mov eax, 6", 420),
            (lambda: gen.emit_avx512_xof0("blake3_servil_avx512_tweak_range0_x32", x32=True, range0=True), "avx512_tweak_range0_x32", "mov eax, 6", 700),
            (lambda: gen.emit_avx2_xof0("blake3_servil_avx2_xof0", range0=False), "avx2_xof0", "mov eax, 6", 600),
            (lambda: gen.emit_avx2_xof0("blake3_servil_avx2_tweak_range0", range0=True), "avx2_tweak_range0", "mov eax, 6", 550),
            (lambda: gen.emit_avx2_tweak_range0_p9("blake3_servil_avx2_tweak_range0_p9"), "avx2_tweak_range0_p9", "mov r15d, 6", 750),
        ):
            asm = fn()
            self.assertIn(counter, asm, f"{name} should use a rolled 6-round loop for rounds 1..6")
            self.assertLess(len(asm.splitlines()), limit, f"{name} should stay compact (<{limit} lines)")

    def test_avx512_tweak_chain_range_seq_use_rolled_loops(self):
        for fn, name, sched_sym, counter, limit in (
            (lambda: gen.emit_avx512_tweak_chain16_x32("blake3_servil_avx512_tweak_chain16_x32"), "tweak_chain16_x32", ".Lsched_packed16 + 64", "mov r12d, 6", 800),
            (lambda: gen.emit_avx512_tweak_chain16_strided("blake3_servil_avx512_tweak_chain16_strided", x32=False), "tweak_chain16_strided", ".Lsched_packed16 + 64", "mov r12d, 6", 500),
            (lambda: gen.emit_avx512_tweak_chain16_strided("blake3_servil_avx512_tweak_chain16_strided_x32", x32=True), "tweak_chain16_strided_x32", ".Lsched_packed16 + 64", "mov r12d, 6", 800),
            (lambda: gen.emit_avx512_tweak_range16("blake3_servil_avx512_tweak_range16", x32=False), "tweak_range16", ".Lsched_bcast16 + 64", "mov r11d, 6", 500),
            (lambda: gen.emit_avx512_tweak_range16("blake3_servil_avx512_tweak_range16_x32", x32=True), "tweak_range16_x32", ".Lsched_bcast16 + 64", "mov r11d, 6", 800),
            (lambda: gen.emit_avx512_tweak_seq32("blake3_servil_avx512_tweak_seq32", x32=False), "tweak_seq32", ".Lsched_packed32", "mov r11d, 7", 500),
            (lambda: gen.emit_avx512_tweak_seq32("blake3_servil_avx512_tweak_seq32_x32", x32=True), "tweak_seq32_x32", ".Lsched_packed32", "mov r11d, 7", 800),
        ):
            asm = fn()
            self.assertIn(sched_sym, asm, f"{name} should load {sched_sym}")
            self.assertIn(counter, asm, f"{name} should use a rolled loop ({counter})")
            self.assertLess(len(asm.splitlines()), limit, f"{name} should stay compact (<{limit} lines)")

    def test_checked_in_asm_matches_generator(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            gen.main()
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_packed_x86-64_unix.S"
        self.assertEqual(buf.getvalue(), asm.read_text())


if __name__ == "__main__":
    unittest.main()
