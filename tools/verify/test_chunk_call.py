"""The ABI check must reject changes to a real rustc tail call."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from z3 import BitVecVal, simplify
from api import certificate, chunk_call as chunk

hybrid = chunk.hybrid


# Darwin arm64, pinned Rust, both choices. Runtime proofs disassemble
# the fresh object, never this fixture.
BODY = '''mov x9, x5
mov x10, x4
mov x8, x2
ldr x5, [sp, #8]
ldrb w11, [sp]
mov w12, w6
mov w13, w7
orr x12, x12, x13, lsl #8
orr x11, x12, x11, lsl #16
mov w12, w3
orr x4, x11, x12, lsl #24
mov x2, x10
mov x3, x9
mov x6, x8'''


def instructions(text):
    return {i*4: (op, chunk.arm.split_operands(args)) for i, (op, args) in
            enumerate(line.split(' ', 1) for line in text.splitlines())}


class ChunkCall(unittest.TestCase):
    def test_arguments(self):
        chunk.handoff(instructions(BODY))
        for old, new in [('x6, x8', 'x6, x0'), ('x3, x9', 'w3, w9'), ('lsl #16', 'lsl #8'),
                         ('w12, w6', 'x12, x6'), ('w12, w3', 'w12, w7')]:
            with self.subTest(change=new), self.assertRaisesRegex(AssertionError, 'arguments differ'):
                chunk.handoff(instructions(BODY.replace(old, new)))
        with self.assertRaises(chunk.arm.Unproved):
            chunk.handoff(instructions(BODY.replace('w11, [sp]', 'w11, [sp, #1]')))

    def test_compression_operands_at_every_block(self):
        # Check the arguments reaching the actual compression boundary. Mark
        # each source block, CV and flag independently, and keep t above 2^32.
        def byte(n):
            return BitVecVal(n, 8)

        def little(data):
            return [int.from_bytes(data[i:i+4], 'little') for i in range(0, len(data), 4)]

        counter = BitVecVal(2**63 + 19, 64)
        key = bytes(range(32))
        last = bytes(range(192, 256))
        for count in range(1, 17):
            prefix = bytes(i % 251 for i in range(64*(count-1)))
            calls = []

            def compression(cv, words, t, n, flags):
                calls.append(([simplify(w).as_long() for w in cv], [simplify(w).as_long() for w in words],
                              t.as_long(), simplify(n).as_long(), simplify(flags).as_long()))
                return [BitVecVal(16*len(calls) + j, 32) for j in range(16)]

            with self.subTest(count=count), patch.object(hybrid.spec, 'compress', compression):
                result = hybrid.c1_value(hybrid.c1.PROGRAMS[count-1], list(map(byte, prefix)), list(map(byte, last)),
                                         list(map(byte, key)), counter, byte(0x88), byte(1), byte(10), byte(7))
                cv = little(key)
                self.assertEqual(len(calls), count)
                for i, call in enumerate(calls):
                    final = i == count-1
                    want = little(last if final else prefix[64*i:64*(i+1)])
                    # The base already includes ROOT. Adding the end byte
                    # instead of ORing it would carry into the next bit.
                    self.assertEqual(call, (cv, want, 2**63+19, 7 if final else 64,
                                            (0x8a if final else 0x88) + (i == 0)))
                    cv = list(range(16*(i+1), 16*(i+1)+8))
                self.assertEqual([w.as_long() for w in result], cv)

    def test_proofs_bind_the_same_programs(self):
        c1 = hybrid.c1
        self.assertEqual(len(c1.PROGRAMS), 16)
        self.assertIn('ChunkSteps', chunk.check.MODULES)
        self.assertIn('ChunkProgram.checked', chunk.check.CLAIMS)
        self.assertIn('ChunkKernel.calls_iff', chunk.check.CLAIMS)
        text = c1.lean()
        digest = sha256(text.encode()).hexdigest()
        receipt = {'sources': {'ChunkSteps': digest}}
        self.assertEqual(chunk.require_programs(receipt), c1.PROGRAMS)
        for change in [(128, 64, False, False), (64, None, False, False),
                       (64, 64, True, False), (64, 64, False, True), (None, 64, False, False)]:
            rows = list(c1.PROGRAMS)
            rows[-1] = (rows[-1][0], change, *rows[-1][2:])
            with self.subTest(change=change), patch.object(c1, 'PROGRAMS', tuple(rows)):
                with self.assertRaisesRegex(AssertionError, 'program'):
                    chunk.require_programs(receipt)

    def test_program_used_by_each_native_worker(self):
        row = hybrid.c1.PROGRAMS[2]
        case = ('image', 'c1', 'stop', 3, False, row)
        with patch.object(hybrid, 'prove_c1', return_value=(4000, row)) as proof:
            self.assertEqual(chunk.prove(case), (('c1', 3, False), 4000))
            proof.assert_called_once_with('image', 3, False, 'c1', 'stop', input_is_last=False)
            proof.return_value = 4000, hybrid.c1.PROGRAMS[1]
            with self.assertRaisesRegex(AssertionError, 'program'):
                chunk.prove(case)
        for invalid in (0, 17):
            with self.assertRaisesRegex(ValueError, 'one to sixteen'):
                hybrid.prove_c1(None, invalid, False)

    def test_chunk_proof_dependency_policy(self):
        paths = certificate.ARM_PATHS
        self.assertTrue(paths.keys() <= chunk.check.CLAIMS.keys())
        self.assertIn('ChunkKernel.calls_iff', paths['Serial.short'])
        self.assertIn('ChunkKernel.calls_iff', paths['HashAll.one_plain'])
        self.assertIn('ChunkProgram.checked', paths['ChunkKernel.agreement'])
        self.assertIn('ChunkKernel.agreement', paths['ChunkKernel.calls_iff'])

    def test_keep_only_the_client_that_passed(self):
        for target, failed in [(chunk.check.TARGET, False), (chunk.check.TARGET, True), ('x86_64-unknown-linux-gnu', False)]:
            with self.subTest(target=target, failed=failed), TemporaryDirectory() as td:
                work = Path(td)
                scratch = work/'scratch'
                scratch.mkdir()
                lib, dep = scratch/'core.rlib', scratch/'version.rlib'
                for src in (lib, dep):
                    for suffix in ('.rlib', '.rmeta'):
                        src.with_suffix(suffix).write_bytes(suffix.encode())
                native = target == chunk.check.TARGET
                client = work/('chunk_client' if native else 'chunk_client.o')
                executed = []

                def run(*args):
                    if args[0] == 'rustc':
                        self.assertIn('--emit=link' if native else '--emit=obj', args)
                        args[args.index('-o') + 1].write_bytes(b'compiled')
                    else:
                        executed.append(args[0].read_bytes())
                        if failed:
                            raise RuntimeError('client failed')
                    return b''

                with patch.object(chunk, 'run', run), patch('builtins.print'):
                    if failed:
                        with self.assertRaisesRegex(RuntimeError, 'client failed'):
                            chunk.retain(lib, dep, work, scratch, target)
                        self.assertFalse(client.exists() or (work/'lib').exists())
                    else:
                        archive = chunk.retain(lib, dep, work, scratch, target)
                        self.assertEqual(client.read_bytes(), b'compiled')
                        self.assertEqual(len(list(archive.parent.iterdir())), 4)
                self.assertEqual(executed, [b'compiled'] if native else [])

    def test_tail(self):
        code = instructions(BODY)
        end = 4 * len(code)
        obj = object.__new__(chunk.Object)
        obj.path, obj.symbols = 'probe.o', {'_probe_true': 0}
        obj.text = bytes(end) + bytes.fromhex('00000014')
        obj.reloc = [(end, 'ARM64_RELOC_BRANCH26', 'c1u')]
        with patch.object(chunk.arm, 'disassemble', return_value=code):
            obj.shim('true', 'c1u')
            with self.assertRaises(AssertionError):
                obj.shim('true', 'c1')
            with self.assertRaises(AssertionError):
                code.pop(0)
                obj.shim('true', 'c1u')
        obj.text = bytes(end) + bytes.fromhex('01000014')
        with self.assertRaisesRegex(AssertionError, 'zero addend'):
            obj.shim('true', 'c1u')
