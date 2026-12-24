"""Assembly-to-Lean row binding, the retained client and the Arm tail call."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from z3 import BitVecVal, simplify
from api import certificate, chunk_call as chunk
import prove_x86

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

    def test_one_block_arguments_in_place(self):
        # Darwin arm64, pinned Rust: `call_in_place::<_>(cv, block, counter, packed)` before its tail branch.
        body = '''mov x4, x3
mov x3, x2
mov x6, x1
mov x2, x0
mov x0, x1
mov w1, #0x1
mov x5, x2'''
        chunk.handoff_in_place(instructions(body))
        for old, new in [('mov w1, #0x1', 'mov w1, #0x2'), ('mov x5, x2', 'mov x5, x6'), ('mov x6, x1', 'mov x6, x2'),
                         ('mov x4, x3', 'mov w4, w3'), ('mov x3, x2', 'mov x3, x1'), ('mov x0, x1', 'mov x0, x2'),
                         ('mov w1, #0x1\n', '')]:
            with self.subTest(change=new), self.assertRaisesRegex(AssertionError, 'arguments differ'):
                chunk.handoff_in_place(instructions(body.replace(old, new)))
        # No load, store or stack adjustment is allowed on the way to the kernel.
        for extra in ('ldr x5, [sp]', 'str x0, [sp]', 'sub sp, sp, #16', 'ldr x4, [x0]'):
            with self.subTest(extra=extra), self.assertRaises((AssertionError, chunk.arm.Unproved)):
                chunk.handoff_in_place(instructions(body + '\n' + extra))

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

    def test_x86_program_is_indexed_by_prefix_not_total(self):
        row = hybrid.c1.PROGRAMS[2]
        case = ('image', 'sse41', 2, False, row)
        with patch.object(prove_x86, 'prove_chunk_root', return_value=(1423, row)) as proof:
            self.assertEqual(chunk.prove_x86(case), (('sse41', 2, False), 1423))
            proof.assert_called_once_with('image', 'sse41', 2, input_is_last=False)
            proof.return_value = 1423, hybrid.c1.PROGRAMS[3]
            with self.assertRaisesRegex(AssertionError, 'program'):
                chunk.prove_x86(case)
        for invalid in (-1, 16):
            with self.assertRaisesRegex(ValueError, 'prefix blocks'):
                prove_x86.prove_chunk_root(None, 'sse41', invalid)
        with self.assertRaisesRegex(ValueError, 'prefix'):
            prove_x86.prove_chunk_root(None, 'avx512', 1, input_is_last=True)

    def test_x86_code_must_be_contiguous_and_unrelocated(self):
        name = 'blake3_servil_avx512_chunk_root'
        for mac in (True, False):
            symbol = '_' + name if mac else name
            section = '__TEXT,__text' if mac else '.text.blake3_servil_asm'
            fmt = 'mach-o 64-bit x86-64' if mac else 'elf64-x86-64'
            dump = f'''kernel.o:\tfile format {fmt}

Disassembly of section {section}:

00000000000096c0 <{symbol}>:
   96c0: f3 0f 1e fa       \tendbr64
   96c4: 44 0f b6 d9       \tmovzx\tr11d, cl
   96c8: c3                \tret
   96c9: 90                \tnop'''
            image = chunk.x86_image(dump, name, mac)
            self.assertEqual(image.symbols, {name: 0x96c0})
            self.assertEqual(image.code, {0x96c0: ('endbr64', [], 0x96c4),
                                          0x96c4: ('movzx', ['r11d', 'cl'], 0x96c8),
                                          0x96c8: ('ret', [], 0x96c9)})
            self.assertEqual(bytes(image.text.values()), bytes.fromhex('f30f1efa440fb6d9c3'))
            for broken in (dump.replace(name, 'other'), dump.replace(section, '.data'),
                           dump.replace('96c4:', '96c6:'), dump.replace('f3 0f', 'f3'),
                           dump.replace('c3 ', 'c2 '), dump.replace('ret', 'nop'),
                           dump.replace('cl\n', 'cl\n   96c7: R_X86_64_PC32 x\n'),
                           dump.replace('ret\n', 'ret\n   96c8: X86_64_RELOC_BRANCH y\n'),
                           dump.replace('r11d, cl', 'r11d, byte ptr [rip]'), dump + '\n' + dump):
                with self.subTest(broken=broken), self.assertRaises(AssertionError):
                    chunk.x86_image(broken, name, mac)

    def test_x86_standalone_chunk_proof_does_not_read_linux_meminfo(self):
        import sys
        import workers
        with patch.object(sys, 'argv', ['prove_x86.py', '--workers', '1', 'chunk_root']), \
             patch.object(prove_x86, 'wide_workers', side_effect=AssertionError('unexpected wide case')), \
             patch.object(prove_x86, 'assemble'), patch.object(prove_x86.x86, 'symbols'), \
             patch.object(prove_x86.x86, 'image'), patch('builtins.print'), \
             patch.object(workers, 'each', lambda fn, cases, n: map(fn, cases)), \
             patch.object(prove_x86, 'prove_chunk_root', return_value=(95, 'row')) as prove:
            with self.assertRaises(SystemExit) as exit_code:
                prove_x86.main()
            self.assertEqual(exit_code.exception.code, 0)
            self.assertCountEqual([c.args[1:] for c in prove.call_args_list],
                                  [(isa, count) for isa in ('sse41', 'avx2', 'avx512') for count in range(16)])

    def test_x86_prover_executes_the_actual_archive_member(self):
        # No lookup in a second .so and no way to run off the end into padding.
        name = 'blake3_servil_sse41_chunk_root'
        image = hybrid.Image({name: 99}, {99: 0xc3}, {99: ('ret', [], 100)})
        with self.assertRaisesRegex(chunk.arm.Unproved, 'not exactly written'):
            prove_x86.prove_chunk_root(image, 'sse41', 0)
        image.code[99] = 'nop', [], 100
        with self.assertRaisesRegex(chunk.arm.Unproved, 'outside the code'):
            prove_x86.prove_chunk_root(image, 'sse41', 0)

    def test_chunk_proof_dependency_policy(self):
        paths = certificate.ARM_PATHS
        self.assertTrue(paths.keys() <= chunk.check.CLAIMS.keys())
        self.assertIn('ChunkKernel.calls_iff', paths['Serial.short'])
        self.assertIn('ChunkKernel.calls_iff', paths['HashAll.one_plain'])
        self.assertIn('ChunkProgram.checked', paths['ChunkKernel.agreement'])
        self.assertIn('ChunkKernel.agreement', paths['ChunkKernel.calls_iff'])

    def test_keep_only_the_client_that_passed(self):
        arm, linux = chunk.check.TARGET, 'x86_64-unknown-linux-gnu'
        for host, target, failed in [(arm, arm, False), (arm, arm, True), (linux, arm, False),
                                     (linux, linux, False), (linux, linux, True), (arm, linux, False)]:
            with self.subTest(host=host, target=target, failed=failed), TemporaryDirectory() as td:
                work = Path(td)
                scratch = work/'scratch'
                scratch.mkdir()
                lib, dep = scratch/'core.rlib', scratch/'version.rlib'
                for src in (lib, dep):
                    for suffix in ('.rlib', '.rmeta'):
                        src.with_suffix(suffix).write_bytes(suffix.encode())
                native = host == target
                client = work/('chunk_client' if native else 'chunk_client.o')
                executed = []

                def run(*args):
                    if args[0] == 'rustc':
                        self.assertIn('--emit=link' if native else '--emit=obj', args)
                        self.assertEqual(args[args.index('--target') + 1], target)
                        args[args.index('-o') + 1].write_bytes(b'compiled')
                    else:
                        executed.append(args[0].read_bytes())
                        if failed:
                            raise RuntimeError('client failed')
                    return b''

                with patch.object(chunk, 'run', run), patch('builtins.print'):
                    if failed:
                        with self.assertRaisesRegex(RuntimeError, 'client failed'):
                            chunk.retain(lib, dep, work, scratch, host, target)
                        self.assertFalse(client.exists() or (work/'lib').exists())
                    else:
                        archive = chunk.retain(lib, dep, work, scratch, host, target)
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

    def test_x86_call_shim_proof_and_faults(self):
        # Minimal ELF release call shim matching `probe_call_sse41`: checks bounds,
        # packs `flags | last_len << 8 | prefix_len << 16`, calls kernel, copies 32 bytes.
        valid = [
            ('push', ['rbx']),
            ('sub', ['rsp', '0x20']),
            ('cmp', ['rsi', '0xf']),
            ('ja', ['0x15']),
            ('cmp', ['r8b', '0x41']),
            ('jae', ['0x15']),
            ('mov', ['rax', 'rsi']),
            ('mov', ['rbx', 'qword ptr [rsp + 0x30]']),
            ('movzx', ['esi', 'r9b']),
            ('movzx', ['r8d', 'r8b']),
            ('shl', ['r8d', '0x8']),
            ('or', ['r8', 'rsi']),
            ('shl', ['rax', '0x10']),
            ('or', ['rax', 'r8']),
            ('mov', ['r8', 'rsp']),
            ('mov', ['rsi', 'rdx']),
            ('mov', ['rdx', 'rcx']),
            ('mov', ['rcx', 'rax']),
            ('call', ['qword ptr [rip]']),
            ('movups', ['xmm0', 'xmmword ptr [rsp]']),
            ('movups', ['xmm1', 'xmmword ptr [rsp + 0x10]']),
            ('movups', ['xmmword ptr [rbx + 0x10]', 'xmm1']),
            ('movups', ['xmmword ptr [rbx]', 'xmm0']),
            ('add', ['rsp', '0x20']),
            ('pop', ['rbx']),
            ('ret', []),
        ]
        panic_pc = 0x15
        code = {i: (op, ops, i + 1) for i, (op, ops) in enumerate(valid)}
        code[panic_pc] = ('call', ['qword ptr [rip]'], panic_pc + 1)
        # Shift normal instructions after panic_pc cleanly by placing panic at 0x20.
        code = {i: (op, [op_s.replace('0x15', '0x20') for op_s in ops], i + 1) for i, (op, ops) in enumerate(valid)}
        code[0x20] = ('call', ['qword ptr [rip]'], 0x21)
        call_pc = 18
        relocs = {
            call_pc: ('R_X86_64_GOTPCREL', 'blake3_servil_sse41_chunk_root-0x4'),
            0x20: ('R_X86_64_GOTPCREL', '_RNvNt_core9panicking9panic_fmt-0x4'),
        }
        chunk.prove_x86_call(0, code, relocs, 'blake3_servil_sse41_chunk_root', False)

        # Wrong kernel relocation must fail.
        with self.assertRaises(AssertionError):
            chunk.prove_x86_call(0, code, relocs, 'blake3_servil_avx512_chunk_root', False)
        # Wrong shift in packed argument must fail.
        bad = dict(code)
        bad[10] = ('shl', ['r8d', '0x7'], 11)
        with self.assertRaisesRegex(AssertionError, 'packed argument differs'):
            chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_sse41_chunk_root', False)
        # Leaking dirty upper bits of `r8` (`last_len`) into `packed` must fail.
        bad = dict(code)
        bad[9] = ('nop', [], 10)
        with self.assertRaisesRegex(AssertionError, 'packed argument differs'):
            chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_sse41_chunk_root', False)
        # Misaligned stack at `call` must fail.
        bad = dict(code)
        bad[1] = ('sub', ['rsp', '0x28'], 2)
        bad[7] = ('mov', ['rbx', 'qword ptr [rsp + 0x38]'], 8)
        bad[23] = ('add', ['rsp', '0x28'], 24)
        with self.assertRaisesRegex(AssertionError, 'misaligned stack'):
            chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_sse41_chunk_root', False)
        # Dropped bounds checks must fail.
        for idx, tag in ((3, 'prefix>=16'), (5, 'last_len>64')):
            bad = dict(code)
            bad[idx] = ('nop', [], idx + 1)
            with self.subTest(dropped=tag), self.assertRaisesRegex(AssertionError, tag):
                chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_sse41_chunk_root', False)
        # Corrupted output copy must fail.
        bad = dict(code)
        bad[21] = ('movups', ['xmmword ptr [rbx + 0x10]', 'xmm0'], 22)
        with self.assertRaisesRegex(AssertionError, 'output copy differs'):
            chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_sse41_chunk_root', False)

    def test_x86_pad_block_proof_and_faults(self):
        # Simple byte-loop implementation of pad_block (0..=64) to exercise prove_pad_block + faults.
        insns = [
            ('mov', ['rax', 'rdi']),             # 0: save dst
            ('pxor', ['xmm0', 'xmm0']),          # 1
            ('movdqu', ['xmmword ptr [rdi]', 'xmm0']),          # 2
            ('movdqu', ['xmmword ptr [rdi + 0x10]', 'xmm0']),   # 3
            ('movdqu', ['xmmword ptr [rdi + 0x20]', 'xmm0']),   # 4
            ('movdqu', ['xmmword ptr [rdi + 0x30]', 'xmm0']),   # 5
            ('xor', ['ecx', 'ecx']),             # 6: i = 0
            ('cmp', ['rcx', 'rdx']),             # 7: loop head
            ('jae', ['0xd']),                    # 8: done
            ('movzx', ['r8d', 'byte ptr [rsi + rcx]']),         # 9
            ('mov', ['byte ptr [rdi + rcx]', 'r8b']),           # 10
            ('inc', ['rcx']),                    # 11
            ('jmp', ['0x7']),                    # 12
            ('ret', []),                         # 13 (0xd)
        ]
        code = {i: (op, ops, i + 1) for i, (op, ops) in enumerate(insns)}
        chunk.prove_pad_block(0, code, {})
        # Unexpected relocation rejected.
        with self.assertRaisesRegex(AssertionError, 'no relocations'):
            chunk.prove_pad_block(0, code, {0: ('R_X86_64_PC32', 'foo')})
        # Missing final zero store rejected.
        bad = dict(code)
        bad[5] = ('nop', [], 6)
        with self.assertRaisesRegex(AssertionError, 'not completely written'):
            chunk.prove_pad_block(0, bad, {})
        # Wrong return pointer rejected.
        bad = dict(code)
        bad[0] = ('mov', ['rax', 'rsi'], 1)
        with self.assertRaisesRegex(AssertionError, 'wrong return pointer'):
            chunk.prove_pad_block(0, bad, {})
        # Clobbered callee-saved register rejected.
        bad = dict(code)
        bad[1] = ('xor', ['ebx', 'ebx'], 2)
        with self.assertRaisesRegex(AssertionError, 'callee-saved clobbered'):
            chunk.prove_pad_block(0, bad, {})
        # 1-byte source overread rejected.
        bad = dict(code)
        bad[9] = ('movzx', ['r8d', 'byte ptr [rsi + rcx + 0x1]'], 10)
        with self.assertRaises(chunk.arm.Unproved):
            chunk.prove_pad_block(0, bad, {})

    def test_x86_compress_shim_must_be_the_kernels_tail_call(self):
        name = 'blake3_servil_compress_in_place_sse41'
        elf = {0: ('jmp', ['qword ptr [rip]'], 6)}
        got = {0: ('R_X86_64_GOTPCREL', name + '-0x4')}
        chunk.prove_x86_forward(0, elf, got, name, False)
        chunk.prove_x86_forward(0, {0: ('jmp', ['0x5 <probe_compress_sse41+0x5>'], 5)},
                                {0: ('R_X86_64_PLT32', name + '-0x4')}, name, False)
        # Darwin keeps a frame pointer: the frame is opened and closed before the jump.
        frame = {0: ('push', ['rbp'], 1), 1: ('mov', ['rbp', 'rsp'], 4), 4: ('pop', ['rbp'], 5),
                 5: ('jmp', ['0xa <_probe_compress_sse41+0xa>'], 10), 10: ('nop', ['word ptr [rax + rax]'], 16)}
        branch = {5: ('X86_64_RELOC_BRANCH', '_' + name)}
        chunk.prove_x86_forward(0, frame, branch, name, True)
        chunk.prove_x86_forward(0, {0: ('jmp', ['qword ptr [rip]'], 6)},
                                {0: ('X86_64_RELOC_GOT', '_' + name + '@GOTPCREL')}, name, True)

        def edited(at, instruction):
            return {**frame, at: (*instruction, frame[at][2])}
        for code, relocs, mac in (
                # An argument or callee-saved register, or the stack, changed before the jump.
                ({0: ('xor', ['edx', 'edx'], 2), 2: ('jmp', ['qword ptr [rip]'], 8)}, {2: got[0]}, False),
                ({0: ('mov', ['r8d', 'r8d'], 3), 3: ('jmp', ['qword ptr [rip]'], 9)}, {3: got[0]}, False),
                ({0: ('mov', ['rcx', 'rdx'], 3), 3: ('jmp', ['qword ptr [rip]'], 9)}, {3: got[0]}, False),
                ({0: ('mov', ['rdi', 'rsi'], 3), 3: ('jmp', ['qword ptr [rip]'], 9)}, {3: got[0]}, False),
                (edited(4, ('pop', ['rbx'])), branch, True),      # rbp left pointing at the frame
                (edited(4, ('mov', ['rax', 'rsp'])), branch, True),  # the frame is still on the stack
                (edited(1, ('mov', ['rbx', 'rsp'])), branch, True),
                ({0: ('call', ['qword ptr [rip]'], 6)}, got, False),
                (elf, {0: ('R_X86_64_GOTPCREL', name.replace('sse41', 'avx512') + '-0x4')}, False),
                (elf, {0: ('R_X86_64_GOTPCREL', name)}, False),
                (elf, got, True), (frame, {5: ('X86_64_RELOC_BRANCH', name)}, True),
                ({0: ('ret', [], 1)}, {}, False),
                ({0: ('jmp', ['rax'], 2)}, got, False),
                ({0: ('jmp', ['qword ptr [rdi]'], 2)}, got, False)):
            with self.subTest(code=code, relocs=relocs, mac=mac), self.assertRaises((AssertionError, chunk.arm.Unproved, KeyError)):
                chunk.prove_x86_forward(0, code, relocs, name, mac)

    def test_x86_compress_image_takes_only_relocated_constants(self):
        name = 'blake3_servil_compress_in_place_sse41'
        constants = bytes(range(0x40, 0x80))
        rows = ''.join(f' {i:04x} ' + ' '.join(constants[j:j+4].hex() for j in range(i, i + 16, 4)) + '  ................\n'
                       for i in range(0, 64, 16))

        def tool(elf, sections, dump):
            def run(*cmd, **kw):
                if '-h' in cmd:
                    return sections.encode()
                if '-s' in cmd:
                    return (rows if elf else rows.replace(' 00', ' 71d')).encode()
                return dump.encode()
            return run

        elf = f'''kernel.o:\tfile format elf64-x86-64

Disassembly of section .text.blake3_servil_asm:

00000000000025c0 <{name}>:
    25c0: 0f 10 07                     \tmovups\txmm0, xmmword ptr [rdi]
    25c3: 0f 28 15 00 00 00 00         \tmovaps\txmm2, xmmword ptr [rip] # 0x25ca <{name}+0xa>
\t\t00000000000025c6:  R_X86_64_PC32\t.rodata+0x1c
    25ca: c3                           \tret
    25cb: 90                           \tnop'''
        sections = '''Sections:
Idx Name    Size     VMA              Type
  0 .text.blake3_servil_asm 00000100 0000000000000000 TEXT
  1 .rodata 00000040 0000000000000000 DATA
  2 .rodata.cst8 00000018 0000000000000000 DATA
'''
        with patch.object(chunk, 'run', tool(True, sections, elf)):
            image = chunk.x86_compress_image(Path('tools'), 'kernel.o', name, False)
        where = chunk.RODATA + 0x20
        self.assertEqual(image.symbols, {name: 0x25c0})
        self.assertEqual(image.code, {0x25c0: ('movups', ['xmm0', 'xmmword ptr [rdi]'], 0x25c3),
                                      0x25c3: ('movaps', ['xmm2', f'xmmword ptr [abs {where:#x}]'], 0x25ca),
                                      0x25ca: ('ret', [], 0x25cb)})
        self.assertEqual(sorted(a for a in image.text if a >= chunk.RODATA), list(range(where, where + 16)))
        self.assertEqual(bytes(image.text[where + i] for i in range(16)), constants[0x20:0x30])
        for broken, table in (
                (elf.replace('\t\t00000000000025c6:  R_X86_64_PC32\t.rodata+0x1c\n', ''), sections),
                (elf.replace('.rodata+0x1c', '.rodata.cst8+0x1c'), sections),
                (elf.replace('.rodata+0x1c', 'other_symbol-0x4'), sections),
                (elf.replace('R_X86_64_PC32', 'R_X86_64_GOTPCREL'), sections),
                (elf.replace('00000000000025c6:', '00000000000025c5:'), sections),
                (elf.replace('.rodata+0x1c', '.rodata+0x2d'), sections),       # sixteen bytes would run past the section
                (elf.replace('[rip]', '[rip + 0x10]'), sections),
                (elf.replace('ptr [rdi]', 'ptr [rip]'), sections),             # a second, unrelocated rip operand
                (elf.replace('\tret', '\tnop'), sections),
                (elf.replace('    25cb: 90                           \tnop', '    25cb: 0f 0b                        \tud2'), sections),
                (elf, sections.replace('.rodata.cst8', '.rodata')),            # two sections of that name
                (elf, sections.replace('1 .rodata 00000040 0000000000000000 DATA', '1 .rodata 00000040 0000000000000000 TEXT'))):
            with self.subTest(broken=broken[-160:], table=table[-60:]), self.assertRaises((AssertionError, ValueError, KeyError)):
                with patch.object(chunk, 'run', tool(True, table, broken)):
                    chunk.x86_compress_image(Path('tools'), 'kernel.o', name, False)

        mac = f'''kernel.o:\tfile format mach-o 64-bit x86-64

Disassembly of section __TEXT,__text:

00000000000025c0 <_{name}>:
    25c0: 0f 10 07                     \tmovups\txmm0, xmmword ptr [rdi]
    25c3: 0f 28 15 46 f7 06 00         \tmovaps\txmm2, xmmword ptr [rip + 0x6f746] ## 0x71d10 <_x>
\t\t00000000000025c6:  X86_64_RELOC_SIGNED\t__static_data
    25ca: c3                           \tret'''
        table = '''Sections:
Idx Name    Size     VMA              Type
  0 __text 00071ce4 0000000000000000 TEXT
  1 __static_data 00000040 0000000000071d00 DATA
'''
        with patch.object(chunk, 'run', tool(False, table, mac)):
            image = chunk.x86_compress_image(Path('tools'), 'kernel.o', name, True)
        self.assertEqual(image.code[0x25c3], ('movaps', ['xmm2', 'xmmword ptr [abs 0x71d10]'], 0x25ca))
        self.assertEqual(bytes(image.text[0x71d10 + i] for i in range(16)), constants[0x10:0x20])
        for broken in (mac.replace('X86_64_RELOC_SIGNED\t__static_data', 'X86_64_RELOC_SIGNED\t__const'),
                       mac.replace('X86_64_RELOC_SIGNED', 'X86_64_RELOC_GOT_LOAD'),
                       mac.replace('[rip + 0x6f746]', '[rip + 0x6f770]'), mac.replace('[rip + 0x6f746]', '[rip - 0x10]')):
            with self.subTest(broken=broken[-120:]), self.assertRaises((AssertionError, KeyError)):
                with patch.object(chunk, 'run', tool(False, table, broken)):
                    chunk.x86_compress_image(Path('tools'), 'kernel.o', name, True)

    def test_arm_branching_b1_shim_and_faults(self):
        # Exact release shape of `hash_chunk_with::<false>` dispatching to b1_32 / b1 / c1.
        asm = '''mov x8, x5
mov x9, x2
ldr x5, [sp, #0x8]
ldrb w10, [sp]
cmp w10, #0xa
ccmp w7, #0x1, #0x0, eq
ccmp x8, #0x0, #0x0, eq
ccmp x1, #0x1, #0x0, eq
b.ne 0x40
cmp w3, #0x20
b.ne 0x6c
mov w2, w6
mov x0, x9
mov x1, x4
mov x3, x5
b 0x3c
mov w11, w6
mov w12, w7
orr x11, x11, x12, lsl #8
orr x10, x11, x10, lsl #16
mov w11, w3
orr x10, x10, x11, lsl #24
mov x2, x4
mov x3, x8
mov x4, x10
mov x6, x9
b 0x68
mov w2, w3
mov w3, w6
mov x0, x9
mov x1, x4
mov x4, x5'''
        code = instructions(asm)
        targets = {0x3c: '_blake3_servil_hybrid_b1_32', 0x68: '_blake3_servil_hybrid_c1', 0x80: '_blake3_servil_hybrid_b1'}
        chunk.handoff(code, kernel='_blake3_servil_hybrid_c1', tail_targets=targets)
        # Dropping the `n == 32` check routes non-32-byte inputs into b1_32 and must fail.
        bad = dict(code)
        bad[0x28] = ('b.ne', ['0x30'])
        with self.assertRaises(AssertionError):
            chunk.handoff(bad, kernel='_blake3_servil_hybrid_c1', tail_targets=targets)
        # Dropping `blocks == 1` routes multi-block chunks into the b1 branch and must fail.
        bad = dict(code)
        bad[0x1c] = ('ccmp', ['x1', '#0x1', '#0x4', 'eq'])
        with self.assertRaises((AssertionError, chunk.arm.Unproved, chunk.arm.Undecided)):
            chunk.handoff(bad, kernel='_blake3_servil_hybrid_c1', tail_targets=targets)
        # Passing dirty upper bits of flags into b1_32 (`mov x2, x6` instead of `mov w2, w6`) must fail.
        bad = dict(code)
        bad[0x2c] = ('mov', ['x2', 'x6'])
        with self.assertRaisesRegex(AssertionError, 'arguments differ'):
            chunk.handoff(bad, kernel='_blake3_servil_hybrid_c1', tail_targets=targets)
        # Swapping `last_len` and `flags` on b1 must fail.
        bad = dict(code)
        bad[0x6c] = ('mov', ['w2', 'w6'])
        with self.assertRaisesRegex(AssertionError, 'arguments differ'):
            chunk.handoff(bad, kernel='_blake3_servil_hybrid_c1', tail_targets=targets)

    def test_x86_branching_root32_shim_and_faults(self):
        # Release `probe_call_avx2` shape: dispatches `(plen==0, llen==32)` to `root32` and all else to `chunk_root`.
        # Layout (pc 0..39): root32 arm 14..20, chunk_root arm 21..31, epilogue 32..38, panic 39.
        insns = [
            ('push', ['rbx']),                         # 0
            ('sub', ['rsp', '0x20']),                  # 1
            ('cmp', ['rsi', '0xf']),                   # 2
            ('ja', ['0x27']),                          # 3 -> 39
            ('cmp', ['r8b', '0x41']),                  # 4
            ('jae', ['0x27']),                         # 5 -> 39
            ('mov', ['rbx', 'qword ptr [rsp + 0x30]']),# 6
            ('test', ['rsi', 'rsi']),                  # 7
            ('sete', ['r10b']),                        # 8
            ('cmp', ['r8b', '0x20']),                  # 9
            ('sete', ['r11b']),                        # 10
            ('movzx', ['eax', 'r9b']),                 # 11
            ('test', ['r10b', 'r11b']),                # 12
            ('je', ['0x15']),                          # 13 -> 21
            ('mov', ['r8', 'rsp']),                    # 14
            ('mov', ['rdi', 'rcx']),                   # 15
            ('mov', ['rsi', 'rdx']),                   # 16
            ('xor', ['edx', 'edx']),                   # 17
            ('mov', ['rcx', 'rax']),                   # 18
            ('call', ['qword ptr [rip]']),             # 19 -> root32
            ('jmp', ['0x20']),                         # 20 -> 32
            ('movzx', ['r8d', 'r8b']),                 # 21
            ('shl', ['r8d', '0x8']),                   # 22
            ('shl', ['rsi', '0x10']),                  # 23
            ('or', ['rsi', 'r8']),                     # 24
            ('or', ['rsi', 'rax']),                    # 25
            ('mov', ['r8', 'rsp']),                    # 26
            ('mov', ['rax', 'rsi']),                   # 27
            ('mov', ['rsi', 'rdx']),                   # 28
            ('mov', ['rdx', 'rcx']),                   # 29
            ('mov', ['rcx', 'rax']),                   # 30
            ('call', ['qword ptr [rip]']),             # 31 -> chunk_root
            ('movups', ['xmm0', 'xmmword ptr [rsp]']), # 32
            ('movups', ['xmm1', 'xmmword ptr [rsp + 0x10]']), # 33
            ('movups', ['xmmword ptr [rbx + 0x10]', 'xmm1']), # 34
            ('movups', ['xmmword ptr [rbx]', 'xmm0']), # 35
            ('add', ['rsp', '0x20']),                  # 36
            ('pop', ['rbx']),                          # 37
            ('ret', []),                               # 38
            ('call', ['qword ptr [rip]']),             # 39 -> panic_fmt
        ]
        code = {i: (op, ops, i + 1) for i, (op, ops) in enumerate(insns)}
        relocs = {
            19: ('R_X86_64_GOTPCREL', 'blake3_servil_avx2_root32-0x4'),
            31: ('R_X86_64_GOTPCREL', 'blake3_servil_avx2_chunk_root-0x4'),
            39: ('R_X86_64_GOTPCREL', '_RNvNt_core9panicking9panic_fmt-0x4'),
        }
        chunk.prove_x86_call(0, code, relocs, 'blake3_servil_avx2_chunk_root', False)
        # Wrong ISA root32 relocation must fail.
        bad_rel = dict(relocs)
        bad_rel[19] = ('R_X86_64_GOTPCREL', 'blake3_servil_sse41_root32-0x4')
        with self.assertRaises(AssertionError):
            chunk.prove_x86_call(0, code, bad_rel, 'blake3_servil_avx2_chunk_root', False)
        # Routing non-32-byte inputs into root32 must fail.
        bad = dict(code)
        bad[13] = ('nop', [], 14)
        with self.assertRaises(AssertionError):
            chunk.prove_x86_call(0, code=bad, relocs=relocs, kernel_name='blake3_servil_avx2_chunk_root', mac=False)
        # Passing dirty upper bits of `r9` (`flags`) into root32 must fail.
        bad = dict(code)
        bad[18] = ('mov', ['rcx', 'r9'], 19)
        with self.assertRaisesRegex(AssertionError, 'root32 flags'):
            chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_avx2_chunk_root', False)
        # Swapping `last` and `key` on root32 must fail.
        bad = dict(code)
        bad[15] = ('mov', ['rdi', 'rdx'], 16)
        with self.assertRaisesRegex(AssertionError, 'root32 input'):
            chunk.prove_x86_call(0, bad, relocs, 'blake3_servil_avx2_chunk_root', False)
        # Verify worker wrappers for b1 / b1_32 / root32 check program binding.
        row0 = hybrid.c1.PROGRAMS[0]
        with patch.object(hybrid, 'prove_b1', return_value=(800, row0)) as pb1:
            self.assertEqual(chunk.prove(('img', '_b1', '_b1_end', 1, 'b1', row0)), (('_b1', 1, 'b1'), 800))
            pb1.assert_called_once_with('img', is_32b=False, entry='_b1', end='_b1_end')
        with patch.object(prove_x86, 'prove_root32', return_value=(326, row0)) as pr32:
            self.assertEqual(chunk.prove_x86(('img', 'avx512', 0, 'root32', row0)), (('avx512', 0, 'root32'), 326))
            pr32.assert_called_once_with('img', 'avx512')
