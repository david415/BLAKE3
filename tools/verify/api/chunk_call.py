"""Check release kernels and shims against the programs from the corresponding Lean run.

Read the instructions from the unchanged crate's archive. Expose private
inline shims in a separate `-Ccodegen-units=1` build for the ABI proofs:
on Arm64 Darwin both `hash_chunk_with` shims; on x86-64 Linux and Darwin
`pad_block` (all 65 lengths 0..=64), all three `Platform` `call` shims and
the two `compress_in_place` shims. On x86-64 also prove the SSE4.1 and
AVX-512 one-block compression kernels as found in the archive.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('chunk proof requires assertions')

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import check
import aarch64 as arm
import prove_hybrid as hybrid
import workers
from z3 import BitVec, BitVecVal, Concat, Extract, Or, Solver, UGE, UGT, ULE, ULT, ZeroExt, unsat

PROBE = '''
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_CHOICE(input: *const u8, blocks: usize, last: &[u8; BLOCK_LEN],
    n: u8, key: &CVWords, counter: u64, flags: u8, start: u8, end: u8, out: &mut [u8; OUT_LEN]) {
    // Sound: the probe caller supplies the same extents as hash_chunk_with.
    unsafe { hash_chunk_with::<CHOICE>(input, blocks, last, n, key, counter, flags, start, end, out) }
}
'''

# The one-block shim: the Lean `Runtime.kernel` slot behind C1 and C1u.
PROBE_IN_PLACE = '''
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_in_place_CHOICE(cv: &mut CVWords, block: &[u8; BLOCK_LEN], counter: u64, packed: u64) {
    call_in_place::<CHOICE>(cv, block, counter, packed)
}
'''

X86_PROBE = '''
#[unsafe(no_mangle)]
pub unsafe extern "sysv64" fn probe_pad_block(
    dst: &mut [MaybeUninit<u8>; BLOCK_LEN],
    src: *const u8,
    len: usize,
) -> *const u8 {
    // Sound: the probe caller supplies `len` readable bytes at `src`.
    pad_block(dst, unsafe { core::slice::from_raw_parts(src, len) }).as_ptr()
}

#[unsafe(no_mangle)]
pub unsafe extern "sysv64" fn probe_call_sse41(
    prefix: *const [u8; BLOCK_LEN], prefix_len: usize, key: &CVWords,
    last: &[u8; BLOCK_LEN], last_len: u8, flags: u8, out: &mut [u8; OUT_LEN],
) {
    // Sound: the probe caller supplies `prefix_len` blocks at `prefix`.
    *out = call(Platform::SSE41, unsafe { core::slice::from_raw_parts(prefix, prefix_len) }, key, last, last_len, flags);
}

#[unsafe(no_mangle)]
pub unsafe extern "sysv64" fn probe_call_avx2(
    prefix: *const [u8; BLOCK_LEN], prefix_len: usize, key: &CVWords,
    last: &[u8; BLOCK_LEN], last_len: u8, flags: u8, out: &mut [u8; OUT_LEN],
) {
    // Sound: the probe caller supplies `prefix_len` blocks at `prefix`.
    *out = call(Platform::AVX2, unsafe { core::slice::from_raw_parts(prefix, prefix_len) }, key, last, last_len, flags);
}

#[unsafe(no_mangle)]
pub unsafe extern "sysv64" fn probe_call_avx512(
    prefix: *const [u8; BLOCK_LEN], prefix_len: usize, key: &CVWords,
    last: &[u8; BLOCK_LEN], last_len: u8, flags: u8, out: &mut [u8; OUT_LEN],
) {
    // Sound: the probe caller supplies `prefix_len` blocks at `prefix`.
    *out = call(Platform::AVX512, unsafe { core::slice::from_raw_parts(prefix, prefix_len) }, key, last, last_len, flags);
}

#[unsafe(no_mangle)]
pub unsafe extern "sysv64" fn probe_compress_sse41(
    cv: &mut CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8,
) {
    // Sound: the probe is disassembled, never run; a caller would supply an SSE4.1 CPU.
    unsafe { crate::sse41::compress_in_place(cv, block, block_len, counter, flags) }
}

#[unsafe(no_mangle)]
pub unsafe extern "sysv64" fn probe_compress_avx512(
    cv: &mut CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8,
) {
    // Sound: the probe is disassembled, never run; a caller would supply an AVX-512 CPU.
    unsafe { crate::avx512::compress_in_place(cv, block, block_len, counter, flags) }
}
'''
COMPRESS = {isa: f'blake3_servil_compress_in_place_{isa}' for isa in ('sse41', 'avx512')}
# Where the image places an ELF object's `.rodata`. A Mach-O object already has one address space.
RODATA = 0x10000000


def handoff(code, kernel=None, tail_targets=None):
    """Prove every execution path of `hash_chunk_with` reaches a valid proved
    kernel tail-branch with the exact ABI arguments, independently of data:
    - straight-line `c1`/`c1u` fixture (`tail_targets is None`), or
    - branching dispatch across `b1_32`, `b1`, and `c1`/`c1u` partitioned into
      six exhaustive disjoint guards covering 100% of all 10-argument inputs.

    Darwin extends a byte argument to 32 bits in a register. Keep the high
    32 bits arbitrary. The last two arguments are at sp and sp+8. No read
    from stack padding or from any caller buffer is licensed here.
    """
    args = [BitVec(f'arg{i}', 64) for i in range(10)]
    src, blocks, last, n, key, counter, flags, start, end, out = args

    def byte(x):
        return Extract(7, 0, x)

    want_c1 = hybrid.c1_args(src, blocks, last, byte(n), key, counter, byte(flags), byte(start), byte(end), out)
    want_b1 = [last, key, ZeroExt(56, byte(n)), ZeroExt(56, byte(flags)), out]
    want_b1_32 = [last, key, ZeroExt(56, byte(flags)), out]

    if tail_targets is None:
        stack = arm.Region('args', 16, True, None)
        m = arm.Machine(code, {'args': stack})
        m.x = dict(enumerate(args[:8]))
        for i in (3, 6, 7):
            m.x[i] = Concat(Extract(63, 32, args[i]), ZeroExt(24, byte(args[i])))
        sp = m.x['sp'] = arm.Ptr('args', 0)
        m.store(sp, byte(end), 1)
        m.store(sp + 8, out, 8)
        stack.writable = False
        for pc in sorted(code):
            op, operands = code[pc]
            assert op in ('mov', 'ldr', 'ldrb', 'orr', 'lsl', 'bfi', 'ubfiz'), (pc, op)
            assert re.fullmatch('[wx]([0-9]|1[0-7])', operands[0]), operands
            assert arm.step(m, pc, op, operands) is None and m.x['sp'] is sp
        solver = Solver()
        solver.set(timeout=5000)
        solver.add(Or(*(m.x[i] != v for i, v in enumerate(want_c1))))
        assert solver.check() == unsat, 'chunk arguments differ'
        return

    b1_name, b1_32_name = '_blake3_servil_hybrid_b1', '_blake3_servil_hybrid_b1_32'
    # Six mutually disjoint cases whose union is 100% of all (end, start, counter, blocks, n) tuples.
    n8, s8, e8 = byte(n), byte(start), byte(end)
    cases = [
        ('b1_32', [e8 == 10, s8 == 1, counter == 0, blocks == 1, n8 == 32], {b1_32_name, b1_name, kernel}),
        ('b1', [e8 == 10, s8 == 1, counter == 0, blocks == 1, n8 != 32], {b1_name, kernel}),
        ('c1_end', [e8 != 10], {kernel}),
        ('c1_start', [e8 == 10, s8 != 1], {kernel}),
        ('c1_counter', [e8 == 10, s8 == 1, counter != 0], {kernel}),
        ('c1_blocks', [e8 == 10, s8 == 1, counter == 0, blocks != 1], {kernel}),
    ]
    entry_pc = min(code)
    allowed_ops = ('mov', 'ldr', 'ldrb', 'orr', 'lsl', 'bfi', 'ubfiz', 'cmp', 'ccmp', 'tst', 'cbz', 'cbnz')
    for tag, conds, allowed_targets in cases:
        stack = arm.Region('args', 16, True, None)
        m = arm.Machine(code, {'args': stack})
        m.lengths.update({'arg1', 'arg3', 'arg5', 'arg7', 'arg8'})
        m.assumptions.extend(conds)
        m.x = dict(enumerate(args[:8]))
        for i in (3, 6, 7):
            m.x[i] = Concat(Extract(63, 32, args[i]), ZeroExt(24, byte(args[i])))
        sp = m.x['sp'] = arm.Ptr('args', 0)
        m.store(sp, byte(end), 1)
        m.store(sp + 8, out, 8)
        stack.writable = False
        pc, target = entry_pc, None
        for _ in range(128):
            if pc in tail_targets:
                target = tail_targets[pc]
                break
            op, operands = code[pc]
            assert op in allowed_ops or op.startswith('b.'), (tag, pc, op)
            if not (op.startswith('b.') or op in ('cmp', 'ccmp', 'tst', 'cbz', 'cbnz')):
                assert re.fullmatch('[wx]([0-9]|1[0-7])', operands[0]), (tag, operands)
            nxt = arm.step(m, pc, op, operands)
            assert m.x['sp'] is sp, (tag, 'sp changed')
            pc = pc + 4 if nxt is None else nxt
        assert target in allowed_targets, (tag, target, allowed_targets)
        want = want_b1_32 if target == b1_32_name else want_b1 if target == b1_name else want_c1
        solver = Solver()
        solver.set(timeout=5000)
        solver.add(*conds, Or(*(m.x[i] != v for i, v in enumerate(want))))
        assert solver.check() == unsat, f'chunk arguments differ on {tag} -> {target}'


def handoff_in_place(code):
    """`call_in_place(cv, block, counter, packed)` must enter the kernel with
    one block: the block as both input and last, the chaining value as both
    key and output, and the counter and packed word untouched. No memory is
    read or written on the way."""
    cv, block, counter, packed = (BitVec(n, 64) for n in ('cv', 'block', 'counter', 'packed'))
    want = [block, BitVecVal(1, 64), cv, counter, packed, cv, block]
    stack = arm.Region('args', 16, False, None)
    m = arm.Machine(code, {'args': stack})
    m.x = dict(enumerate([cv, block, counter, packed] + [BitVec(f'other{i}', 64) for i in range(4, 8)]))
    sp = m.x['sp'] = arm.Ptr('args', 0)
    for pc in sorted(code):
        op, operands = code[pc]
        assert op in ('mov', 'orr'), (pc, op)
        assert re.fullmatch('[wx]([0-9]|1[0-7])', operands[0]), operands
        assert arm.step(m, pc, op, operands) is None and m.x['sp'] is sp
    solver = Solver()
    solver.set(timeout=5000)
    solver.add(Or(*(m.x[i] != v for i, v in enumerate(want))))
    assert solver.check() == unsat, 'one-block arguments differ'


def run(*cmd, **kw):
    return subprocess.check_output(cmd, timeout=120, **kw)


class Object:
    def __init__(self, tools, path):
        self.path = path
        names = run(tools/'llvm-nm', '--defined-only', path).decode().splitlines()
        self.symbols = {n: int(pc, 16) for pc, kind, n in (line.split() for line in names) if kind == 'T'}
        dump = run(tools/'llvm-objdump', '-r', '-j', '__text', path).decode()
        header, rows = dump.split('RELOCATION RECORDS FOR [__text]:\n')
        assert 'file format mach-o arm64' in header
        self.reloc = []
        for line in rows.strip().splitlines()[1:]:
            pc, kind, target = line.split(maxsplit=2)
            self.reloc.append((int(pc, 16), kind, target))
        text = path.with_suffix('.text')
        run(tools/'llvm-objcopy', '--dump-section', f'__TEXT,__text={text}', path, text.with_suffix('.copy'))
        self.text = text.read_bytes()

    def shim(self, choice, kernel, arguments=None):
        start = self.symbols['_probe_' + choice]
        if arguments is not None:
            pc = min(pc for pc, _, _ in self.reloc if pc >= start)
            assert [(kind, dest) for p, kind, dest in self.reloc if p == pc] == [('ARM64_RELOC_BRANCH26', kernel)], kernel
            assert self.text[pc:pc+4] == bytes.fromhex('00000014'), 'tail branch with zero addend required'
            code = arm.disassemble(self.path, start, pc, llvm=True)
            assert set(code) == set(range(start, pc, 4))
            arguments(code)
            return
        next_syms = [pc for pc in self.symbols.values() if pc > start]
        sym_end = min(next_syms) if next_syms else len(self.text)
        rels = [(p, kind, dest) for p, kind, dest in self.reloc if start <= p < sym_end]
        assert rels, kernel
        last_rel = max(p for p, _, _ in rels)
        tail_targets = {}
        for p, kind, dest in rels:
            assert kind == 'ARM64_RELOC_BRANCH26', (p, kind, dest)
            assert p not in tail_targets, ('multiple relocs at same pc', p)
            assert self.text[p:p+4] == bytes.fromhex('00000014'), 'tail branch with zero addend required'
            tail_targets[p] = dest
        assert kernel in tail_targets.values(), (kernel, tail_targets)
        code = arm.disassemble(self.path, start, last_rel, llvm=True)
        # Allow tail-branch slots inside [start, last_rel) too; require contiguous 4-byte coverage up to last_rel.
        assert set(code) == set(range(start, last_rel, 4))
        handoff(code, kernel=kernel, tail_targets=tail_targets)

    def kernel(self, name, stop):
        start, end = self.symbols[name], self.symbols[stop]
        assert 0 <= start < end <= len(self.text)
        assert not any(start <= pc < end for pc, _, _ in self.reloc)
        text = dict(enumerate(self.text[start:end], start))
        return hybrid.Image({name: start, stop: end}, text, arm.disassemble(self.path, start, end, llvm=True))


def prove(case):
    image, name, stop, count, same, expected = case
    if same in ('b1', 'b1_32'):
        steps, program = hybrid.prove_b1(image, is_32b=(same == 'b1_32'), entry=name, end=stop)
        assert program == expected, (name, 'wrong B1 program')
        return (name, count, same), steps
    # 'in place': one block that is input and last, written over the key (C1, C1u).
    steps, program = hybrid.prove_c1(image, count, same == 'in place', name, stop, input_is_last=bool(same))
    assert program == expected, (name, count, 'wrong C1 program')
    return (name, count, same), steps


def build(source, folder, tools, target, entries):
    env = dict(os.environ, CARGO_TARGET_DIR=str(folder/'cargo'), CARGO_INCREMENTAL='0')
    opts = ['--lib', '--target', target, '--offline', '--locked', '--release']
    result = run('cargo', 'build', *opts, '--message-format=json', cwd=source, env=env)
    artifacts = [(rec['target']['name'], Path(f)) for row in result.splitlines()
                 if (rec := json.loads(row))['reason'] == 'compiler-artifact'
                 for f in rec['filenames'] if f.endswith('.rlib')]
    lib, = [p for name, p in artifacts if name == 'blake3_servil_core']
    dep, = [p for name, p in artifacts if name == 'blake3_servil_version']
    names = run(tools/'llvm-nm', '-A', '--defined-only', lib).decode().splitlines()
    def owner(name):
        member, = [line.removeprefix(str(lib)+':').split(':')[0] for line in names if line.endswith(' T ' + name)]
        return member
    member, = {owner(name) for name in entries}
    obj = folder/'kernel.o'
    obj.write_bytes(run(tools/'llvm-ar', 'p', lib, member))
    return lib, dep, obj


def arm_shims(source, folder, tools):
    copy = folder/'probe'
    shutil.copytree(source, copy, symlinks=True)
    with (copy/'src/ffi_neon_hybrid.rs').open('a') as fh:
        for choice in ('false', 'true'):
            fh.write(PROBE.replace('CHOICE', choice))
            fh.write(PROBE_IN_PLACE.replace('CHOICE', choice))
    run('cargo', 'rustc', '--lib', '--target', check.TARGET, '--offline', '--locked', '--release',
        '--', '--emit=obj', '-Ccodegen-units=1', cwd=copy,
        env=dict(os.environ, CARGO_TARGET_DIR=str(folder/'probe-build'), CARGO_INCREMENTAL='0'))
    shim, = (folder/'probe-build').rglob('blake3_servil_core-*.o')
    return Object(tools, shim)


def retain(lib, dep, work, folder, host, target):
    # Pinned Cargo splits the metadata out of both archives. Pass both
    # core files explicitly; rustc finds the version pair by its stem.
    dest = folder/'lib'
    dest.mkdir()
    core = dest/'libblake3_servil_core.rlib'
    for src, archive in ((lib, core), (dep, dest/dep.name)):
        for suffix in ('.rlib', '.rmeta'):
            src.with_suffix(suffix).rename(archive.with_suffix(suffix))
    native = host == target
    client = folder/('chunk_client' if native else 'chunk_client.o')
    run('rustc', '--edition=2024', '-O', '--target', target, '-L', f'dependency={dest}',
        '--extern', f'blake3_servil_core={core}', '--extern', f'blake3_servil_core={core.with_suffix(".rmeta")}',
        '--emit=link' if native else '--emit=obj', '-o', client, work/'source'/check.API/'chunk_client.rs')
    if native:
        print(run(client).decode(), end='')
    else:
        print(f'Cross-compiled the client; linking and running require {target}.')
    dest.rename(work/'lib')
    client.rename(work/client.name)
    return work/'lib'/core.name


def x86_image(dump, name, mac):
    """One symbol from llvm-objdump -dr. Require an instruction for every
    byte up to the return and no relocation, data read from the image or
    second entry. The instruction model rejects jumps outside this code.
    """
    import x86
    symbol = '_' + name if mac else name
    section = '__TEXT,__text' if mac else '.text.blake3_servil_asm'
    fmt = 'mach-o 64-bit x86-64' if mac else 'elf64-x86-64'
    header, title, label, *rows = (line.strip() for line in dump.splitlines() if line.strip())
    assert header.endswith('file format ' + fmt) and title == f'Disassembly of section {section}:'
    match = re.fullmatch(r'([0-9a-f]{16}) <' + re.escape(symbol) + '>:', label)
    assert match, label
    start = pc = int(match[1], 16)
    code, text = {}, {}
    returned = False
    for row in rows:
        # LLVM annotates vector permutations after # (ELF) or ## (Mach-O).
        line = row.partition(' #')[0].rstrip()
        m = re.fullmatch(r'([0-9a-f]+): ((?:[0-9a-f]{2} )*[0-9a-f]{2}) *\t([a-z0-9]+)(?:\t([^#\t]+))?', line)
        assert m and int(m[1], 16) == pc, row
        data, op, args = bytes.fromhex(m[2]), m[3], m[4] or ''
        assert 1 <= len(data) <= 15 and 'rip' not in args and 'eip' not in args, row
        if returned:
            assert op == 'nop', row
        else:
            code[pc] = op, x86.split(args), pc + len(data)
            text.update(enumerate(data, pc))
            if op == 'ret':
                assert data == b'\xc3' and not args
                returned = True
        pc += len(data)
    assert returned
    return hybrid.Image({name: start}, text, code)


def prove_x86(case):
    from prove_x86 import prove_chunk_root, prove_root32
    image, isa, pre, same, expected = case
    if same == 'root32':
        steps, program = prove_root32(image, isa)
        assert program == expected, (isa, 'wrong x86 root32 program')
        return (isa, pre, same), steps
    steps, program = prove_chunk_root(image, isa, pre, input_is_last=same)
    assert program == expected, (isa, pre, 'wrong x86 program')
    return (isa, pre, same), steps


X86_CALLEE = ('rbx', 'rbp', 'r12', 'r13', 'r14', 'r15')
X86_CALLER = ('rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11')


def _ptr_eq(ptr, region, offset):
    return isinstance(ptr, arm.Ptr) and ptr.region == region and ptr.offset == offset


def x86_probe_symbol(dump, name, mac):
    """Disassemble one x86-64 probe symbol with relocations from `llvm-objdump -dr`."""
    import x86
    symbol = '_' + name if mac else name
    fmt = 'mach-o 64-bit x86-64' if mac else 'elf64-x86-64'
    lines = [line.strip() for line in dump.splitlines() if line.strip()]
    assert lines[0].endswith('file format ' + fmt), lines[0]
    assert lines[1].startswith('Disassembly of section '), lines[1]
    match = re.fullmatch(r'([0-9a-f]{16}) <' + re.escape(symbol) + '>:', lines[2])
    assert match, lines[2]
    start = pc = int(match[1], 16)
    code, relocs = {}, {}
    last_pc = last_nxt = None
    for row in lines[3:]:
        m_rel = re.fullmatch(r'([0-9a-f]{16}):\s+((?:R_X86_64_|X86_64_RELOC_)\S+)\s+(\S+)', row)
        if m_rel:
            off = int(m_rel[1], 16)
            assert last_pc is not None and last_pc <= off < last_nxt and last_pc not in relocs, row
            relocs[last_pc] = (m_rel[2], m_rel[3])
            continue
        line = row.partition(' #')[0].rstrip()
        m = re.fullmatch(r'([0-9a-f]+): ((?:[0-9a-f]{2} )*[0-9a-f]{2}) *\t([a-z0-9]+)(?:\t([^#\t]+))?', line)
        assert m and int(m[1], 16) == pc, row
        data, op, args = bytes.fromhex(m[2]), m[3], m[4] or ''
        assert 1 <= len(data) <= 15, row
        nxt = pc + len(data)
        code[pc] = (op, x86.split(args), nxt)
        last_pc, last_nxt = pc, nxt
        pc = nxt
    assert code, symbol
    return start, code, relocs


def prove_pad_block(start, code, relocs):
    """Prove `pad_block` for every length 0..=64: exact copy, zero pad,
    strict `[0, n)` source bounds, return pointer, stack and callee-saved ABI."""
    import x86
    assert not relocs, f'pad_block must have no relocations: {relocs}'
    for n in range(65):
        src_bytes = [BitVec(f's_{i}', 8) for i in range(n)]
        stack = arm.Region('stack', 4096, True, None, alignment=64)
        dst = arm.Region('dst', 64, True, None, alignment=1)
        src = arm.Region('src', n, False, lambda o, sb=src_bytes: sb[o], alignment=1)
        m = x86.Machine(code, {'stack': stack, 'dst': dst, 'src': src})
        m.v = {i: [BitVec(f'v{i}_{j}', 32) for j in range(16)] for i in range(16)}
        m.x['rsp'] = arm.Ptr('stack', 4096 - 8)
        m.store(m.x['rsp'], arm.Ptr('return', 0), 8)
        saved = {r: BitVec(f'save_{r}', 64) for r in X86_CALLEE}
        m.x.update(saved)
        for r in X86_CALLER:
            m.x[r] = BitVec(f'init_{r}', 64)
        m.x['rdi'], m.x['rsi'], m.x['rdx'] = arm.Ptr('dst', 0), arm.Ptr('src', 0), BitVecVal(n, 64)
        x86.run(m, start, max_steps=500)
        assert _ptr_eq(m.x['rax'], 'dst', 0), (n, 'wrong return pointer', m.x['rax'])
        assert _ptr_eq(m.x['rsp'], 'stack', 4096), (n, 'stack not restored', m.x['rsp'])
        for r, v in saved.items():
            assert m.x[r].eq(v), (n, 'callee-saved clobbered', r)
        assert set(dst.bytes) == set(range(64)), (n, 'dst not completely written')
        want = [src_bytes[i] if i < n else BitVecVal(0, 8) for i in range(64)]
        solver = Solver()
        solver.set(timeout=5000)
        solver.add(Or(*(dst.bytes[i] != want[i] for i in range(64))))
        assert solver.check() == unsat, f'pad_block output differs at length {n}'


def _kernel_reloc_ok(rel, kernel_name, mac):
    kind, target = rel
    if mac:
        return kind == 'X86_64_RELOC_BRANCH' and target == '_' + kernel_name
    return kind in ('R_X86_64_GOTPCREL', 'R_X86_64_PLT32', 'R_X86_64_PC32') and target in (kernel_name, kernel_name + '-0x4')


def _setup_x86_call(code, assumptions):
    import x86
    plen, llen, flags = BitVec('plen', 64), BitVec('llen', 8), BitVec('flags', 8)
    hi8, hi9 = BitVec('hi8', 56), BitVec('hi9', 56)
    stack = arm.Region('stack', 4096, True, None, alignment=64)
    out_reg = arm.Region('out', 32, True, None, alignment=1)
    m = x86.Machine(code, {'stack': stack, 'out': out_reg})
    m.v = {i: [BitVec(f'v{i}_{j}', 32) for j in range(16)] for i in range(16)}
    m.lengths.update({'plen', 'llen'})
    m.assumptions.extend(assumptions(plen, llen))
    # SysV entry rsp === 8 (mod 16); 7th arg `out` lives at [rsp + 8].
    m.x['rsp'] = arm.Ptr('stack', 4096 - 24)
    m.store(m.x['rsp'], arm.Ptr('return', 0), 8)
    m.store(m.x['rsp'] + 8, arm.Ptr('out', 0), 8)
    saved = {r: BitVec(f'save_{r}', 64) for r in X86_CALLEE}
    m.x.update(saved)
    for r in ('rax', 'r10', 'r11'):
        m.x[r] = BitVec(f'init_{r}', 64)
    m.x['rdi'], m.x['rsi'], m.x['rdx'], m.x['rcx'] = arm.Ptr('prefix', 0), plen, arm.Ptr('key', 0), arm.Ptr('last', 0)
    m.x['r8'], m.x['r9'] = Concat(hi8, llen), Concat(hi9, flags)
    return m, saved, out_reg, plen, llen, flags


def prove_x86_call(start, code, relocs, kernel_name, mac):
    """Prove one x86-64 `call` shim: exact SysV kernel arguments and 32-byte
    output copy across all valid bounds (partitioned into `(plen==0, llen==32)`,
    `(plen==0, llen!=32, llen<=64)`, and `(1<=plen<16, llen<=64)` so either the
    proved `root32` fast path or `chunk_root` is accepted only where sound), and
    panic on out-of-bounds prefix or last_len."""
    root32_name = kernel_name.removesuffix('_chunk_root') + '_root32' if kernel_name.endswith('_chunk_root') else None
    valid_cases = [
        ('root32_eligible', lambda p, l: [p == 0, l == 32], True),
        ('prefix0_other', lambda p, l: [p == 0, l != 32, ULE(l, 64)], False),
        ('prefix_pos', lambda p, l: [p != 0, ULT(p, 16), ULE(l, 64)], False),
    ]
    for tag, conds, allow_root32 in valid_cases:
        m, saved, out_reg, plen, llen, flags = _setup_x86_call(code, conds)
        ret_bytes = [BitVec(f'kout_{tag}_{i}', 8) for i in range(32)]
        pc, called = start, False
        for _ in range(300):
            mnem, ops, nxt = code[pc]
            if mnem == 'call':
                assert not called, (tag, 'multiple kernel calls')
                assert pc in relocs, (tag, 'unrelocated call')
                is_chunk_root = _kernel_reloc_ok(relocs[pc], kernel_name, mac)
                is_root32 = allow_root32 and root32_name is not None and _kernel_reloc_ok(relocs[pc], root32_name, mac)
                assert is_chunk_root or is_root32, (tag, relocs.get(pc), kernel_name)
                assert isinstance(m.x['rsp'], arm.Ptr) and m.x['rsp'].region == 'stack' and m.x['rsp'].offset % 16 == 0, 'misaligned stack at call'
                if is_root32:
                    assert _ptr_eq(m.x['rdi'], 'last', 0), ('wrong root32 input arg', m.x['rdi'])
                    assert _ptr_eq(m.x['rsi'], 'key', 0), ('wrong root32 key arg', m.x['rsi'])
                    solver = Solver()
                    solver.set(timeout=5000)
                    solver.add(*m.assumptions, Or(m.x['rcx'] != ZeroExt(56, flags)))
                    assert solver.check() == unsat, 'root32 flags argument differs'
                else:
                    assert _ptr_eq(m.x['rdi'], 'prefix', 0), ('wrong prefix arg', m.x['rdi'])
                    assert _ptr_eq(m.x['rsi'], 'key', 0), ('wrong key arg', m.x['rsi'])
                    assert _ptr_eq(m.x['rdx'], 'last', 0), ('wrong last arg', m.x['rdx'])
                    want_packed = ZeroExt(56, flags) | (ZeroExt(56, llen) << 8) | (plen << 16)
                    solver = Solver()
                    solver.set(timeout=5000)
                    solver.add(*m.assumptions, m.x['rcx'] != want_packed)
                    assert solver.check() == unsat, 'packed argument differs'
                out_ptr = m.x['r8']
                assert isinstance(out_ptr, arm.Ptr) and out_ptr.region == 'stack' and m.x['rsp'].offset <= out_ptr.offset and out_ptr.offset + 32 <= 4096 - 24, out_ptr
                for i in range(32):
                    m.store(out_ptr + i, ret_bytes[i], 1)
                for r in X86_CALLER:
                    m.x[r] = BitVec(f'clob_{tag}_{r}', 64)
                m.v = {i: [BitVec(f'cv_{tag}_{i}_{j}', 32) for j in range(16)] for i in range(16)}
                called, pc = True, nxt
                continue
            assert pc not in relocs, f'unexpected relocation on valid path {tag}: {relocs[pc]}'
            pc = m.step_at(pc)
            if pc == 'ret':
                break
        assert called and pc == 'ret', (tag, 'shim did not call kernel and return')
        assert _ptr_eq(m.x['rsp'], 'stack', 4096 - 16), 'stack not restored'
        for r, v in saved.items():
            assert m.x[r].eq(v), ('callee-saved clobbered', r)
        assert set(out_reg.bytes) == set(range(32)), 'output not completely written'
        solver = Solver()
        solver.set(timeout=5000)
        solver.add(Or(*(out_reg.bytes[i] != ret_bytes[i] for i in range(32))))
        assert solver.check() == unsat, 'output copy differs'

    # Out-of-bounds paths must reach panic_fmt without calling the kernel.
    for tag, conds in (('prefix>=16', lambda p, l: [UGE(p, 16), ULE(l, 64)]),
                       ('last_len>64', lambda p, l: [ULT(p, 16), UGT(l, 64)])):
        mp, _, _, _, _, _ = _setup_x86_call(code, conds)
        pc, panicked = start, False
        for _ in range(300):
            mnem, ops, nxt = code[pc]
            if mnem == 'call':
                assert pc in relocs and 'panic_fmt' in relocs[pc][1], (tag, relocs.get(pc))
                panicked = True
                break
            if mnem == 'lea' and pc in relocs and 'rip' in ops[1]:
                mp.gwrite(ops[0], arm.Ptr('panic_rodata', 0))
                pc = nxt
                continue
            pc = mp.step_at(pc)
            assert pc != 'ret', f'{tag}: returned instead of panicking'
        assert panicked, f'{tag}: did not reach panic_fmt'


def prove_x86_forward(start, code, relocs, kernel_name, mac):
    """A one-block compression shim must be the kernel's tail call. Run it
    to its one relocated instruction: a `jmp` to that kernel, reached with
    the five argument registers, the callee-saved registers, the stack
    pointer and the return address exactly as the caller left them. Nothing
    is promised about the upper bits of the two byte arguments, so the whole
    registers must be untouched."""
    import x86
    stack = arm.Region('stack', 4096, True, None, alignment=64)
    m = x86.Machine(code, {'stack': stack})
    m.v = {i: [BitVec(f'v{i}_{j}', 32) for j in range(16)] for i in range(16)}
    m.x['rsp'] = arm.Ptr('stack', 4096 - 8)
    m.store(m.x['rsp'], arm.Ptr('return', 0), 8)
    kept = {r: BitVec(f'entry_{r}', 64) for r in (*X86_CALLEE, 'rdx', 'rcx', 'r8')}
    m.x.update(kept)
    for r in ('rax', 'r9', 'r10', 'r11'):
        m.x[r] = BitVec(f'init_{r}', 64)
    m.x['rdi'], m.x['rsi'] = arm.Ptr('cv', 0), arm.Ptr('block', 0)
    pc = start
    for _ in range(16):
        if pc in relocs:
            break
        pc = m.step_at(pc)
        assert pc != 'ret', 'the shim returned without reaching its kernel'
    else:
        raise AssertionError('the shim did not reach a relocated instruction')
    mnem, ops, _ = code[pc]
    kind, target = relocs[pc]
    assert mnem == 'jmp' and len(ops) == 1, (mnem, ops)
    symbol = '_' + kernel_name if mac else kernel_name
    if re.fullmatch(r'qword ptr \[rip(?: \+ 0x[0-9a-f]+)?\]', ops[0]):
        # Through the linker's pointer to the kernel.
        assert (kind, target) in ((('X86_64_RELOC_GOT', symbol + '@GOTPCREL'),) if mac else
                                  (('R_X86_64_GOTPCREL', symbol + '-0x4'), ('R_X86_64_GOTPCRELX', symbol + '-0x4'))), (kind, target)
    else:
        assert re.fullmatch(r'0x[0-9a-f]+ <[^>]+>', ops[0]) and _kernel_reloc_ok((kind, target), kernel_name, mac), (ops, kind, target)
    assert _ptr_eq(m.x['rdi'], 'cv', 0) and _ptr_eq(m.x['rsi'], 'block', 0), ('a pointer argument changed', m.x['rdi'], m.x['rsi'])
    assert _ptr_eq(m.x['rsp'], 'stack', 4096 - 8), ('the stack pointer is not the caller\'s', m.x['rsp'])
    back = m.load(m.x['rsp'], 8)
    assert isinstance(back, arm.Ptr) and back.region == 'return' and back.offset == 0, ('the return address changed', back)
    for r, v in kept.items():
        assert not isinstance(m.x[r], arm.Ptr) and m.x[r].eq(v), ('a register the kernel reads or the caller keeps changed', r)


def x86_compress_image(tools, obj, name, mac):
    """One compression kernel from the archive member, through its `ret`,
    with the constants it loads. Each rip-relative operand must carry a
    relocation into the object's own constant data, in the last four bytes
    of its instruction; nothing else may be relocated. Sixteen bytes are
    taken at each such address and no other data is readable."""
    import x86
    symbol = '_' + name if mac else name
    dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '--disassemble-symbols=' + symbol, obj).decode()
    fmt = 'mach-o 64-bit x86-64' if mac else 'elf64-x86-64'
    header, title, label, *rows = (line.strip() for line in dump.splitlines() if line.strip())
    assert header.endswith('file format ' + fmt) and title.startswith('Disassembly of section '), (header, title)
    match = re.fullmatch(r'([0-9a-f]{16}) <' + re.escape(symbol) + '>:', label)
    assert match, label
    start = pc = int(match[1], 16)
    data = {}
    sections = [row.split() for row in run(tools/'llvm-objdump', '-h', obj).decode().splitlines()]
    sections = [(f[1], int(f[2], 16), int(f[3], 16), f[4]) for f in sections if len(f) >= 5 and f[0].isdigit()]
    wanted = '__static_data' if mac else '.rodata'
    (_, size, base, kind), = [s for s in sections if s[0] == wanted]
    assert kind == 'DATA' and size >= 16, (wanted, kind, size)
    for row in run(tools/'llvm-objdump', '-s', '-j', wanted, obj).decode().splitlines():
        m = re.match(r'^ ?([0-9a-f]+) ((?:[0-9a-f]{2,8} ){1,4})', row + ' ')
        if m:
            raw = bytes.fromhex(''.join(m[2].split()))
            data.update(enumerate(raw, int(m[1], 16)))
    assert sorted(data) == list(range(base, base + size)), wanted
    code, text, pending, returned = {}, {}, None, False
    for row in rows:
        reloc = re.fullmatch(r'([0-9a-f]{16}):\s+((?:R_X86_64_|X86_64_RELOC_)\S+)\s+(\S+)', row)
        if reloc:
            assert pending and int(reloc[1], 16) == pending[0], row
            at, op, args, nxt, rip = pending[1:]
            sign, disp = rip[1], int(rip[2] or '0', 16)
            if mac:
                assert reloc[2] == 'X86_64_RELOC_SIGNED' and reloc[3] == wanted and sign != '-', row
                where = offset = nxt + disp
            else:
                target = re.fullmatch(re.escape(wanted) + r'([+-]0x[0-9a-f]+)?', reloc[3])
                assert reloc[2] == 'R_X86_64_PC32' and target and not disp, row
                offset = int(target[1] or '0', 16) + 4
                where = RODATA + offset
            assert base <= offset and offset + 16 <= base + size, row
            for i in range(16):
                assert text.setdefault(where + i, data[offset + i]) == data[offset + i]
            code[at] = op, x86.split(args[:rip.start()] + f'[abs {where:#x}]' + args[rip.end():]), nxt
            pending = None
            continue
        assert pending is None, ('a rip-relative operand without a relocation', pending)
        line = row.partition(' #')[0].rstrip()
        m = re.fullmatch(r'([0-9a-f]+): ((?:[0-9a-f]{2} )*[0-9a-f]{2}) *\t([a-z0-9]+)(?:\t([^#\t]+))?', line)
        assert m and int(m[1], 16) == pc, row
        raw, op, args = bytes.fromhex(m[2]), m[3], m[4] or ''
        assert 1 <= len(raw) <= 15, row
        nxt = pc + len(raw)
        if returned:
            assert op in ('nop', 'int3'), row
        else:
            text.update(enumerate(raw, pc))
            rip = re.search(r'\[rip(?: ([+-]) (0x[0-9a-f]+))?\]', args)
            if rip:
                assert args.count('rip') == 1 and len(raw) >= 5, row
                pending = nxt - 4, pc, op, args, nxt, rip
            else:
                assert 'rip' not in args and 'eip' not in args, row
                code[pc] = op, x86.split(args), nxt
            if op == 'ret':
                assert raw == b'\xc3' and not args
                returned = True
        pc = nxt
    assert returned and pending is None and start == min(code) == min(text) < RODATA
    return hybrid.Image({name: start}, text, code)


def prove_x86_compress(image, isa):
    """`prove_x86.prove_compress` on this image, with nothing promised about
    the upper 56 bits of the two byte arguments: the Rust shim forwards
    its registers untouched."""
    from prove_x86 import Setup, d_row_facts, u8, byte_symbols, spec, same
    cv, block = byte_symbols('cv', 32), byte_symbols('block', 64)
    counter, length, flags = BitVec('counter', 64), u8('block_len'), u8('flags')
    regions = {'cv': arm.Region('cv', 32, True, lambda o: cv[o]), 'block': arm.Region('block', 64, False, lambda o: block[o])}
    args = [arm.Ptr('cv', 0), arm.Ptr('block', 0), Concat(BitVec('high_len', 56), length), counter,
            Concat(BitVec('high_flags', 56), flags)]
    setup = Setup(image, COMPRESS[isa], regions, args)
    d_row_facts(setup.m, counter, 1, [ZeroExt(24, length), ZeroExt(24, flags)])
    m = setup.run()
    want = spec.compress(spec.words(cv), spec.words(block), counter, ZeroExt(24, length), ZeroExt(24, flags))
    out = m.regions['cv']
    assert set(out.bytes) >= set(range(32)), (isa, 'the chaining value is not wholly written')
    got = spec.words([out.bytes[i] for i in range(32)])
    assert all(same(got[w], want[w]) for w in range(8)), (isa, 'a compression word differs from the specification')
    return m.steps


def x86_compress(tools, obj, mac):
    for isa, name in COMPRESS.items():
        image = x86_compress_image(tools, obj, name, mac)
        steps = prove_x86_compress(image, isa)
        print(('_' if mac else '') + name, len(image.code), 'instructions', steps, 'steps, code and constants SHA-256',
              sha256(bytes(b for _, b in sorted(image.text.items()))).hexdigest(), flush=True)


def x86_shims(source, folder, tools, target):
    copy = folder/'probe'
    shutil.copytree(source, copy, symlinks=True)
    with (copy/'src/ffi_chunk_root.rs').open('a') as fh:
        fh.write(X86_PROBE)
    run('cargo', 'rustc', '--lib', '--target', target, '--offline', '--locked', '--release',
        '--', '--emit=obj', '-Ccodegen-units=1', cwd=copy,
        env=dict(os.environ, CARGO_TARGET_DIR=str(folder/'probe-build'), CARGO_INCREMENTAL='0'))
    obj, = (folder/'probe-build').rglob('blake3_servil_core-*.o')
    mac = target == 'x86_64-apple-darwin'
    sym = lambda n: '_' + n if mac else n
    dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '--disassemble-symbols=' + sym('probe_pad_block'), obj)
    prove_pad_block(*x86_probe_symbol(dump.decode(), 'probe_pad_block', mac))
    for variant, isa in (('sse41', 'sse41'), ('avx2', 'avx2'), ('avx512', 'avx512')):
        pname = f'probe_call_{variant}'
        dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '--disassemble-symbols=' + sym(pname), obj)
        prove_x86_call(*x86_probe_symbol(dump.decode(), pname, mac), f'blake3_servil_{isa}_chunk_root', mac)
    for isa, name in COMPRESS.items():
        pname = f'probe_compress_{isa}'
        dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '--disassemble-symbols=' + sym(pname), obj)
        prove_x86_forward(*x86_probe_symbol(dump.decode(), pname, mac), name, mac)


def require_programs(receipt):
    # Hash the programs the native verifier actually imports, using the
    # encoding checked in the Lean export for this release snapshot.
    digest = sha256(hybrid.c1.lean().encode()).hexdigest()
    assert digest == receipt['sources']['ChunkSteps'], 'C1 programs differ from the Lean proof'
    return hybrid.c1.PROGRAMS


def kernels(source, folder, tools, target, programs):
    cases = []
    if target == check.TARGET:
        names = ['_blake3_servil_hybrid_c1' + suffix for suffix in ('', 'u')]
        b1_names = [('_blake3_servil_hybrid_b1', '_blake3_servil_hybrid_b1_end', 'b1'),
                    ('_blake3_servil_hybrid_b1_32', '_blake3_servil_hybrid_b1_32_end', 'b1_32')]
        lib, dep, obj = build(source, folder, tools, target, names + [n for n, _, _ in b1_names])
        kernel, shim = Object(tools, obj), arm_shims(source, folder, tools)
        for choice, suffix, name in zip(('false', 'true'), ('', 'u'), names, strict=True):
            stop = '_blake3_servil_hybrid_k1' + suffix + '_end'
            shim.shim(choice, name)
            shim.shim('in_place_' + choice, name, handoff_in_place)
            image = kernel.kernel(name, stop)
            cases.extend((image, name, stop, n, False, row) for n, row in enumerate(programs, 1))
            cases.append((image, name, stop, 1, True, programs[0]))
            cases.append((image, name, stop, 1, 'in place', programs[0]))
        for name, stop, kind in b1_names:
            image = kernel.kernel(name, stop)
            cases.append((image, name, stop, 1, kind, programs[0]))
        return lib, dep, prove, cases

    mac = target == 'x86_64-apple-darwin'
    x86_shims(source, folder, tools, target)
    isas = ('sse41', 'avx2', 'avx512')
    names = {isa: f'blake3_servil_{isa}_chunk_root' for isa in isas}
    r32_names = {isa: f'blake3_servil_{isa}_root32' for isa in isas}
    symbols = ['_' + n if mac else n for n in (*names.values(), *r32_names.values())]
    # The one-block compression kernels are in the same archive member.
    lib, dep, obj = build(source, folder, tools, target, symbols + ['_' + n if mac else n for n in COMPRESS.values()])
    x86_compress(tools, obj, mac)
    section = '__text' if mac else '.text.blake3_servil_asm'
    for isa in isas:
        name = names[isa]
        symbol = '_' + name if mac else name
        dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '-j', section, '--disassemble-symbols=' + symbol, obj)
        image = x86_image(dump.decode(), name, mac)
        print(symbol, len(image.text), 'bytes SHA-256', sha256(bytes(image.text.values())).hexdigest(), flush=True)
        cases.extend((image, isa, pre, False, row) for pre, row in enumerate(programs))
        cases.append((image, isa, 0, True, programs[0]))
        r32_name = r32_names[isa]
        r32_sym = '_' + r32_name if mac else r32_name
        dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '-j', section, '--disassemble-symbols=' + r32_sym, obj)
        r32_image = x86_image(dump.decode(), r32_name, mac)
        print(r32_sym, len(r32_image.text), 'bytes SHA-256', sha256(bytes(r32_image.text.values())).hexdigest(), flush=True)
        cases.append((r32_image, isa, 0, 'root32', programs[0]))
    return lib, dep, prove_x86, cases


def main(work, jobs, target=check.TARGET):
    import x86_check
    assert jobs > 0 and target in (check.TARGET, *x86_check.ALLOWED_TARGETS)
    driver = check if target == check.TARGET else x86_check
    source = work/'source'
    receipt = json.loads((work/'checked.json').read_bytes())
    assert receipt['target'] == target and receipt['profile'] == 'release'
    programs = require_programs(receipt)
    assert driver.inputs(source) == receipt['inputs'] == driver.inputs(driver.ROOT)
    assert driver.digest(source/'Cargo.lock') == receipt['inputs']['tools/release/Cargo.lock']
    version = run('rustc', '-vV').decode()
    assert check.RUST in version
    host, = re.findall('^host: (.*)$', version, re.M)
    tools = Path(run('rustc', '--print', 'sysroot').decode().strip())/'lib/rustlib'/host/'bin'
    arm.LLVM_OBJDUMP = str(tools/'llvm-objdump')
    with tempfile.TemporaryDirectory(dir=work) as folder:
        lib, dep, worker, cases = kernels(source, Path(folder), tools, target, programs)
        expected = {(case[1], case[-3], case[-2]) for case in cases}
        assert len(expected) == len(cases) == (38 if target == check.TARGET else 54)
        for case, steps in workers.each(worker, cases, jobs):
            expected.remove(case)
            name, count, same = case
            print(name, count, same if same in ('in place', 'b1', 'b1_32', 'root32') else 'input=last' if same else 'separate', steps, flush=True)
        assert not expected, expected
        assert driver.inputs(source) == receipt['inputs'] == driver.inputs(driver.ROOT)
        assert driver.digest(source/'Cargo.lock') == receipt['inputs']['tools/release/Cargo.lock']
        archive = retain(lib, dep, work, Path(folder), host, target)
        prefix = 'all four shims, both one-block in-place cases, b1/b1_32 and ' if target == check.TARGET else 'pad_block (0..=64), 3 call shims, both one-block compression kernels with their shims, 3 root32 kernels and '
        print(f'{target}: checked {prefix}{len(cases)} kernel cases:', archive, 'SHA-256', driver.digest(archive))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(), int(sys.argv[2]), *sys.argv[3:])
