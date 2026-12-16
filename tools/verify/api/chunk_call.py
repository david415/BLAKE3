"""Check release kernels against the programs from the corresponding Lean run.

Read the instructions from the unchanged crate's archive. On Arm64 Darwin
also expose both private inline shims in a second build for the ABI proof.
On x86-64 Linux and Darwin the shims and padding remain assumptions.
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
from z3 import BitVec, Concat, Extract, Or, Solver, ZeroExt, unsat

PROBE = '''
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_CHOICE(input: *const u8, blocks: usize, last: &[u8; BLOCK_LEN],
    n: u8, key: &CVWords, counter: u64, flags: u8, start: u8, end: u8, out: &mut [u8; OUT_LEN]) {
    // Sound: the probe caller supplies the same extents as hash_chunk_with.
    unsafe { hash_chunk_with::<CHOICE>(input, blocks, last, n, key, counter, flags, start, end, out) }
}
'''


def handoff(code):
    """Prove the seven arguments of prove_c1, independently of block count.

    Darwin extends a byte argument to 32 bits in a register. Keep the high
    32 bits arbitrary. The last two arguments are at sp and sp+8. No read
    from stack padding or from any caller buffer is licensed here.
    """
    args = [BitVec(f'arg{i}', 64) for i in range(10)]
    src, blocks, last, n, key, counter, flags, start, end, out = args
    def byte(x):
        return Extract(7, 0, x)

    want = hybrid.c1_args(src, blocks, last, byte(n), key, counter, byte(flags), byte(start), byte(end), out)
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
    solver.add(Or(*(m.x[i] != v for i, v in enumerate(want))))
    assert solver.check() == unsat, 'chunk arguments differ'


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

    def shim(self, choice, kernel):
        start = self.symbols['_probe_' + choice]
        pc = min(pc for pc, _, _ in self.reloc if pc >= start)
        assert [(kind, dest) for p, kind, dest in self.reloc if p == pc] == [('ARM64_RELOC_BRANCH26', kernel)], kernel
        assert self.text[pc:pc+4] == bytes.fromhex('00000014'), 'tail branch with zero addend required'
        code = arm.disassemble(self.path, start, pc, llvm=True)
        assert set(code) == set(range(start, pc, 4))
        handoff(code)

    def kernel(self, name, stop):
        start, end = self.symbols[name], self.symbols[stop]
        assert 0 <= start < end <= len(self.text)
        assert not any(start <= pc < end for pc, _, _ in self.reloc)
        text = dict(enumerate(self.text[start:end], start))
        return hybrid.Image({name: start, stop: end}, text, arm.disassemble(self.path, start, end, llvm=True))


def prove(case):
    image, name, stop, count, same, expected = case
    steps, program = hybrid.prove_c1(image, count, False, name, stop, input_is_last=same)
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
    from prove_x86 import prove_chunk_root
    image, isa, pre, same, expected = case
    steps, program = prove_chunk_root(image, isa, pre, input_is_last=same)
    assert program == expected, (isa, pre, 'wrong x86 program')
    return (isa, pre, same), steps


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
        lib, dep, obj = build(source, folder, tools, target, names)
        kernel, shim = Object(tools, obj), arm_shims(source, folder, tools)
        for choice, suffix, name in zip(('false', 'true'), ('', 'u'), names, strict=True):
            stop = '_blake3_servil_hybrid_k1' + suffix + '_end'
            shim.shim(choice, name)
            image = kernel.kernel(name, stop)
            cases.extend((image, name, stop, n, False, row) for n, row in enumerate(programs, 1))
            cases.append((image, name, stop, 1, True, programs[0]))
        return lib, dep, prove, cases

    mac = target == 'x86_64-apple-darwin'
    names = {isa: f'blake3_servil_{isa}_chunk_root' for isa in ('sse41', 'avx512')}
    symbols = ['_' + n if mac else n for n in names.values()]
    lib, dep, obj = build(source, folder, tools, target, symbols)
    section = '__text' if mac else '.text.blake3_servil_asm'
    for (isa, name), symbol in zip(names.items(), symbols, strict=True):
        dump = run(tools/'llvm-objdump', '-dr', '-M', 'intel', '-j', section, '--disassemble-symbols=' + symbol, obj)
        image = x86_image(dump.decode(), name, mac)
        print(symbol, len(image.text), 'bytes SHA-256', sha256(bytes(image.text.values())).hexdigest(), flush=True)
        cases.extend((image, isa, pre, False, row) for pre, row in enumerate(programs))
        cases.append((image, isa, 0, True, programs[0]))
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
        assert len(expected) == len(cases) == 34
        for case, steps in workers.each(worker, cases, jobs):
            expected.remove(case)
            name, count, same = case
            print(name, count, 'input=last' if same else 'separate', steps, flush=True)
        assert not expected, expected
        assert driver.inputs(source) == receipt['inputs'] == driver.inputs(driver.ROOT)
        assert driver.digest(source/'Cargo.lock') == receipt['inputs']['tools/release/Cargo.lock']
        archive = retain(lib, dep, work, Path(folder), host, target)
        prefix = 'both shims and ' if target == check.TARGET else ''
        print(f'{target}: checked {prefix}34 separate-output kernel cases:', archive, 'SHA-256', driver.digest(archive))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(), int(sys.argv[2]), *sys.argv[3:])
