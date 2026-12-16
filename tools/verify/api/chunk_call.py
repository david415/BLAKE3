"""Arm64 Darwin release: check the separate-output chunk call below the Lean cut.

Run by run.py after the AArch64 suite. Compile the unchanged crate first.
An extra build exposes both instantiations of the private inline function at
an Apple C ABI so the checker can give every argument a symbolic value.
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


def build(source, folder, tools):
    target = folder/'cargo'
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_INCREMENTAL='0')
    opts = ['--lib', '--target', check.TARGET, '--offline', '--locked', '--release']
    result = run('cargo', 'build', *opts, '--message-format=json', cwd=source, env=env)
    artifacts = [(rec['target']['name'], Path(f)) for row in result.splitlines()
                 if (rec := json.loads(row))['reason'] == 'compiler-artifact'
                 for f in rec['filenames'] if f.endswith('.rlib')]
    lib, = [p for name, p in artifacts if name == 'blake3_servil_core']
    dep, = [p for name, p in artifacts if name == 'blake3_servil_version']
    names = run(tools/'llvm-nm', '-A', '--defined-only', lib).decode().splitlines()
    def owner(suffix):
        member, = [line.removeprefix(str(lib)+':').split(':')[0] for line in names
                   if line.endswith(' T _blake3_servil_hybrid_c1' + suffix)]
        return member
    member = owner('')
    assert member == owner('u')
    obj = folder/'kernel.o'
    obj.write_bytes(run(tools/'llvm-ar', 'p', lib, member))
    copy = folder/'probe'
    shutil.copytree(source, copy, symlinks=True)
    with (copy/'src/ffi_neon_hybrid.rs').open('a') as fh:
        for choice in ('false', 'true'):
            fh.write(PROBE.replace('CHOICE', choice))
    run('cargo', 'rustc', *opts, '--', '--emit=obj', '-Ccodegen-units=1', cwd=copy,
        env=dict(env, CARGO_TARGET_DIR=str(folder/'probe-build')))
    shim, = (folder/'probe-build').rglob('blake3_servil_core-*.o')
    return lib, dep, Object(tools, obj), Object(tools, shim)


def retain(lib, dep, work, folder, host):
    # Pinned Cargo splits the metadata out of both archives. Pass both
    # core files explicitly; rustc finds the version pair by its stem.
    dest = folder/'lib'
    dest.mkdir()
    core = dest/'libblake3_servil_core.rlib'
    for src, target in ((lib, core), (dep, dest/dep.name)):
        for suffix in ('.rlib', '.rmeta'):
            src.with_suffix(suffix).rename(target.with_suffix(suffix))
    native = host == check.TARGET
    client = folder/('chunk_client' if native else 'chunk_client.o')
    run('rustc', '--edition=2024', '-O', '--target', check.TARGET, '-L', f'dependency={dest}',
        '--extern', f'blake3_servil_core={core}', '--extern', f'blake3_servil_core={core.with_suffix(".rmeta")}',
        '--emit=link' if native else '--emit=obj', '-o', client, work/'source'/check.API/'chunk_client.rs')
    if native:
        print(run(client).decode(), end='')
    else:
        print('Cross-compiled the client; linking and running require an Arm64 Mac.')
    dest.rename(work/'lib')
    client.rename(work/client.name)
    return work/'lib'/core.name


def require_programs(receipt):
    # Hash the programs the native verifier actually imports, using the
    # encoding checked in the Lean export for this release snapshot.
    digest = sha256(hybrid.c1.lean().encode()).hexdigest()
    assert digest == receipt['sources']['ChunkSteps'], 'C1 programs differ from the Lean proof'
    return hybrid.c1.PROGRAMS


def main(work, jobs):
    assert jobs > 0
    source = work/'source'
    receipt = json.loads((work/'checked.json').read_bytes())
    assert receipt['target'] == check.TARGET and receipt['profile'] == 'release'
    programs = require_programs(receipt)
    assert check.inputs(source) == receipt['inputs'] == check.inputs(check.ROOT)
    assert check.digest(source/'Cargo.lock') == receipt['inputs']['tools/release/Cargo.lock']
    version = run('rustc', '-vV').decode()
    assert check.RUST in version
    host, = re.findall('^host: (.*)$', version, re.M)
    tools = Path(run('rustc', '--print', 'sysroot').decode().strip())/'lib/rustlib'/host/'bin'
    arm.LLVM_OBJDUMP = str(tools/'llvm-objdump')
    with tempfile.TemporaryDirectory(dir=work) as folder:
        lib, dep, kernel, shim = build(source, Path(folder), tools)
        cases = []
        for choice, suffix in [('false', ''), ('true', 'u')]:
            name = '_blake3_servil_hybrid_c1' + suffix
            stop = '_blake3_servil_hybrid_k1' + suffix + '_end'
            shim.shim(choice, name)
            image = kernel.kernel(name, stop)
            cases.extend((image, name, stop, n, False, row) for n, row in enumerate(programs, 1))
            cases.append((image, name, stop, 1, True, programs[0]))
        expected = {(name, n, same) for _, name, _, n, same, _ in cases}
        assert len(expected) == 34
        for case, steps in workers.each(prove, cases, jobs):
            expected.remove(case)
            name, count, same = case
            print(name, count, 'input=last' if same else 'separate', steps, flush=True)
        assert not expected, expected
        assert check.inputs(source) == receipt['inputs'] == check.inputs(check.ROOT)
        archive = retain(lib, dep, work, Path(folder), host)
        print('Checked both shims and 34 separate-output kernel cases:', archive, 'SHA-256', check.digest(archive))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve(), int(sys.argv[2]))
