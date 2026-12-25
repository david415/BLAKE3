"""Check both Cargo translations (`dev` and `release`) on x86-64, including the
pure-Rust `compress_in_place_x86_scalar_le32` BLAKE3 compressor, the CPUID/XCR0
feature lattice, `left_chunks`/`level_of`, `TreeHasher`, `root_hash`, and
`PlatformKernels` (including the single-chunk caller through its final block).

    python3 -I -B tools/verify/api/x86_check.py NEW_DIRECTORY [TARGET]

Default TARGET is `x86_64-unknown-linux-gnu`; `x86_64-apple-darwin` is also
supported. Shares all target-independent Lean modules and `certificate.py`
directly with `tools/verify/api/check.py` (zero duplication).
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
API = Path('tools/verify/api')
X86 = API / 'x86'
sys.path[:0] = [str(ROOT / API), str(ROOT / API.parent)]
import block
import c1
from certificate import replay

SPEC = Path('c2sp/BLAKE3')
REFERENCE = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
THEOREMS_REF = '2cd310511a0a1a608c8dabd4ff50ee28ca64d7151e52962a7c076b53e4a36b5b'
DEFAULT_TARGET = 'x86_64-unknown-linux-gnu'
ALLOWED_TARGETS = ('x86_64-unknown-linux-gnu', 'x86_64-apple-darwin')
RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AENEAS = 'nightly-2026.12.12-b89ab1e'

ROOTS = [
    'throughput::TreeHasher::new', 'throughput::TreeHasher::on_this_core',
    'throughput::Compressor::new', 'throughput::Compressor::on_this_core',
    'throughput::Compressor::compress_at', 'Hash::as_bytes',
    'tree::wide', 'tree::root_children', 'tree::hash', 'tree::left_chunks',
    'throughput::level_of', 'throughput::Cv::at', 'throughput::LastCv::at',
    'throughput::Cv::unset', 'throughput::TreeHasher::root_hash', 'hash_serial_on',
    'platform::x86_platform', 'platform::features_of', 'platform::os_saves_avx',
    'platform::cpuid_has_leaf', 'platform::family', 'platform::wide_cpu',
] + block.ENTRY + ['throughput::TreeHasher::hash', 'initialize']
RUNTIME_CUTS = {
    'self_test::run_checks': 'self_test.run_checks',
    'platform::wide_avx512': 'platform.wide_avx512',
    'sse41::compress_in_place': 'sse41.compress_in_place',
    'avx512::compress_in_place': 'avx512.compress_in_place',
}
# `parents` is translated down to `hash_many_rounded`; `chunks` is still a whole-method contract.
PENDING = {
    'tree::_::chunks': 'tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunks',
    'hash_many_rounded': 'hash_many_rounded',
}
# A local function given a definition in Api/FunsExternal.lean instead of a service: the two-line
# unsafe view of `StackVec`'s initialized prefix (pinned in block.review_calls).
LOCAL_MODELS = {'stack_vec::_::as_slice': 'stack_vec.StackVec.as_slice'}
HOT = {'chunk_root::pad_block': 'chunk_root.pad_block', 'chunk_root::call': 'chunk_root.call'}
CUTS = RUNTIME_CUTS | PENDING | HOT | {'platform::_::drop': block.DROP, 'self_test::_::drop': block.GUARD}
OPAQUE = CUTS | LOCAL_MODELS
CHUNKS = block.CHUNKS
MODELS = block.ENTRY_MODELS | {
    'core.slice.Slice.as_chunks', 'core.slice.Slice.chunks_exact_mut',
    'core.slice.Slice.split_last', 'core.option.Option.filter', block.SLOT + '.Insts.CoreCloneClone.clone',
    'core.slice.SliceArray.as_flattened', 'core.slice.SliceArray.as_flattened_mut', 'core.num.U64.trailing_zeros',
    CHUNKS + '.Insts.CoreIterTraitsIteratorIteratorMutASlice.next',
    'U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from',
    'Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from',
    'core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt',
    'core.ops.range.RangeInclusive.contains',
} | block.STARTUP | {block.WORD + 'new', block.LATCH + 'new', 'core.mem.forget'}

# Modules resolved in order from: SPEC, gen (Aeneas output), X86 (x86-specific), or API (shared).
X86_OWN = {'Api/Block', 'Api/FunsExternal', 'ScalarCompress', 'Kernel', 'Packed', 'Public',
           'Root/Parent', 'Blocks', 'Single', 'Rows', 'Backend', 'Route', 'Short', 'Started', 'Features', 'Helpers', 'Claims'}
MODULES = (
    'Api/TypesExternal Api/Types Api/Block Api/Scratch Api/FunsExternal Api/Funs Signatures Blake3 Theorems '
    'Checked Split Walk/Cut Walk/Chunks Walk/Codec Walk/Contract Walk/Steps Walk/Wide Walk/Children '
    'Walk/Hash Walk/Model Window Bytes Chaining Key Initial Publication ScalarCompress Kernel Encode Packed Public BlockClaims '
    'Root/Place Root/Last Root/Parent Root/Join Blocks ChunkProgram ChunkSteps Single Rows Backend Route Entry Short Initialize Started '
    'Features Helpers Claims'
).split()

NATIVE = ('not run here; --x86-chunk separately checks pad_block (0..=64), all three Platform call shims '
          'and both compress_in_place shims (in a -Ccodegen-units=1 probe object), the 34 release chunk-kernel '
          'cases and the SSE4.1 and AVX-512 one-block compression kernels of the archive, not final link.')
CLAIMS = {
    'Split.left_len': [], 'Split.walk': [], 'Split.refused': [],
    'Walk.shortcut': [],
    'Walk.wide': ['Walk.Laws'], 'Walk.finish': ['Walk.Laws'], 'Walk.children': ['Walk.Laws'],
    'Walk.root_children': ['Walk.Laws'], 'Walk.hash': ['Walk.Laws'],
    'Walk.realized': [], 'Walk.five': [],
    'X86Scalar.compress_eq': [],
    'OneBlock.compress_zen5_le32': ['Wide'],
    'OneBlock.scalar_zen5_le32': ['Wide'],
    'OneBlock.zen5_le32_no_asm': ['Ready', 'Wide', 'DomainOf'],
    'OneBlock.keyed': ['Ready', 'C1_x86'], 'OneBlock.plain': ['Ready', 'C1_x86'],
    'OneBlock.prepared': ['Ready', 'C1_x86'], 'OneBlock.derive': ['Ready', 'C1_x86', 'context_key'],
    'OneBlock.xof': ['Ready', 'C1_x86', 'DomainOf'], 'OneBlock.complete': ['Ready', 'C1_x86', 'DomainOf'],
    'OneBlock.compress_at': ['Ready', 'C1_x86'], 'OneBlock.too_long': ['Ready'],
    'OneBlock.selected': ['Ready'], 'OneBlock.scalar': ['C1_x86'], 'OneBlock.rejected': [],
    'OneBlock.Encode.invalid_width': [], 'OneBlock.instance_exists': [],
    'Top.place': [], 'Top.invalid': [], 'Top.last': [], 'Top.check': [], 'Top.unset': [],
    'Top.compatible': [], 'Top.parent': ['C1_x86'], 'Top.join': ['Ready', 'C1_x86'],
    'Top.rebuild': ['Ready', 'C1_x86'], 'Top.configured': ['Ready', 'C1_x86', 'DomainOf'],
    'Backend.degree': [], 'Backend.subtree_none': [], 'Backend.children_none': [],
    'Backend.parent': ['C1_x86'], 'Backend.parents': ['Rows.Blocks'],
    'Backend.serial': ['C1_x86', 'Backend.OpenRows'], 'Backend.witness': [],
    'X86Features.os_saves_avx_spec': [], 'X86Features.cpuid_has_leaf_spec': [],
    'X86Features.wide_cpu_spec': [], 'X86Features.family_spec': [],
    'X86Features.features_of_spec': [], 'X86Features.features_of_lattice_sound': [],
    'X86Features.x86_platform_spec': [],
    'Helpers.left_chunks_spec': [], 'Helpers.level_of_spec': [],
    'Backend.chunkArgs': [], 'HashAll.route': ['Ready'], 'HashAll.hash': ['HashAll.Inputs'],
}
CLAIMS.update(block.entry_claims(arm=False))
CLAIMS.update({
    'X86Chunk.split': [], 'X86Chunk.copied': [], 'X86Chunk.refused': [],
    'X86Chunk.direct': [], 'X86Chunk.padded': [], 'ChunkProgram.checked': [],
    'X86Chunk.agreement': [], 'X86Chunk.kernel_iff': [], 'X86Chunk.value': [], 'X86Chunk.realized': [],
    'X86Chunk.root': ['X86Chunk.Laws'], 'X86Chunk.serial': ['X86Chunk.Laws'],
})
CLAIMS.update({'X86Chunk.' + name: ['detected platform', 'X86Chunk.Kernel', 'X86Chunk.Padding if needed']
               for name in ('plain', 'keyed', 'context', 'paired', 'derive')})
# The startup sequence is the code Arm64 runs. After it, no detection result is assumed.
CLAIMS.update({'Launch.' + name: [] for name in ('initial', 'tags', 'replace', 'inspected', 'published', 'premature',
               'owner_value', 'slow', 'record_step', 'first', 'reused', 'deliver', 'deliver_at', 'too_early')})
CLAIMS['Launch.short'] = ['X86Chunk.Kernel', 'X86Chunk.Padding if needed']
# The `ready` field of the bundle is supplied by the observed startup.
CLAIMS['Launch.long'] = ['Serial.Lower after startup']
REQUIRED = ['Blake3.' + n for n in ('BLAKE3_COMPRESS', 'blake3', 'keyed_hash', 'hash', 'derive_key', 'leftCount', 'tree.go')]
REQUIRED += block.ENTRY_DEFS + [
    'Blake3.chunkNode', 'Stream.Chunk.chainBlocks', 'X86Chunk.flat', 'X86Chunk.Whole', 'X86Chunk.Fits',
    'X86Chunk.Kernel', 'X86Chunk.compress', 'X86Chunk.Padding', 'X86Chunk.extend', 'X86Chunk.stored',
    'ChunkProgram.programs', 'ChunkProgram.step', 'ChunkProgram.run', 'X86Chunk.target',
    'actual_api.chunk_root.chunk_root', 'actual_api.chunk_root.chunk_root_partial',
    'Launch.invoke', 'Launch.expected', 'Launch.cold', 'Launch.warm',
    'actual_api.initialize', 'actual_api.platform.Platform.detect',
]
LOWERINGS = Counter({
    'U64.sub': 2, 'U32.sub': 5, 'U64.shl': 6, 'U64.mul': 2, 'Usize.mul': 4,
    'Usize.add': 4, 'U64.add': 4, 'U32.shl': 8, 'U32.shr': 2, 'U32.add': 2,
    'U64.shr': 2, 'Usize.sub': 1, 'Usize.shl': 1, 'U16.add': 1,  # startup: the PID tag shift and the published byte
    # `compress_parents_parallel`: the odd child's output offset and count; `StackVec::push`: the length.
})


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs(root):
    files = [Path(n) for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs',
                               'threads/Cargo.toml', 'test_vectors/Cargo.toml')]
    for folder in ('src', 'build', 'c', 'version', API):
        files += [p.relative_to(root) for p in (root / folder).rglob('*') if p.is_file() and
                  p.suffix in ('.rs', '.toml', '.S', '.lean', '.py') and 'target' not in p.relative_to(root).parts]
    files += [SPEC / 'Blake3.lean', SPEC / 'Theorems.lean', *map(Path, block.X86_NATIVE)]
    return {str(p): digest(root / p) for p in sorted(set(files))}


def clean_config(root):
    for k, v in os.environ.items():
        if (k.startswith(('CARGO_PROFILE_', 'CARGO_BUILD_RUST', 'CARGO_ENCODED_RUST')) or
                k.startswith('CARGO_TARGET_') and k.endswith('_RUSTFLAGS') or
                k in ('RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'RUSTC_BOOTSTRAP')):
            assert not v, 'unexpected compiler override: ' + k
    home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
    for config in [home, *(p / '.cargo' for p in (root, *root.parents))]:
        assert not any((config / n).exists() for n in ('config', 'config.toml')), 'unexpected Cargo override'
    assert not any((root / n).exists() for n in ('rust-toolchain', 'rust-toolchain.toml'))


def compiler(trace, sysroot, work, target):
    cmd, = [s for s in trace.splitlines() if 'Running `' in s and '--crate-name blake3_servil_core ' in s]
    driver, rustc, *args = shlex.split(cmd.split('Running `', 1)[1].removesuffix('`'))
    driver, rustc = Path(driver), Path(rustc)
    assert driver.name == 'charon-driver' and rustc.resolve() == (sysroot / 'bin/rustc').resolve()
    assert 'src/lib.rs' in args and args[args.index('--target') + 1] == target and '--test' not in args
    if sys.platform == 'darwin':
        lib, = (sysroot / 'lib').glob('librustc_driver-*.dylib')
        for tool in (driver, rustc):
            deps = subprocess.check_output(['otool', '-L', tool], text=True, timeout=8)
            assert any(line.split()[0].endswith(lib.name) for line in deps.splitlines() if line.strip())
        lib_env = {'DYLD_LIBRARY_PATH': str(lib.parent)}
    else:
        lib, = (sysroot / 'lib').glob('librustc_driver-*.so')
        for tool in (driver, rustc):
            deps = subprocess.check_output(['ldd', str(tool)], text=True, timeout=8)
            assert any(lib.name in line for line in deps.splitlines() if line.strip())
        lib_env = {'LD_LIBRARY_PATH': str(lib.parent)}
    ver = subprocess.check_output([driver, rustc, '-Vv'], text=True, timeout=8, env=os.environ | lib_env)
    assert 'commit-hash: ' + RUST in ver
    return dict(driver=digest(driver), rustc=digest(rustc), library=digest(lib), version=ver,
                args=[a.replace(str(work), '$BUILD') for a in args])


def degree_name(funs, dev):
    """`compress_parents_parallel`'s parameter `platform` shadows the module of the constant it
    reads. Qualify that constant; change nothing else."""
    header = b'def compress_parents_parallel\n'
    assert funs.count(header) == 1
    before, _, rest = funs.partition(header)
    body, sep, after = rest.partition(b'\n\n')
    name = b' platform.MAX_SIMD_DEGREE'
    assert body.count(name) == (2 if dev else 1), body.count(name)
    bound = before + header + body.replace(name, b' actual_api.platform.MAX_SIMD_DEGREE') + sep + after
    assert bound.replace(b' actual_api.platform.MAX_SIMD_DEGREE', name) == funs
    return bound


def bind(raw, gen, diagnostics, profile, target, original):
    llbc = json.loads((raw / 'api.llbc').read_bytes())
    tr = json.loads((raw / 'translation.json').read_bytes())
    crate = llbc['translated']
    assert not llbc['has_errors'] and tr['charon_version'] == llbc['charon_version'] == '0.1.341'
    assert tr['aeneas_version'] == AENEAS and crate['preset'] == 'Aeneas'
    assert tr['crate'] == crate['crate_name'] == 'blake3_servil_core'
    tinfo, = crate['target_information']
    assert tinfo['key'] == target and tinfo['value']['is_little_endian'] and tinfo['value']['target_pointer_size'] == 8
    dev = profile == 'dev'
    assert crate['runtime_checks'] == dict(ub_checks=dev, overflow_checks=dev, contract_checks=False)

    opaque = {d['def_id']: d['lean_name'] for d in tr['functions'] if d['is_opaque'] and d['is_local']}
    names = set(OPAQUE.values()) | block.EXTERNS.keys()
    assert set(opaque.values()) == names and len(opaque) == len(names), (set(opaque.values()), names)
    local = [d for d in crate['fun_decls'] if d and d['item_meta']['is_local']]
    # The two libc calls of the startup wait are unlinked externs, as on Arm64.
    assert {d['def_id']: d['body'] for d in local if 'Structured' not in d['body']} == {
        i: {'Extern': {'symbol': block.EXTERNS[name], 'definition': 'Unlinked'}} if name in block.EXTERNS else 'Opaque'
        for i, name in opaque.items()}
    assert {d['lean_name'] for d in tr['functions'] if d['is_opaque']} == MODELS | set(OPAQUE.values())
    assert {p.name for p in raw.glob('*.lean')} == {
        'Funs.lean', 'Types.lean', 'FunsExternal_Template.lean', 'TypesExternal_Template.lean'}
    block.storage(raw, tr)
    clean = re.sub(r'\x1b\[[0-9;]*m', '', diagnostics)
    warnings = [s for s in clean.splitlines() if s.startswith('[Warn')]
    assert len(warnings) == 1 and "information for item 'zip'" in warnings[0] and '[Error' not in clean

    funs = (raw / 'Funs.lean').read_bytes()
    assert funs.count(b'Iterator.zip.trait_default') == 3
    assert funs.count(b'Zip.Insts.CoreIterTraitsIteratorIteratorPair.next') == 3
    bound = block.bind_shift(block.services(funs, arm=False), not crate['runtime_checks']['overflow_checks'])
    bound = degree_name(bound, dev)
    (gen / 'Api').mkdir()
    (gen / 'Api/Types.lean').write_bytes((raw / 'Types.lean').read_bytes())
    (gen / 'Api/Funs.lean').write_bytes(bound)

    template = (raw / 'FunsExternal_Template.lean').read_text()
    (gen / 'Signatures.lean').write_text(block.signatures(template, funs, MODELS | set(LOCAL_MODELS.values()), CUTS, PENDING, HOT))
    # No implicit destruction. All other symbols must reach the export.
    drops = [d for d in tr['functions'] if d['lean_name'] in block.DROPS]
    assert sorted(d['lean_name'] for d in drops) == sorted(block.DROPS)
    assert all(d['is_local'] and d['is_opaque'] and d['lean_file'] == 'FunsExternal_Template.lean' for d in drops)
    functions = [('actual_api.' if d['is_opaque'] else '') + d['lean_name'].replace('«initialize»', 'initialize')
                 for d in tr['functions'] if d['lean_name'] not in block.DROPS]
    return dict(checks=crate['runtime_checks'], models=sorted(MODELS), roots=ROOTS, unused=sorted(block.DROPS),
                captured=block.source_files(crate, original, arm=False),
                cuts=sorted(CUTS.values()), functions=functions, warning='zip',
                raw={p.name: digest(p) for p in raw.iterdir() if p.is_file()})


def profile_delta(checked, release):
    """Verify the exact dev->release lowering delta: wrapping arithmetic + the
    single `debug_assert_eq!(self.counter, 0)` in `hasher::Output::root_hash`."""
    def norm(text):
        out = []
        for line in text.splitlines():
            s = line.strip()
            if out and out[-1].endswith(' ←'):
                # A binding the printer wrapped in one profile only.
                out[-1] += ' ' + s
            elif s.startswith('then let '):
                out.append('then')
                out.append(s.removeprefix('then '))
            else:
                out.append(s)
        return out
    dev_all = norm(checked)
    # `2 * MAX_SIMD_DEGREE` in `compress_parents_parallel` is a constant product. `dev` keeps its overflow
    # check as a discarded checked product beside the wrapping one that both profiles use.
    constant = 'let _ ← 2#usize * platform.MAX_SIMD_DEGREE'
    dev_lines = [s for s in dev_all if s not in ('massert (self.counter = 0#u64)', constant)]
    rel_lines = norm(release)
    assert dev_all.count('massert (self.counter = 0#u64)') == 1, 'expected exactly one debug_assert in Output::root_hash'
    assert dev_all.count(constant) == 1 and constant not in rel_lines, 'expected exactly one checked constant product'
    seen = Counter()
    for before, after in zip(dev_lines, rel_lines, strict=True):
        if before == after:
            continue
        m = re.fullmatch(r'((?:let \w+ ← )?lift|ok) \(Std\.(U\w+)\.wrapping_(\w+) (\S+) (\S+)\)', after)
        assert m, (before, after)
        prefix, ty, op, x, y = m.groups()
        symbol = {'sub': '-', 'mul': '*', 'shl': '<<<', 'add': '+', 'shr': '>>>'}[op]
        assign = prefix.removesuffix('lift') if prefix != 'ok' else ''
        assert before == f'{assign}{x} {symbol} {y}', (before, after)
        seen[f'{ty}.{op}'] += 1
    assert seen == LOWERINGS, f'review profile lowering changes: {seen}'


def check(work, profile, target):
    start = time.monotonic()
    print(f'[{target}] Cargo profile: {profile}', flush=True)
    work.mkdir()
    raw, gen, obj, log, tmp = [work / n for n in ('raw', 'gen', 'obj', 'log', 'tmp')]
    for d in (raw, gen, obj, log, tmp):
        d.mkdir()
    root = work / 'source'
    clean_config(ROOT)
    clean_config(root)
    original = inputs(ROOT)
    for n in ('src', 'build', 'c', 'version', 'threads', 'test_vectors', str(API), str(SPEC)):
        shutil.copytree(ROOT / n, root / n, symlinks=True, ignore=shutil.ignore_patterns(
            '.git', 'target', '__pycache__', '.lake', '*.olean*'))
    evidence = [n for n in block.X86_NATIVE if n.startswith('tools/')]
    for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs', *evidence):
        (root / n).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / n, root / n)
    shutil.copyfile(root / 'tools/release/Cargo.lock', root / 'Cargo.lock')
    assert inputs(root) == original
    block.reviewed(root, original, arm=False)
    assert digest(root / SPEC / 'Blake3.lean') == REFERENCE
    assert digest(root / SPEC / 'Theorems.lean') == THEOREMS_REF

    lean = Path(os.environ['LEANBIN']).resolve()
    prelude = Path(os.environ['AEB']).resolve()
    libs = [p / '.lake/build/lib/lean' for p in (prelude, *sorted((prelude / '.lake/packages').iterdir()))]
    assert (libs[0] / 'Aeneas.olean').is_file()
    env = os.environ | dict(
        LEAN_PATH=os.pathsep.join(map(str, [obj, *libs])), LEAN_NUM_THREADS='2',
        RUSTUP_AUTO_INSTALL='0', CARGO_NET_OFFLINE='true', CARGO_TARGET_DIR=str(work / 'cargo'),
        CARGO_INCREMENTAL='0', CARGO_BUILD_JOBS='2', TMPDIR=str(tmp))
    for k in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        env.pop(k, None)

    def run(tag, command, cwd=root, export=None):
        report = log / (tag.replace('/', '-') + '.log')
        with report.open('xb') as f:
            out = export.open('xb') if export else f
            try:
                result = subprocess.run(['timeout', '-k', '2s', '60s', *command], cwd=cwd, env=env,
                                        stdout=out, stderr=f, timeout=65)
            finally:
                out.close()
        msg = report.read_text()
        print(f'{tag}: exit {result.returncode}', flush=True)
        if result.returncode:
            excerpt = msg.split('⊢', 1)
            detail = msg[:240] + '\n⊢' + excerpt[1][:1750] if len(excerpt) == 2 else msg[-2200:]
            sys.exit(f'{report}:\n{detail}')
        return msg

    assert RUST in run('rustc', ['rustc', '-Vv'])
    assert LEAN in run('lean', [lean / 'lean', '--version'])
    assert AENEAS in run('version', ['aeneas', '-version'])
    llbc = raw / 'api.llbc'
    cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', llbc]
    for flag, items in (('--start-from', ROOTS), ('--opaque', OPAQUE)):
        for item in items:
            cmd += [flag, 'crate::' + item]
    opts = ['--release'] if profile == 'release' else []
    sysroot = Path(run('sysroot', ['rustc', '--print', 'sysroot']).strip())
    trace = run('charon', cmd + ['--', '--lib', *opts, '--locked', '--target', target, '-v'])
    rust = compiler(trace, sysroot, work, target)
    diagnostics = run('aeneas', [
        'aeneas', '-backend', 'lean', '-dest', raw, '-namespace', 'actual_api',
        '-split-files', '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods', llbc])
    interface = bind(raw, gen, diagnostics, profile, target, original)
    (gen / 'ChunkSteps.lean').write_bytes(c1.lean().encode())
    sources = {}
    for name in MODULES:
        if name in ('Blake3', 'Theorems'):
            cwd = root / SPEC
        elif name in ('Api/Types', 'Api/Funs', 'Signatures', 'ChunkSteps'):
            cwd = gen
        elif name in X86_OWN:
            cwd = root / X86
        else:
            cwd = root / API
        output = obj / (name + '.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        sources[name] = digest(cwd / (name + '.lean'))
        msg = run(name, [lean / 'lean', '-s', '192000', '-Dweak.linter.concreteInstances=false',
                         '-DwarningAsError=true', '-o', output, name + '.lean'], cwd)
        if name == 'Claims':
            print(msg, end='')
            lines = msg.splitlines()
            assert len(lines) == len(CLAIMS)
            for line, claim in zip(lines, CLAIMS, strict=True):
                m = re.fullmatch(rf"'{re.escape(claim)}' depends on axioms: \[([^\]]*)\]", line)
                assert m, f'unexpected axiom line: {line}'
                ax = {a.strip() for a in m.group(1).split(',') if a.strip()}
                assert ax <= {'propext', 'Classical.choice', 'Quot.sound'}, f'disallowed axioms on {claim}: {ax}'

    run('fixture-build', ['rustc', '--edition=2024', '-Dwarnings',
                          *(['-O'] if profile == 'release' else []), 'fixture.rs', '-o', work / 'fixture'], root / API)
    expected = run('fixture-rust', [work / 'fixture'])
    actual = run('fixture-lean', [lean / 'lean', '-DwarningAsError=true', '--run', 'Compare.lean'], root / API)
    assert actual == expected and len(expected.splitlines()) == 380, 'compare the two fixture logs'

    proof = work / 'proof.ndjson'
    assert not run('export', [lean / 'leanexport', 'Claims', '--', *CLAIMS], work, proof)
    terms = replay(proof, digest(proof), CLAIMS, REQUIRED + interface['functions'])
    assert inputs(root) == original == inputs(ROOT)
    assert digest(root / 'Cargo.lock') == original['tools/release/Cargo.lock']
    result = dict(profile=profile, target=target, compiler=rust, extraction=interface, inputs=original,
                  assumptions=CLAIMS, native_evidence=NATIVE,
                  sources=sources, proof=terms, fixtures=dict(rows=380, sha256=sha256(actual.encode()).hexdigest()),
                  seconds=round(time.monotonic() - start, 3))
    (work / 'checked.json').write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    print(profile, 'kernel accepted', terms['sha256'], result['seconds'], 's', flush=True)
    return result


def both(output, target=DEFAULT_TARGET):
    assert target in ALLOWED_TARGETS, f'unsupported target {target!r}; choose from {ALLOWED_TARGETS}'
    assert not output.is_relative_to(ROOT), 'use a new directory outside the repository'
    output.mkdir()
    a, b = (check(output / p, p, target) for p in ('dev', 'release'))
    assert a['inputs'] == b['inputs']
    assert a['extraction']['captured'] == b['extraction']['captured']
    assert a['extraction']['functions'] == b['extraction']['functions'] and a['fixtures'] == b['fixtures']
    assert all(b['sources'][n] == h for n, h in a['sources'].items() if n != 'Api/Funs')
    profile_delta(*[(output / p / 'raw/Funs.lean').read_text() for p in ('dev', 'release')])
    assert a['proof']['definitions'] == b['proof']['definitions']
    exports = {d['profile']: {k: d['proof'][k] for k in ('sha256', 'size')} for d in (a, b)}
    policy = dict(format=1, target=target, claims=CLAIMS, definitions=a['proof']['definitions'],
                  exports=exports, axioms=a['proof']['axioms'], native_evidence=NATIVE)
    (output / 'passed.json').write_text(json.dumps(policy, indent=2) + '\n')
    labels = sorted({s for assumptions in CLAIMS.values() for s in assumptions})
    print(f'[{target}] Both profiles: {len(CLAIMS)} source statements checked. No binary claim.')
    print('External hypotheses:', labels, '| Native evidence:', NATIVE)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    target = sys.argv[2] if len(sys.argv) == 3 else DEFAULT_TARGET
    both(Path(sys.argv[1]).resolve(), target)
