"""Check both Cargo translations (`dev` and `release`) for BLAKE3-Servil's
streaming `ChunkState`, `Output`, and seekable XOF `OutputReader` APIs on x86-64:

    python3 -I -B tools/verify/api/stream_check.py NEW_DIRECTORY [TARGET]

Proves 35 source statements across `dev` and `release` against C2SP `Blake3.lean`,
including arbitrary-split `ChunkState::update` invariance (`0..=1024` B),
`OutputReader::fill` arbitrary seek/split XOF equivalence (`0..2^64-1` B),
cache coherence, and exact `BLAKE3#423` past-end wraparound refusal.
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
STREAM = API / 'stream'
sys.path.insert(0, str(ROOT / API))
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
    'throughput::left_len',
    'tree::left_len',
    'hasher::ChunkState::new',
    'hasher::ChunkState::count',
    'hasher::ChunkState::start_flag',
    'hasher::ChunkState::update',
    'hasher::ChunkState::output',
    'hasher::ChunkState::saturate_count',
    'hasher::ones',
    'hasher::subtree_len',
    'hasher::parent_output',
    'hasher::Output::chaining_value',
    'hasher::Output::root_bytes',
    'hasher::Output::root_hash',
    'hasher::Output::root_output_block',
    'OutputReader::new',
    'OutputReader::position',
    'OutputReader::remaining',
    'OutputReader::set_position',
    'OutputReader::fill',
]
CUTS = {
    'platform::wide_avx512': 'platform.wide_avx512',
    'sse41::compress_in_place': 'sse41.compress_in_place',
    'avx512::compress_in_place': 'avx512.compress_in_place',
    'sse41::compress_xof': 'sse41.compress_xof',
    'avx512::compress_xof': 'avx512.compress_xof',
    'platform::_::xof_many': 'platform.Platform.xof_many',
}
CHUNKS = 'core.slice.iter.ChunksExactMut'
MODELS = {
    'core.slice.Slice.chunks_exact_mut',
    CHUNKS + '.Insts.CoreIterTraitsIteratorIteratorMutASlice.next',
    'U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from',
    'U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from',
    'Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from',
    'core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt',
    'core.ops.range.RangeInclusive.contains',
    'core.num.U64.wrapping_neg',
    'core.num.U64.count_ones',
}

STREAM_OWN = {'Api/Block', 'Api/FunsExternal', 'Kernel', 'Chunk', 'Xof', 'Extra', 'Claims'}
X86_SHARED = {'ScalarCompress'}
MODULES = (
    'Api/TypesExternal Api/Types Api/Block Api/FunsExternal Api/Funs Signatures '
    'Blake3 Theorems Checked Split Walk/Cut Walk/Chunks Walk/Codec Window Bytes Chaining ScalarCompress Kernel Chunk Xof Extra Claims'
).split()

NATIVE = 'not run here; run prove_x86.py, prove_output.py, prove_output8.py separately'
CLAIMS = {
    'Split.left_len': [],
    'Split.walk': [],
    'X86Scalar.compress_eq': [],
    'Stream.host_consistent': [],
    'Stream.compress_ok': ['C1'],
    'Stream.compress_xof_ok': ['C_xof'],
    'Stream.compress_xof_too_long': [],
    'Stream.le_bytes_ok': [],
    'Stream.Chunk.new_spec': [],
    'Stream.Chunk.count_spec': [],
    'Stream.Chunk.compress_blocks_spec': ['C1'],
    'Stream.Chunk.update_overflow_refused': [],
    'Stream.Chunk.update_spec': ['C1'],
    'Stream.Chunk.output_spec': [],
    'Stream.Chunk.chaining_value_spec': ['C1'],
    'Stream.Chunk.root_bytes_spec': ['C1'],
    'Stream.Chunk.streaming_split_invariant': ['C1'],
    'Stream.Xof.xofWindow_eq_c2sp': [],
    'Stream.Xof.new_spec': [],
    'Stream.Xof.position_spec': [],
    'Stream.Xof.remaining_spec': [],
    'Stream.Xof.set_position_spec': [],
    'Stream.Xof.root_output_block_spec': ['C_xof'],
    'Stream.Xof.fill_one_block_spec': ['C_xof'],
    'Stream.Xof.fill_past_end_refused': [],
    'Stream.Xof.fill_spec': ['C_xof'],
    'Stream.Xof.streaming_split_invariant': ['C_xof'],
    'Stream.Extra.ones_spec': [],
    'Stream.Extra.subtree_len_spec': [],
    'Stream.Extra.saturate_count_spec': [],
    'Stream.Extra.saturate_count_assert': [],
    'Stream.Extra.parent_output_spec': [],
    'Stream.Extra.parent_output_chaining_value': ['C1'],
    'Stream.Extra.parent_output_root_bytes': ['C1'],
    'Stream.Extra.parent_output_xof_spec': ['C_xof'],
}
REQUIRED = ['Blake3.' + n for n in ('BLAKE3_COMPRESS', 'blake3', 'chunkNode', 'parentNode', 'output', 'wordsLE', 'bytesLE')]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs(root):
    files = [Path(n) for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs',
                               'threads/Cargo.toml', 'test_vectors/Cargo.toml')]
    for folder in ('src', 'build', 'c', 'version', API):
        files += [p.relative_to(root) for p in (root / folder).rglob('*') if p.is_file() and
                  p.suffix in ('.rs', '.toml', '.S', '.lean', '.py') and 'target' not in p.relative_to(root).parts]
    files += [SPEC / 'Blake3.lean', SPEC / 'Theorems.lean']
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


def bind(raw, gen, diagnostics, profile, target):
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
    assert set(opaque.values()) == set(CUTS.values()) and len(opaque) == len(CUTS), (set(opaque.values()), set(CUTS.values()))
    local = [d for d in crate['fun_decls'] if d and d['item_meta']['is_local']]
    assert all(d['body'] == 'Opaque' or 'Structured' in d['body'] for d in local)
    assert set(opaque) == {d['def_id'] for d in local if d['body'] == 'Opaque'}
    assert {d['lean_name'] for d in tr['functions'] if d['is_opaque']} == MODELS | set(CUTS.values())
    assert {p.name for p in raw.glob('*.lean')} == {
        'Funs.lean', 'Types.lean', 'FunsExternal_Template.lean', 'TypesExternal_Template.lean'}
    assert [d['lean_name'] for d in tr['types'] if d['lean_file'] == 'TypesExternal_Template.lean'] == [CHUNKS]
    clean = re.sub(r'\x1b\[[0-9;]*m', '', diagnostics)
    warnings = [s for s in clean.splitlines() if s.startswith('[Warn')]
    assert len(warnings) == 1 and "information for item 'zip'" in warnings[0] and '[Error' not in clean

    funs = (raw / 'Funs.lean').read_bytes()
    assert funs.count(b'Iterator.zip.trait_default') == 1
    assert funs.count(b'Zip.Insts.CoreIterTraitsIteratorIteratorPair.next') == 1
    ns, host = b'namespace actual_api\n', b'variable [host : Runtime]\n'
    assert funs.count(ns) == 1
    bound = funs.replace(ns, ns + host)
    assert bound.replace(host, b'') == funs
    (gen / 'Api').mkdir()
    (gen / 'Api/Types.lean').write_bytes((raw / 'Types.lean').read_bytes())
    (gen / 'Api/Funs.lean').write_bytes(bound)

    template = (raw / 'FunsExternal_Template.lean').read_text()
    examples = ['import Api.Funs', 'open Aeneas Aeneas.Std Result actual_api',
                'example (T : Type) : Type := actual_api.' + CHUNKS + ' T']
    seen = set()
    for name, sig in re.findall(r'^axiom\s+([\w.]+)(.*?)(?=\n\n|\Z)', template, re.M | re.S):
        assert name not in seen
        seen.add(name)
        ext = name in CUTS.values()
        args = (' r' if ext else '') + ''.join(' ' + v for v in re.findall(r'[({](\w+)\s*:\s+', sig))
        examples.append('example' + (' (r : Runtime)' if ext else '') + sig.rstrip() +
                        ' := @actual_api.' + name + args)
    assert seen == MODELS | set(CUTS.values()) and len(seen) == template.count('axiom')
    (gen / 'Signatures.lean').write_text('\n'.join(examples) + '\n')

    functions = [('actual_api.' if d['is_opaque'] else '') + d['lean_name'] for d in tr['functions']]
    return dict(checks=crate['runtime_checks'], models=sorted(MODELS), roots=ROOTS,
                cuts=sorted(CUTS.values()), functions=functions, warning='zip',
                raw={p.name: digest(p) for p in raw.iterdir() if p.is_file()})


def check(work, profile, target):
    start = time.monotonic()
    print(f'[stream/{target}] Cargo profile: {profile}', flush=True)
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
    for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs'):
        (root / n).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / n, root / n)
    shutil.copyfile(root / 'tools/release/Cargo.lock', root / 'Cargo.lock')
    assert inputs(root) == original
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
            detail = msg[:300] + '\n⊢' + excerpt[1][:2000] if len(excerpt) == 2 else msg[-2600:]
            sys.exit(f'{report}:\n{detail}')
        return msg

    assert RUST in run('rustc', ['rustc', '-Vv'])
    assert LEAN in run('lean', [lean / 'lean', '--version'])
    assert AENEAS in run('version', ['aeneas', '-version'])

    llbc = raw / 'api.llbc'
    cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', llbc]
    for flag, items in (('--start-from', ROOTS), ('--opaque', CUTS)):
        for item in items:
            cmd += [flag, 'crate::' + item]
    opts = ['--release'] if profile == 'release' else []
    sysroot = Path(run('sysroot', ['rustc', '--print', 'sysroot']).strip())
    trace = run('charon', cmd + ['--', '--lib', *opts, '--locked', '--target', target, '-v'])
    rust = compiler(trace, sysroot, work, target)
    diag = run('aeneas', [
        'aeneas', '-backend', 'lean', '-dest', raw, '-namespace', 'actual_api',
        '-split-files', '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods', llbc])
    interface = bind(raw, gen, diag, profile, target)
    sources = {}
    for mod in MODULES:
        if mod in ('Blake3', 'Theorems'):
            cwd = root / SPEC
        elif mod in ('Api/Types', 'Api/Funs', 'Signatures'):
            cwd = gen
        elif mod in STREAM_OWN:
            cwd = root / STREAM
        elif mod in X86_SHARED:
            cwd = root / X86
        else:
            cwd = root / API
        out = obj / (mod + '.olean')
        out.parent.mkdir(parents=True, exist_ok=True)
        sources[mod] = digest(cwd / (mod + '.lean'))
        msg = run(mod, [lean / 'lean', '-s', '192000', '-Dweak.linter.concreteInstances=false',
                        '-DwarningAsError=true', '-o', out, mod + '.lean'], cwd)
        if mod == 'Claims':
            print(msg, end='', flush=True)
            lines = msg.splitlines()
            assert len(lines) == len(CLAIMS), (len(lines), len(CLAIMS))
            for line, claim in zip(lines, CLAIMS, strict=True):
                m = re.fullmatch(rf"'{re.escape(claim)}' depends on axioms: \[([^\]]*)\]", line)
                assert m, f'unexpected axiom line: {line}'
                ax = {a.strip() for a in m.group(1).split(',') if a.strip()}
                assert ax <= {'propext', 'Classical.choice', 'Quot.sound'}, f'disallowed axioms on {claim}: {ax}'

    proof = work / 'proof.ndjson'
    assert not run('export', [lean / 'leanexport', 'Claims', '--', *CLAIMS], work, proof)
    replayed = replay(proof, digest(proof), list(CLAIMS), REQUIRED + interface['functions'])
    assert replayed['lean'] == {'version': '4.36.0', 'githash': LEAN}
    assert inputs(root) == original == inputs(ROOT)
    assert digest(root / 'Cargo.lock') == original['tools/release/Cargo.lock']
    meta = dict(target=target, profile=profile, compiler=rust, inputs=original,
                extraction=interface, assumptions=CLAIMS, native_evidence=NATIVE,
                sources=sources, proof=replayed, elapsed_seconds=round(time.monotonic() - start, 3))
    (work / 'checked.json').write_text(json.dumps(meta, indent=2, sort_keys=True) + '\n')
    print(f'{profile} kernel accepted {replayed["sha256"]} {meta["elapsed_seconds"]} s', flush=True)
    return meta


def both(output, target):
    assert not output.is_relative_to(ROOT) and target in ALLOWED_TARGETS
    output.mkdir()
    a, b = (check(output / p, p, target) for p in ('dev', 'release'))
    assert a['inputs'] == b['inputs'] and a['proof']['sha256'] != b['proof']['sha256']
    summary = dict(format=1, target=target, axioms=a['proof']['axioms'], claims=list(CLAIMS),
                   hypotheses=CLAIMS, native=NATIVE, definitions=REQUIRED,
                   exports={p: m['proof'] for p, m in (('dev', a), ('release', b))})
    (output / 'passed.json').write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
    print(f'[stream/{target}] Both profiles: {len(CLAIMS)} source statements checked. No binary claim.')
    hyps = sorted(set().union(*CLAIMS.values()))
    print(f'External hypotheses: {hyps} | Native evidence: {NATIVE}')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (2, 3):
        sys.exit('Usage: python3 -I -B stream_check.py NEW_DIRECTORY [TARGET]')
    target = sys.argv[2] if len(sys.argv) == 3 else DEFAULT_TARGET
    both(Path(sys.argv[1]).resolve(), target)
