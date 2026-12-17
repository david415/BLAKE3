"""Check both Cargo translations, including the concrete serial adapter. See README.md.

    python3 -I -B tools/verify/api/check.py NEW_DIRECTORY

Never reads cached project Lean files or changes the source tree. This is
a source proof, not a statement about a compiled object or a linked binary.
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
sys.path[:0] = [str(ROOT/API), str(ROOT/API.parent)]
import block
import c1
import hot
from certificate import replay
SPEC = Path('c2sp/BLAKE3')
REFERENCE = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
TARGET = 'aarch64-apple-darwin'
RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AENEAS = 'nightly-2026.12.12-b89ab1e'
ROOTS = block.ROOTS + ['tree::wide', 'tree::root_children', 'tree::hash', 'throughput::Cv::at',
                       'throughput::LastCv::at', 'throughput::Cv::unset', 'throughput::TreeHasher::root_hash',
                       'hash_serial_on', 'ffi_packed::run_packed_aarch64', 'throughput::TreeHasher::hash',
                       'initialize'] + block.ENTRY
MODELS = block.MODELS | {'Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from',
                        'core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt', 'core.ops.range.RangeInclusive.contains'}
MODULES = ('Api/TypesExternal Api/Types Api/Block Api/Scratch Api/FunsExternal Api/Funs Signatures Blake3 Theorems '
           'Checked Dispatch Split Walk/Cut Walk/Chunks Walk/Codec Walk/Contract Walk/Steps Walk/Wide Walk/Children '
           'Walk/Hash Walk/Model Window Bytes Chaining Key Initial Publication Kernel Encode Packed Public BlockClaims '
           'Root/Place Root/Last Root/Parent Root/Join Hot ChunkInput ChunkProgram ChunkSteps ChunkKernel '
           'Backend HashRoute HashAll Tweak Route Entry Short Initialize Flow FlowCheck Claims').split()
# External correctness hypotheses, not ordinary domain conditions on inputs.
CLAIMS = {'Split.left_len': [], 'Split.walk': [], 'Split.refused': []}
NATIVE = ('not run here: prove_hybrid.py c1 c1u for scalar kernels, prove_packed_aarch64.py for selected '
          'packed kernel cases. Neither proves Tweak.Groups or the dispatch callbacks.')
CLAIMS['Walk.shortcut'] = []
for name in ('wide','finish','children','root_children','hash'):
    CLAIMS['Walk.'+name] = ['Walk.Laws']
CLAIMS.update({'Walk.realized': [], 'Walk.five': []})
CLAIMS.update(block.CLAIMS)
CLAIMS.update({'Tweak.realized': [], 'Tweak.finish': ['C1'], 'Tweak.bad_width': [],
               'Tweak.mismatch': ['Ready','HashAll.Available'], 'Tweak.many': ['Ready','HashAll.Available','C1','Tweak.Groups'],
               'Tweak.xof': ['Ready','HashAll.Available','C1','Tweak.Groups']})
CLAIMS.update({'Dispatch.realized': [], 'Dispatch.coverage': ['Dispatch.Laws']})
CLAIMS.update({'Top.place': [], 'Top.invalid': [], 'Top.last': [], 'Top.check': [], 'Top.unset': [],
               'Top.compatible': [], 'Top.parent': ['C1u'], 'Top.join': ['Ready','C1u'],
               'Top.rebuild': ['Ready','C1u'], 'Top.configured': ['Ready','C1u','DomainOf']})
PATH_CHECKS = tuple('HotFlow.checked'+label for label in hot.READERS)
FEWER_AXIOMS = {'ChunkProgram.checked': 'propext', 'Dispatch.realized': 'propext, Quot.sound',
                'ChunkInput.range': 'propext, Quot.sound', 'Launch.owner_value': 'propext, Quot.sound'}
CLAIMS.update({name: [] for name in PATH_CHECKS})
CLAIMS.update({'Hot.realized': [], 'Hot.arguments': [], 'Hot.too_long': [], 'Hot.route': [],
               'Hot.single': ['C1out'], 'Hot.hash': ['Ready','C1out'], 'Hot.same': ['Ready','C1out','C1'],
               'Hot.receiver': ['DomainOf'], 'Hot.configured': ['Ready','C1out','DomainOf']})
CLAIMS.update({'ChunkInput.'+name: [] for name in ('cover','range','used_val','arguments','refused')})
CLAIMS.update({'ChunkProgram.checked': [], 'ChunkKernel.agreement': [], 'ChunkKernel.calls_iff': []})
ORDINARY, UNROLLED = 'ChunkKernel.Calls false', 'ChunkKernel.Calls true'
CLAIMS.update({'ChunkKernel.one': [UNROLLED], 'ChunkKernel.value': [], 'ChunkKernel.child': [UNROLLED],
               'ChunkKernel.ordinary': [ORDINARY], 'ChunkKernel.unrolled': [UNROLLED]})
CLAIMS.update({'Backend.degree': [], 'Backend.parent': ['C1'], 'Backend.chunkArgs': [], 'Backend.chunk': [ORDINARY],
               'Backend.serial': ['C1',ORDINARY+' if length <= 1024','Walk.Batches'], 'Backend.witness': []})
CLAIMS.update({'HashRoute.medium': [], 'HashRoute.children': ['pair result'], 'HashRoute.serial': ['Ready']})
CLAIMS.update({'HashAll.one': ['Ready',UNROLLED], 'HashAll.one_plain': ['Ready',UNROLLED],
               'HashAll.same': ['Ready',UNROLLED,ORDINARY],
               'HashAll.two': ['Ready','HashAll.Pairs','C1u'],
               'HashAll.many': ['Ready','HashAll.Available','C1','Walk.Batches'], 'HashAll.realized': [],
               'HashAll.hash': ['HashAll.Inputs'], 'HashAll.configured': ['HashAll.Inputs','DomainOf'],
               'HashAll.plain': ['HashAll.Inputs'], 'HashAll.keyed': ['HashAll.Inputs'],
               'HashAll.prepared': ['HashAll.Inputs'], 'HashAll.derive': ['HashAll.Inputs','context_key']})
CLAIMS['Serial.local_turn'] = []
for name in ('short', 'plain_short', 'keyed_short', 'derive_short'):
    CLAIMS['Serial.'+name] = ['Ready', ORDINARY]
CLAIMS.update({'Launch.'+name: [] for name in ('initial', 'tags', 'replace', 'inspected', 'published', 'premature',
              'owner_value', 'slow', 'record_step', 'first', 'reused', 'too_early')})
CLAIMS['Launch.short'] = [ORDINARY]
CLAIMS.update(block.entry_claims(arm=True))
REQUIRED = ['Blake3.'+n for n in ('BLAKE3_COMPRESS', 'blake3', 'keyed_hash', 'hash', 'derive_key', 'leftCount', 'tree.go')]
REQUIRED += block.ENTRY_DEFS + ['Launch.invoke', 'Launch.expected', 'Launch.cold', 'Launch.warm',
                                'actual_api.initialize', 'actual_api.platform.Platform.detect']
REQUIRED += ['HotFlow.'+n+label for label in hot.READERS for n in ('original','separated')]
REQUIRED += ['HotFlow.execute', 'HotFlow.run', 'Hot.C1out', 'Hot.padded', 'Hot.token', 'Hot.call',
             'actual_api.PrefixPtr.source', 'Blake3.chunkNode', 'Stream.Chunk.chainBlocks',
             'ChunkInput.length', 'ChunkInput.whole', 'ChunkInput.suffix', 'ChunkInput.last', 'ChunkInput.used',
             'ChunkProgram.programs', 'ChunkProgram.step', 'ChunkProgram.run', 'ChunkKernel.target',
             'ChunkKernel.compress', 'ChunkKernel.Calls', 'ChunkKernel.finish', 'HashAll.Pairs', 'HashAll.Available']
LOWERINGS = Counter({'U64.sub': 2, 'U32.sub': 3, 'U64.shl': 7, 'U64.mul': 2, 'U64.shr': 2, 'U16.add': 1,
                     'Usize.mul': 8, 'Usize.add': 5, 'Usize.sub': 5, 'U64.add': 4, 'U32.add': 1})


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs(root):
    files = [Path(n) for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs',
                              'threads/Cargo.toml', 'test_vectors/Cargo.toml')]
    for folder in ('src', 'build', 'c', 'version', API):
        files += [p.relative_to(root) for p in (root/folder).rglob('*') if p.is_file() and
                  p.suffix in ('.rs', '.toml', '.S', '.lean', '.py') and 'target' not in p.relative_to(root).parts]
    files += [SPEC/'Blake3.lean', SPEC/'Theorems.lean', *map(Path, block.NATIVE)]
    return {str(p): digest(root/p) for p in sorted(set(files))}


def clean_config(root):
    for k, v in os.environ.items():
        if (k.startswith(('CARGO_PROFILE_', 'CARGO_BUILD_RUST', 'CARGO_ENCODED_RUST')) or
                k.startswith('CARGO_TARGET_') and k.endswith('_RUSTFLAGS') or
                k in ('RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'RUSTC_BOOTSTRAP')):
            assert not v, 'unexpected compiler override: '+k
    home = Path(os.environ.get('CARGO_HOME', Path.home()/'.cargo'))
    for config in [home, *(p/'.cargo' for p in (root, *root.parents))]:
        assert not any((config/n).exists() for n in ('config', 'config.toml')), 'unexpected Cargo override'
    assert not any((root/n).exists() for n in ('rust-toolchain', 'rust-toolchain.toml'))


def compiler(trace, sysroot, work):
    # Cargo -v (not -vv): record the observed rustc invocation, not the environment.
    cmd, = [s for s in trace.splitlines() if 'Running `' in s and '--crate-name blake3_servil_core ' in s]
    driver, rustc, *args = shlex.split(cmd.split('Running `', 1)[1].removesuffix('`'))
    driver, rustc = Path(driver), Path(rustc)
    assert driver.name == 'charon-driver' and rustc.resolve() == (sysroot/'bin/rustc').resolve()
    assert 'src/lib.rs' in args and args[args.index('--target')+1] == TARGET and '--test' not in args
    if sys.platform == 'darwin':
        lib, = (sysroot/'lib').glob('librustc_driver-*.dylib')
        for tool in (driver, rustc):
            deps = subprocess.check_output(['otool', '-L', tool], text=True, timeout=8)
            assert any(line.split()[0].endswith(lib.name) for line in deps.splitlines() if line.strip())
        lib_env = {'DYLD_LIBRARY_PATH': str(lib.parent)}
    else:
        lib, = (sysroot/'lib').glob('librustc_driver-*.so')
        for tool in (driver, rustc):
            deps = subprocess.check_output(['ldd', str(tool)], text=True, timeout=8)
            assert any(lib.name in line for line in deps.splitlines() if line.strip())
        lib_env = {'LD_LIBRARY_PATH': str(lib.parent)}
    ver = subprocess.check_output([driver, rustc, '-Vv'], text=True, timeout=8,
                                  env=os.environ | lib_env)
    assert 'commit-hash: '+RUST in ver
    return dict(driver=digest(driver), rustc=digest(rustc), library=digest(lib), version=ver,
                args=[a.replace(str(work), '$BUILD') for a in args])


def bind(raw, gen, diagnostics, profile, original):
    # Reject new opaque calls. Compile the translation itself, not its axiom template.
    llbc = json.loads((raw/'api.llbc').read_bytes())
    tr = json.loads((raw/'translation.json').read_bytes())
    crate = llbc['translated']
    assert not llbc['has_errors'] and tr['charon_version'] == llbc['charon_version'] == '0.1.341'
    assert tr['aeneas_version'] == AENEAS and crate['preset'] == 'Aeneas'
    assert tr['crate'] == crate['crate_name'] == 'blake3_servil_core'
    target, = crate['target_information']
    assert target['key'] == TARGET and target['value']['is_little_endian'] and target['value']['target_pointer_size'] == 8
    dev = profile == 'dev'
    assert crate['runtime_checks'] == dict(ub_checks=dev, overflow_checks=dev, contract_checks=False)
    flow = hot.validate(raw/'charon.llbc', raw/'api.llbc', gen/'FlowCheck.lean')
    warnings = block.bind(raw, gen, tr, crate, diagnostics, MODELS)
    # No implicit destruction. All other symbols must reach the export.
    drops = [d for d in tr['functions'] if d['lean_name'] in block.DROPS]
    assert sorted(d['lean_name'] for d in drops) == sorted(block.DROPS)
    assert all(d['is_local'] and d['is_opaque'] and d['lean_file'] == 'FunsExternal_Template.lean' for d in drops)
    functions = [('actual_api.' if d['is_opaque'] else '') + d['lean_name'].replace('«initialize»','initialize')
                 for d in tr['functions'] if d['lean_name'] not in block.DROPS]
    return dict(checks=crate['runtime_checks'], models=sorted(MODELS), roots=ROOTS, flow=flow, unused=sorted(block.DROPS),
                captured=block.source_files(crate, original, arm=True),
                cuts=sorted(block.CUTS.values()), functions=functions, warnings=warnings,
                raw={p.name:digest(p) for p in raw.iterdir() if p.is_file()})


def prefetch_delta(checked, release):
    """Dev also checks CHUNK_LEN + 1 before the wrapping addition in
    the cold prefetch range. Both operations are proved as emitted.
    """
    add = '    let _ ← CHUNK_LEN + 1#usize\n'
    wrap = '    let i2 ← lift (Std.Usize.wrapping_add CHUNK_LEN 1#usize)\n'
    assert checked.count(add) == checked.count(add + wrap) == release.count(wrap) == 1
    assert checked.count(wrap) == 1 and add not in release
    return checked.replace(add + wrap, wrap)


def profile_delta(checked, release):
    """Check the observed lowering, after both proofs. Names like `i3` are not an ABI."""
    checked = prefetch_delta(checked, release)
    # Aeneas wraps one `then do` over two lines before the SME2 count
    # multiplication in release. Compare this layout only; compile the original.
    release, joined = re.subn(r'(?m)^( +)then\n +do\n(?= +let \w+ ← lift \(Std.Usize.wrapping_mul \w+ 16#usize\))',
                              r'\1then do\n', release)
    assert joined == 1, 'review dispatch lowering layout'
    seen = Counter()
    for before, after in zip(checked.splitlines(), release.splitlines(), strict=True):
        if before == after:
            continue
        m = re.fullmatch(r'((?:let \w+ ← )lift|ok) \(Std\.(U\w+)\.wrapping_(\w+) (\S+) (\S+)\)', after.strip())
        assert m, (before, after)
        prefix, ty, op, x, y = m.groups()
        symbol = {'sub': '-', 'mul': '*', 'shl': '<<<', 'add': '+', 'shr': '>>>'}[op]
        assign = prefix.removesuffix('lift') if prefix != 'ok' else ''
        assert before.strip() == f'{assign}{x} {symbol} {y}', (before, after)
        seen[f'{ty}.{op}'] += 1
    assert seen == LOWERINGS, f'review profile lowering changes: {seen}'


def check(work, profile):
    start = time.monotonic()
    print('Cargo profile:', profile, flush=True)
    work.mkdir()
    raw, gen, obj, log, tmp = [work/n for n in ('raw', 'gen', 'obj', 'log', 'tmp')]
    for d in (raw, gen, obj, log, tmp):
        d.mkdir()
    root = work/'source'
    clean_config(ROOT)
    clean_config(root)
    original = inputs(ROOT)
    # Snapshot only the workspace inputs, proof and reference. Do not build
    # inside a checkout, read its target cache, or modify its Cargo.lock.
    for n in ('src', 'build', 'c', 'version', 'threads', 'test_vectors', str(API), str(SPEC)):
        shutil.copytree(ROOT/n, root/n, symlinks=True, ignore=shutil.ignore_patterns(
            '.git', 'target', '__pycache__', '.lake', '*.olean*'))
    evidence = [n for n in block.NATIVE if n.startswith('tools/')]
    for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs', *evidence):
        (root/n).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT/n, root/n)
    shutil.copyfile(root/'tools/release/Cargo.lock', root/'Cargo.lock')
    assert inputs(root) == original
    block.reviewed(root, original)
    assert digest(root/SPEC/'Blake3.lean') == REFERENCE
    assert digest(root/SPEC/'Theorems.lean') == '2cd310511a0a1a608c8dabd4ff50ee28ca64d7151e52962a7c076b53e4a36b5b'
    lean = Path(os.environ['LEANBIN']).resolve()
    prelude = Path(os.environ['AEB']).resolve()
    libs = [p/'.lake/build/lib/lean' for p in (prelude, *sorted((prelude/'.lake/packages').iterdir()))]
    assert (libs[0]/'Aeneas.olean').is_file()
    env = os.environ | dict(LEAN_PATH=os.pathsep.join(map(str, [obj, *libs])), LEAN_NUM_THREADS='2',
        RUSTUP_AUTO_INSTALL='0', CARGO_NET_OFFLINE='true', CARGO_TARGET_DIR=str(work/'cargo'),
        CARGO_INCREMENTAL='0', CARGO_BUILD_JOBS='2', TMPDIR=str(tmp))
    for k in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        env.pop(k, None)

    def run(tag, command, cwd=root, export=None):
        report = log/(tag.replace('/', '-')+'.log')
        with report.open('xb') as f:
            out = export.open('xb') if export else f
            try:
                result = subprocess.run(['timeout', '-k', '2s', '42s', *command], cwd=cwd, env=env,
                                        stdout=out, stderr=f, timeout=46)
            finally:
                out.close()
        msg = report.read_text()
        print(f'{tag}: exit {result.returncode}', flush=True)
        if result.returncode:
            # The goal can be buried before a page of unused-simp warnings.
            excerpt = msg.split('⊢', 1)
            detail = msg[:240]+"\n⊢"+excerpt[1][:1750] if len(excerpt)==2 else msg[-2200:]
            sys.exit(f'{report}:\n{detail}')
        return msg

    assert RUST in run('rustc', ['rustc','-Vv'])
    assert LEAN in run('lean', [lean/'lean','--version'])
    assert AENEAS in run('version', ['aeneas','-version'])
    llbc = raw/'api.llbc'
    cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--no-dedup-serialized-ast',
           '--dest-file', raw/'charon.llbc']
    for flag, items in (('--start-from', ROOTS), ('--opaque', block.CUTS)):
        for item in items:
            cmd += [flag, 'crate::'+item]
    opts = ['--release'] if profile=='release' else []
    sysroot = Path(run('sysroot', ['rustc','--print','sysroot']).strip())
    trace = run('charon', cmd+['--', '--lib', *opts, '--locked', '--target', TARGET, '-v'])
    rust = compiler(trace, sysroot, work)
    hot.distribute(raw/'charon.llbc', llbc)
    diagnostics = run('aeneas', ['aeneas', '-backend', 'lean', '-dest', raw, '-namespace', 'actual_api',
        '-split-files', '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000', '-max-recdepth',
        '16000', '-print-error-emitters', '-filter-trait-methods', llbc])
    interface = bind(raw, gen, diagnostics, profile, original)
    (gen/'ChunkSteps.lean').write_bytes(c1.lean().encode())
    sources = {}
    for name in MODULES:
        cwd = (root/SPEC if name in ('Blake3','Theorems') else gen
               if name in ('Api/Types','Api/Funs','Signatures','FlowCheck','ChunkSteps') else root/API)
        output = obj/(name+'.olean')
        output.parent.mkdir(exist_ok=True)
        sources[name] = digest(cwd/(name+'.lean'))
        msg = run(name, [lean/'lean', '-s', '192000', '-Dweak.linter.concreteInstances=false',
                         '-DwarningAsError=true', '-o', output, name+'.lean'], cwd)
        if name == 'Claims':
            print(msg, end='')
            expected = []
            for n in CLAIMS:
                if n in PATH_CHECKS:
                    expected.append(f"'{n}' does not depend on any axioms")
                    continue
                axioms = FEWER_AXIOMS.get(n, 'propext, Classical.choice, Quot.sound')
                expected.append(f"'{n}' depends on axioms: [{axioms}]")
            assert msg.splitlines() == expected
    # Same mixed zip, both directions. Compare the translated loop bodies
    # against the standard library on each profile; not a proof of std.
    fixture_target = ['--target', TARGET] if sys.platform == 'darwin' else []
    run('fixture-build', ['rustc', '--edition=2024', '-Dwarnings', *fixture_target,
                          *(['-O'] if profile == 'release' else []), 'fixture.rs', '-o', work/'fixture'], root/API)
    expected = run('fixture-rust', [work/'fixture'])
    actual = run('fixture-lean', [lean/'lean', '-DwarningAsError=true', '--run', 'Compare.lean'], root/API)
    assert actual == expected and len(expected.splitlines()) == 380, 'compare the two fixture logs'
    proof = work/'proof.ndjson'
    assert not run('export', [lean/'leanexport', 'Claims', '--', *CLAIMS], work, proof)
    terms = replay(proof, digest(proof), CLAIMS, REQUIRED + interface['functions'])
    assert inputs(root) == original == inputs(ROOT)
    assert digest(root/'Cargo.lock') == original['tools/release/Cargo.lock']
    result = dict(profile=profile, target=TARGET, compiler=rust, extraction=interface, inputs=original,
                  assumptions=CLAIMS, native_evidence=NATIVE,
                  sources=sources, proof=terms, fixtures=dict(rows=380, sha256=sha256(actual.encode()).hexdigest()),
                  seconds=round(time.monotonic()-start,3))
    (work/'checked.json').write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    print(profile, 'kernel accepted', terms['sha256'], result['seconds'], 's', flush=True)
    return result


def both(output):
    assert not output.is_relative_to(ROOT), 'use a new directory outside the repository'
    output.mkdir()
    a, b = (check(output/p,p) for p in ('dev','release'))
    assert a['inputs'] == b['inputs']
    assert a['extraction']['captured'] == b['extraction']['captured']
    assert a['extraction']['functions'] == b['extraction']['functions'] and a['fixtures'] == b['fixtures']
    # The original and separated plans account for release's smaller
    # arithmetic prefixes and continuations; validate each independently.
    assert all(b['sources'][n] == h for n,h in a['sources'].items() if n not in ('Api/Funs','FlowCheck'))
    for info, prefix, tail in ((a,57,72),(b,53,70)):
        plans = info['extraction']['flow']['plans']
        assert (plans['Block']['prefix'], plans['Block']['shared']) == (18,66)
        assert (plans['Chunk']['prefix'], plans['Chunk']['shared']) == (prefix,tail)
        assert (plans['Unrolled']['prefix'], plans['Unrolled']['shared']) == (prefix,tail-4)
        assert all(p['arms'] == [4,29] for p in plans.values())
    profile_delta(*[(output/p/'raw/Funs.lean').read_text() for p in ('dev','release')])
    assert a['proof']['definitions'] == b['proof']['definitions']
    exports = {d['profile']:{k:d['proof'][k] for k in ('sha256','size')} for d in (a,b)}
    policy = dict(format=1, target=TARGET, claims=CLAIMS, definitions=a['proof']['definitions'],
                  exports=exports, axioms=a['proof']['axioms'], native_evidence=NATIVE)
    (output/'passed.json').write_text(json.dumps(policy, indent=2)+'\n')
    labels = sorted({s for assumptions in CLAIMS.values() for s in assumptions})
    print(f'Both profiles: {len(CLAIMS)} statements including three LLBC path checks. No binary claim.')
    print('External hypotheses:', labels, '| Native evidence:', NATIVE)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=2:
        sys.exit(__doc__)
    both(Path(sys.argv[1]).resolve())
