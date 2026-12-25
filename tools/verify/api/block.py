"""Block and tree translation bindings."""
from hashlib import sha256
import re

ENTRY = ['throughput::context_key', 'convenience::hash', 'convenience::hash_with']
ROOTS = ['throughput::TreeHasher::new', 'throughput::TreeHasher::on_this_core',
         'throughput::TreeHasher::compressor',
         'throughput::Compressor::new', 'throughput::Compressor::on_this_core',
         'throughput::Compressor::compress_at', 'Hash::as_bytes',
         'throughput::Compressor::compress_many_at_trunc16']
EXTERNS = {'self_test.ensure_slow.' + n: n for n in ('getpid', 'usleep')}
CUTS = {'self_test::run_checks': 'self_test.run_checks',
        'prefetch_cold': 'prefetch_cold',
        'neon_hybrid::call_in_place': 'neon_hybrid.call_in_place'}
PENDING = {f'tree::_::{n}':f'tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.{n}'
           for n in ('chunks','parents','children','subtree')}
CUTS.update(PENDING)
GROUPS = 'ffi_packed.hash_packed_tweak_groups'
CUTS['ffi_packed::hash_packed_tweak_groups'] = GROUPS
HOT = {'neon_hybrid::hash_chunk_with': 'neon_hybrid.hash_chunk_with',
       'neon_hybrid::hash_two_chunks_unrolled': 'neon_hybrid.hash_two_chunks_unrolled'}
CUTS.update(HOT)
# No implicit cleanup call is translated. Check both signatures but supply no bodies.
DROP = 'platform.Sme2Turn.Insts.CoreOpsDropDrop.drop'
GUARD = 'self_test.Failed.Insts.CoreOpsDropDrop.drop'
DROPS = {DROP: 'platform.Sme2Turn', GUARD: 'self_test.Failed'}
CUTS.update({'platform::_::drop': DROP, 'self_test::_::drop': GUARD})
CHUNKS = 'core.slice.iter.ChunksExactMut'
SLOT = 'core.mem.maybe_uninit.MaybeUninit'
ENTRY_MODELS = {SLOT + '.write', SLOT + '.uninit', 'core.str.Str.as_bytes'}
ATOMIC = 'core.sync.atomic.AtomicBoolAlign1U8.'
OBSERVATIONS = {ATOMIC + 'load', ATOMIC + 'store'}
WORD = 'core.sync.atomic.AtomicU16Align2U16.'
LATCH = 'core.sync.atomic.AtomicU64Align8U64.'
STARTUP = {WORD+'load', WORD+'compare_exchange_weak', LATCH+'compare_exchange', LATCH+'store', *EXTERNS}
MODELS = ENTRY_MODELS | OBSERVATIONS | STARTUP | {
          WORD+'new', LATCH+'new', 'core.mem.forget',
          ATOMIC+'new', 'core.ops.range.Range.contains',
          'core.slice.Slice.as_chunks', 'core.slice.Slice.chunks_exact_mut', 'core.slice.Slice.as_ptr',
          'core.slice.SliceArray.as_flattened', 'core.num.U64.trailing_zeros',
          CHUNKS+'.Insts.CoreIterTraitsIteratorIteratorMutASlice.next',
          'U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from'}
CLAIMS = {'OneBlock.'+n: ['Ready','C1'] for n in ('keyed','plain','prepared')}
CLAIMS.update({
    'OneBlock.derive': ['Ready','C1','context_key'],
    'OneBlock.xof': ['Ready','C1','DomainOf'], 'OneBlock.complete': ['Ready','C1','DomainOf'],
    'OneBlock.compress_at': ['Ready','C1'], 'OneBlock.too_long': ['Ready'],
    'OneBlock.selected': ['Ready'], 'OneBlock.scalar': ['C1'], 'OneBlock.rejected': [],
    'OneBlock.packed': [], 'OneBlock.Encode.invalid_width': [], 'OneBlock.instance_exists': [],
})

# Requiring the entry definitions keeps the raw context and serial worker
# in the export, even if a root is inadvertently dropped from the extraction.
ENTRY_DEFS = ['Entry.domainOf', 'Entry.prepare', 'Entry.output', 'OneBlock.call'] + [
    'actual_api.' + n for n in ('throughput.context_key', 'throughput.TreeHasher.hash',
        'convenience.hash_with', 'convenience.hash', 'Mode.key', 'Mode.key_and_flags',
        'domain.Domain.from_mode', 'hash_serial', 'hash_serial_cold', 'hash_serial_from',
        'hash_serial_on', 'tree.hash', 'platform.Sme2Turn.take', 'platform.Sme2Turn.impl.platform',
        'tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunk_root')]


def entry_claims(arm):
    regular = ['Serial.Lower']
    cold = regular + (['Serial.Prefetch'] if arm else [])
    # On x86 the hot and cold paths have identical external obligations.
    tree = ['HashAll.Inputs'] if arm else []
    return {'HashRoute.start': [], 'OneBlock.load': ['DomainOf'], 'OneBlock.setup': ['DomainOf'],
            'OneBlock.scratch': ['DomainOf'], 'Serial.realized': [], 'Serial.route': [],
            'Serial.from_platform': regular + (['Serial.Prefetch if cold'] if arm else []),
            'Entry.first': [], 'Entry.regular': regular, 'Entry.cold': cold, 'Entry.context': regular,
            'Entry.mode': regular, 'Entry.hash_with': cold, 'Entry.plain': cold,
            'Entry.receiver': regular + tree, 'Entry.equivalent': cold + tree,
            'Entry.derive': cold + tree, 'Entry.window': regular}


# Changes require review of the evidence, NOT because Lean checks these
# files. The proofs are conditional on the stated service contracts.
COMMON = {
    'tools/verify/workers.py': '90b622407c166ea8a4610337cf66b9397671928d2eec9670cee46f35e41ea959',
    'tools/verify/prove_hybrid.py': 'daafed5b4c860eb31f94717f294f969d3bc73ed4bd1b0f1f52dda79b18f26601',
    'tools/verify/c1.py': 'f0d9433ad4d007180528cbaca4197f50c9ef707f57ac9b1b6c787f3f4f02939c',
    'tools/verify/aarch64.py': '68667600c074ad3430cd9824bd4757b3ff36b76e6a766c6422c22c8bbc438393',
    'tools/verify/canon.py': '54eca59a839ee764baacc348cc973001169e43aef0d1348d6c7bad482c3b9d1a',
    'tools/verify/mem_contract.py': 'd15aa699cc54f20240873b398568972a580e9c89502010d7f526b64478795aff',
    'tools/verify/terms.py': 'a0c9c171163bfb4fc90aafe0d1d8b4a3d1cb778cc702959c69ce74e693d972eb',
    'tools/verify/vector.py': '1a32053c0f4d9ec0fad26f8dada52a948021bc740b357bcb22ccf3b61c03f642',
    'tools/verify/lean/compress.json': '09c3934abe97f15393d01bac8c0f258ed434b2ab9d5dd51af3d1e350f3f64aff',
    'tools/verify/lean_spec.py': '8d087d6bb314d3a97da89a6a168841b21c598526e8ab45e33812d7869402976d',
}


NATIVE = COMMON | {
    'c/blake3_neon_hybrid_aarch64.S': '6f2762c62245a544fec056cf2773b16d8ccf2915c16598a0c96fc439fffa8200',
}
X86_NATIVE = COMMON | {
    'c/blake3_chunk_root_x86-64_unix.S': '75d38111ebe34dc178c4c28bd8fdb6dc4955a270c7ce677aacaefb736dd8ef9a',
    'tools/verify/prove_x86.py': '04b91b2dab62e38a47d717cac47b0a1d7c5c735f7dbaae5187a34200cff0cc46',
    'tools/verify/x86.py': 'bd2865c2e9b3f00d8e41b2c10a9afee20a30ef9ef96f8b57c089a17208082f0a',
}


def boundary(text, start, digest):
    message = f'review native boundary: {start}'
    assert text.count(start) == 1, message
    i = text.index(start)
    body = text[i:text.index('\n}', i)+2]
    assert sha256(body.encode()).hexdigest() == digest, message


def review_calls(root, arm):
    src = root / 'src'
    boundary((src/'platform.rs').read_text(), 'impl Drop for Sme2Turn {',
             '464ec49d3b9b9565a615296fefa41f26935dfabd9cafabc60dc3eb8cae7637f4')
    boundary((src/'trace.rs').read_text(), 'pub(crate) fn ran_kernel(',
             '7e201abdd2e838ca0565cbec0a3445abb72659d82cda509ba8bb3c3c83f83959')
    if arm:
        boundary((src/'lib.rs').read_text(), 'fn prefetch_cold(',
                 '454e2ff47613686ee52bac7523e4e0e398a964ff614845a189c61c9aa9e66684')
    else:
        # The two callers above these shims are now extracted, not pinned.
        chunk = (src/'ffi_chunk_root.rs').read_text()
        boundary(chunk, "pub(crate) fn pad_block<'a>(", '3a1f338af3799e11f520624bfff3d836bba2642bc20d63f20ef4fb1952a67c6b')
        boundary(chunk, 'unsafe fn load_under_16(', 'bdfbe671622278dd671552fe3790a06264b2b4d1312c4e5318c0e6bac9b78e56')
        boundary(chunk, 'fn call(', '84886592e622fe37836301d531a848c58c23336ffec4f62d300907ad13cdb06b')
        boundary(chunk, 'pub(crate) mod ffi {', 'c2a9670db3584233929f10077cfd175bce9de9333b55b8054dcc89869c041853')
        # The one-block shims are proved to be tail calls in a probe build. Pin what that probe wraps.
        for isa, digest in (('sse41', '5fd48d2e534f548af3d4d3c563919956f472a6300edc5f910e7662818cc220ff'),
                            ('avx512', '0933b9b760a3fec1c15c516ae001abcdd6670b689672d6e651d4d8dda0a09dc4')):
            shim = (src/f'ffi_{isa}.rs').read_text()
            boundary(shim, 'pub unsafe fn compress_in_place(', digest)
            assert shim.count(f'        pub fn blake3_servil_compress_in_place_{isa}(cv: *mut u32, block: *const u8, '
                              'block_len: u8, counter: u64, flags: u8);\n') == 1, f'review native boundary: {isa} compress'
        # `StackVec::as_slice` has a definition in x86/Api/FunsExternal.lean (the written prefix), not a
        # service: pin the storage it describes and its two unsafe views.
        stack = (src/'stack_vec.rs').read_text()
        boundary(stack, 'pub(crate) struct StackVec<', 'e5454d000b333a8a7934875f6cd2486ab9e1328cf1ab91a6be818ab3d26cc34a')
        boundary(stack, 'pub(crate) fn as_slice(&self) -> &[T] {', '098d6f47fc4b58d9278d86458dfd38a8d9dbf249f2551b0a30abc52896a1d7fb')


def reviewed(root, inputs, *, arm=True):
    review_calls(root, arm)
    for name, digest in (NATIVE if arm else X86_NATIVE).items():
        assert inputs[name] == digest, f'review native evidence: {name}'
    if not arm:
        return
    startup = (root/'src/self_test.rs').read_text()
    boundary(startup, 'fn run_checks()', '093fbd9b9628487ac8c6824dd96065f29d0738010df9a9ed85b26df09dcb529e')
    boundary(startup, 'impl Drop for Failed {', '4072bd7d8ef838cd4f0eaffe0a0e8ebb43826896d45c69e71915a701580f7956')
    src = (root/'src/ffi_neon_hybrid.rs').read_text()
    boundary(src, 'unsafe fn hash_chunk_with<', '5ed71f566c26b1361955314aa0f2a55003625deacc48c49cb47b45894eec6b77')
    boundary(src, 'pub fn hash_two_chunks_unrolled(', '96b20bb2ccfb0e26c4e58b20be5028de53ccb024a04d413f8b18a8ca1c6291c7')
    boundary(src, 'fn call_in_place<', '9c277a5d2d453ad070503aaa5ed9c276a0fd56654f2506b0aa85501f452cbfc2')
    # Include the extern block's ABI, attributes and signatures of c1, c1u, b1, and b1_32.
    start, stop = 'mod asm {', '        pub fn blake3_servil_hybrid_k1('
    assert src.count(start) == src.count(stop) == 1
    externs = src[src.index(start):src.index(stop)]
    assert sha256(externs.encode()).hexdigest() == '553148ef7eb1bd764de6c82c7c8f4c8720aae8a5ccbca584fa1f2b0dddbf5b11'


def iterator_models(diagnostics, funs):
    """Allow the modeled zip and unused Step methods, but never calls to the latter."""
    clean = re.sub(r'\x1b\[[0-9;]*m', '', diagnostics)
    warnings = [s for s in clean.splitlines() if s.startswith('[Warn')]
    expected = [('core::iter::traits::iterator::Iterator', 'zip'),
                ('core::iter::range::Step', 'forward_overflowing'),
                ('core::iter::range::Step', 'backward_overflowing')]
    assert '[Error' not in clean and len(warnings) == len(expected), warnings
    for trait, item in expected:
        assert any(f"trait decl '{trait}', could not find the information for item '{item}'" in w for w in warnings), warnings
        if item != 'zip':
            assert item.encode() not in funs, item
    assert funs.count(b'core.iter.range.IteratorRange.next core.iter.range.StepUsize') == 1
    return [item for _, item in expected]


def bind_dispatch(funs):
    """Bind only the three callback types and two shadowed patterns; retain all calls."""
    start = b'def ffi_packed.run_packed_aarch64\n'
    assert funs.count(start) == 1
    before, sep, rest = funs.partition(start)
    dispatch, end, after = rest.partition(b'\n\n')
    signature, do, body = dispatch.partition(b'  := do\n')
    trait, model = b'core.ops.function.FnMut ', b'FnMutWithRow OUT '
    pattern, qualified = b'| platform.Platform.', b'| actual_api.platform.Platform.'
    assert funs.count(trait) == signature.count(trait) == 3
    assert body.count(pattern) == 2 and body.count(b'.call_mut\n') == 4
    bound = signature.replace(trait, model) + do + body.replace(pattern, qualified)
    assert bound.replace(model, trait).replace(qualified, pattern) == dispatch
    return before + sep + bound + end + after


def bind_prefix(funs):
    """Keep the slice backing both prefix pointers. The two chunk readers
    take the pointer from their slice and pass it to the opaque kernel
    call themselves; no declaration here names the raw-pointer type.
    """
    assert b'ConstRawPtr' not in funs and b'PrefixPtr' not in funs
    call = b'core.slice.Slice.as_ptr '
    assert funs.count(call) == 2
    for reader in (b'one_block_root', b'neon_hybrid.hash_chunk_tail'):
        header = b'def ' + reader + b'\n'
        assert funs.count(header) == 1 and funs.partition(header)[2].partition(b'\n\n')[0].count(call) == 1
    return funs


def source_files(crate, original, arm):
    """Match every local source Charon captured to the checkout snapshot."""
    seen = set()
    for f in crate['files']:
        if f and f['crate_name'] == 'blake3_servil_core':
            name = f['name']['Local']
            assert name not in seen and original.get(name) == sha256(f['contents'].encode()).hexdigest(), name
            seen.add(name)
    required = {'src/lib.rs', 'src/throughput.rs', 'src/ffi_packed.rs', 'src/convenience.rs',
                'src/tree.rs', 'src/platform.rs', 'src/hasher.rs', 'src/trace.rs'}
    required |= {'src/ffi_neon_hybrid.rs', 'src/self_test.rs'} if arm else {'src/ffi_chunk_root.rs', 'src/ffi_avx512.rs', 'src/ffi_sse41.rs'}
    assert required <= seen, required - seen
    return sorted(seen)


def storage(raw, tr, *, arm=False):
    # Arm64 also has the one-byte SME2 turn flag. Both families have the two startup cells.
    names = [SLOT, CHUNKS]
    names += ['core.sync.atomic.private.Align' + n for n in (('1', '2', '8') if arm else ('2', '8'))] + ['core.sync.atomic.Atomic']
    assert names == [d['lean_name'] for d in tr['types'] if d['lean_file'] == 'TypesExternal_Template.lean']
    expected = [n + ' (T : Type _) : Type' for n in names]
    expected[-1] = names[-1] + ' (T : Type _) (Clause0_Storage : Type _) : Type'
    template = (raw/'TypesExternal_Template.lean').read_text()
    assert re.findall(r'^axiom (.*)$', template, re.M) == expected


def services(funs, arm):
    """Bind the service parameters and only qualify paths shadowed by
    local `platform` and `domain`. Do not rewrite any call arguments.
    """
    ns = b'namespace actual_api\n'
    args = b'variable [host : Runtime] [pending : Pending] '
    host = args + (b'[groups : TweakGroups] ' if arm else b'') + b'[hot : RootCalls]\n'
    use = b'platform.Platform.compress_in_place platform '
    assert args not in funs and funs.count(ns) == funs.count(use) == 1
    assert b'actual_api.' not in funs
    bound = funs.replace(ns, ns + host).replace(use, b'actual_api.' + use)
    # Both families translate the startup sequence; the self-test's result shadows `platform`.
    record = 'let (platform, checked) ← self_test.run_checks\n  platform.Platform.record platform'.encode()
    assert bound.count(record) == 1
    bound = bound.replace(record, record.replace(b'platform.Platform.', b'actual_api.platform.Platform.'))
    for name, prefix, count in ((b'hash_serial_from', b'platform.Sme2Turn.', 3 if arm else 2),
                                (b'Mode.key_and_flags', b'domain.Domain.impl.', 2)):
        header = b'def ' + name + b'\n'
        assert bound.count(header) == 1
        before, _, rest = bound.partition(header)
        body, sep, after = rest.partition(b'\n\n')
        start = '← '.encode()
        assert body.count(start + prefix) == count
        body = body.replace(start + prefix, start + b'actual_api.' + prefix)
        bound = before + header + body + sep + after
    # The parameter of take shadows platform in the result and, on Arm,
    # in the constructor patterns and the reference to the busy flag.
    header = b'def platform.Sme2Turn.take\n  (platform : platform.Platform) (sme2_sized : Bool) :\n  Result '
    assert bound.count(header) == 1
    before, _, rest = bound.partition(header)
    body, sep, after = rest.partition(b'\n\n')
    assert body.startswith(b'platform.Sme2Turn') and body.count(b'platform.SME2_BUSY') == int(arm)
    bound = before + header + body.replace(b'platform.', b'actual_api.platform.') + sep + after
    assert bound.replace(host, b'').replace(b'actual_api.', b'') == funs
    return bound


def bind_shift(funs, release):
    """The release prelude's wrapping_shl requires a u32. Convert only
    the literal i32 count on the PID tag; Lean checks its value in both profiles.
    """
    start = b'def self_test.ensure_slow : Result Unit := do\n'
    shift = b'Std.U64.wrapping_shl 1#u64 32#i32'
    cast = b'Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 32#i32)'
    assert funs.count(start) == 1 and cast not in funs
    assert funs.count(shift) == funs.count(start + '  let i ← lift ('.encode() + shift + b')\n') == int(release)
    bound = funs.replace(shift, cast)
    assert bound.replace(cast, shift) == funs
    return bound


def check_local(opaque, bodies):
    names = set(CUTS.values()) | EXTERNS.keys()
    assert set(opaque.values()) == names and len(opaque) == len(names)
    assert bodies == {i: {'Extern': {'symbol': EXTERNS[name], 'definition': 'Unlinked'}}
                      if name in EXTERNS else 'Opaque' for i, name in opaque.items()}


def bind(raw, gen, tr, crate, diagnostics, models):
    """Check Runtime, Pending, TweakGroups and RootCalls in LLBC and Aeneas."""
    opaque = {d['def_id']: d['lean_name'] for d in tr['functions'] if d['is_opaque'] and d['is_local']}
    check_local(opaque, {d['def_id']: d['body'] for d in crate['fun_decls']
                         if d and d['item_meta']['is_local'] and 'Structured' not in d['body']})
    assert {d['lean_name'] for d in tr['functions'] if d['is_opaque']} == models | set(CUTS.values())
    assert {p.name for p in raw.glob('*.lean')} == {
        'Funs.lean','Types.lean','FunsExternal_Template.lean','TypesExternal_Template.lean'}
    storage(raw, tr, arm=True)
    funs = (raw/'Funs.lean').read_bytes()
    warnings = iterator_models(diagnostics, funs)
    assert funs.count(b'Iterator.zip.trait_default') == 3
    assert funs.count(b'Zip.Insts.CoreIterTraitsIteratorIteratorPair.next') == 3
    bound = bind_shift(services(funs, arm=True), not crate['runtime_checks']['overflow_checks'])
    (gen/'Api').mkdir()
    (gen/'Api/Types.lean').write_bytes((raw/'Types.lean').read_bytes())
    (gen/'Api/Funs.lean').write_bytes(bind_prefix(bind_dispatch(bound)))
    template = (raw/'FunsExternal_Template.lean').read_text()
    (gen/'Signatures.lean').write_text(signatures(template, funs, models))
    return warnings


def signatures(template, funs, models, cuts=CUTS, pending=PENDING, hot=HOT):
    """Type-check every supplied service under the same pointer model."""
    assert b'CoreOpsDropDrop' not in funs, 'review destructor invocation'
    examples = ['import Api.Funs', 'open Aeneas Aeneas.Std Result actual_api',
                'example (T : Type) : Type := actual_api.'+CHUNKS+' T',
                'example (T : Type) : Type := actual_api.'+SLOT+' T']
    seen = set()
    for name, sig in re.findall(r'^axiom\s+([\w.]+)(.*?)(?=\n\n|\Z)', template, re.M | re.S):
        assert name not in seen
        seen.add(name)
        if name in DROPS:
            ty = DROPS[name]
            assert ' '.join(sig.split()) == f': {ty} → Result {ty}'
            continue
        pointer = name in ('core.slice.Slice.as_ptr', 'neon_hybrid.hash_chunk_with')
        assert sig.count('ConstRawPtr') == int(pointer) and 'PrefixPtr' not in sig
        sig = sig.replace('ConstRawPtr', 'PrefixPtr')
        ext = name in cuts.values() or name in OBSERVATIONS or name in STARTUP
        slot = ('RootCalls' if name in hot.values() or name in OBSERVATIONS else 'TweakGroups' if name == GROUPS
                else 'Pending' if name in pending.values() else 'Runtime')
        args = (' r' if ext else '') + ''.join(' '+v for v in re.findall(r'[({](\w+)\s*:\s+', sig))
        examples.append('example' + (f' (r : {slot})' if ext else '') + sig.rstrip() +
                        ' := @actual_api.' + name + args)
    assert seen == models | set(cuts.values()) and len(seen) == template.count('axiom')
    return '\n'.join(examples)+'\n'
