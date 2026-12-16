"""AArch64 block and tree translation bindings. See hot.py for branch separation."""
from hashlib import sha256
import re

ROOTS = ['throughput::TreeHasher::new', 'throughput::TreeHasher::on_this_core',
         'throughput::TreeHasher::compress_at', 'Hash::as_bytes',
         'throughput::TreeHasher::compress_many_at_trunc16']
CUTS = {'platform::_::detect': 'platform.Platform.detect',
        'throughput::context_key': 'throughput.context_key',
        'neon_hybrid::call_in_place': 'neon_hybrid.call_in_place'}
PENDING = {f'tree::_::{n}':f'tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.{n}'
           for n in ('chunks','parents','children','subtree')}
CUTS.update(PENDING)
GROUPS = 'ffi_packed.hash_packed_tweak_groups'
CUTS['ffi_packed::hash_packed_tweak_groups'] = GROUPS
HOT = {'neon_hybrid::hash_chunk_with': 'neon_hybrid.hash_chunk_with',
       'neon_hybrid::hash_two_chunks_unrolled': 'neon_hybrid.hash_two_chunks_unrolled',
       'platform::_::take': 'platform.Sme2Turn.take'}
CUTS.update(HOT)
# The backend does not translate implicit cleanup calls. Keep the opaque
# signature in the inventory but never provide an executable replacement.
DROP = 'platform.Sme2Turn.Insts.CoreOpsDropDrop.drop'
CUTS['platform::_::drop'] = DROP
CHUNKS = 'core.slice.iter.ChunksExactMut'
MODELS = {'core.slice.Slice.as_chunks', 'core.slice.Slice.chunks_exact_mut', 'core.slice.Slice.as_ptr',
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

# Changes require review of the evidence, NOT because Lean checks these
# files. The proofs are conditional on the stated service contracts.
NATIVE = {
    'c/blake3_neon_hybrid_aarch64.S': '9fdbaa9f62b9b0dcd945aecac304e4f7a511a00f8f2e63f0ef548a2729c4d730',
    'tools/verify/prove_hybrid.py': 'befe10a014cf8b8e590efb8f149c74c8a53e14e5e6ca86b21b9da44a3fc01622',
    'tools/verify/aarch64.py': 'fd8476e7433cd692269c6ac09e226fda8b2d52c6cddc4a89527d3794f6111536',
    'tools/verify/canon.py': '54eca59a839ee764baacc348cc973001169e43aef0d1348d6c7bad482c3b9d1a',
    'tools/verify/mem_contract.py': 'd15aa699cc54f20240873b398568972a580e9c89502010d7f526b64478795aff',
    'tools/verify/terms.py': 'a0c9c171163bfb4fc90aafe0d1d8b4a3d1cb778cc702959c69ce74e693d972eb',
    'tools/verify/vector.py': '1a32053c0f4d9ec0fad26f8dada52a948021bc740b357bcb22ccf3b61c03f642',
    'tools/verify/lean/compress.json': '09c3934abe97f15393d01bac8c0f258ed434b2ab9d5dd51af3d1e350f3f64aff',
    'tools/verify/lean_spec.py': '8d087d6bb314d3a97da89a6a168841b21c598526e8ab45e33812d7869402976d',
}


def reviewed(root, inputs):
    for name, digest in NATIVE.items():
        assert inputs[name] == digest, f'review native evidence: {name}'
    src = (root/'src/ffi_neon_hybrid.rs').read_text()
    trace = (root/'src/trace.rs').read_text()
    platform = (root/'src/platform.rs').read_text()
    for text, start, digest in (
        (src, 'unsafe fn hash_chunk_with<', '9d6fc7a05e158e9c6be6ff211130cafac6b7bf0939f0b1d437d4564ec6ef21b9'),
        (src, 'pub fn hash_two_chunks_unrolled(', 'f4627cd67d413f9d4168dcf836648d82e346819b176434efbdf9f7c407d0c625'),
        (platform, 'impl Drop for Sme2Turn {', '464ec49d3b9b9565a615296fefa41f26935dfabd9cafabc60dc3eb8cae7637f4'),
        (src, 'fn call_in_place<', '9c277a5d2d453ad070503aaa5ed9c276a0fd56654f2506b0aa85501f452cbfc2'),
        (trace, 'pub(crate) fn ran_kernel(', '7e201abdd2e838ca0565cbec0a3445abb72659d82cda509ba8bb3c3c83f83959')):
        assert text.count(start) == 1
        i = text.index(start)
        body = text[i:text.index('\n}', i)+2]
        assert sha256(body.encode()).hexdigest() == digest, f'review native boundary: {start}'
    # Include the extern block's ABI, attributes and signatures of c1 and c1u.
    start, stop = 'mod asm {', '        pub fn blake3_servil_hybrid_k1('
    assert src.count(start) == src.count(stop) == 1
    externs = src[src.index(start):src.index(stop)]
    assert sha256(externs.encode()).hexdigest() == '0e956c07a330ac613ec48addffb03873bb29c1d83a385e813aca6b516370d8b8'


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
    """Keep the slice backing both prefix pointers. Only the two
    forwarding declarations take the raw-pointer type; no call edits.
    """
    source, model = b'ConstRawPtr', b'PrefixPtr'
    assert funs.count(source) == 2 and model not in funs
    call = b'core.slice.Slice.as_ptr '
    assert funs.count(call) == 6
    for reader in (b'hash_one_block_root', b'hash_one_chunk_root', b'neon_hybrid.hash_chunk_slice_unrolled'):
        header = b'def ' + reader + b'\n'
        assert funs.count(header) == 1 and funs.partition(header)[2].partition(b'\n\n')[0].count(call) == 2
    for fn in (b'hash_chunk', b'hash_chunk_unrolled'):
        header = b'def neon_hybrid.' + fn + b'\n  (input : ConstRawPtr Std.U8) (blocks : Std.Usize)'
        assert funs.count(header) == 1
    bound = funs.replace(source, model)
    assert bound.replace(model, source) == funs
    return bound


def bind(raw, gen, tr, crate, diagnostics, models):
    """Check Runtime, Pending, TweakGroups and RootCalls in LLBC and Aeneas."""
    opaque = {d['def_id']: d['lean_name'] for d in tr['functions'] if d['is_opaque'] and d['is_local']}
    assert set(opaque.values()) == set(CUTS.values()) and len(opaque) == len(CUTS)
    local = [d for d in crate['fun_decls'] if d and d['item_meta']['is_local']]
    assert all(d['body'] == 'Opaque' or 'Structured' in d['body'] for d in local)
    assert set(opaque) == {d['def_id'] for d in local if d['body'] == 'Opaque'}
    assert {d['lean_name'] for d in tr['functions'] if d['is_opaque']} == models | set(CUTS.values())
    assert {p.name for p in raw.glob('*.lean')} == {
        'Funs.lean','Types.lean','FunsExternal_Template.lean','TypesExternal_Template.lean'}
    assert [d['lean_name'] for d in tr['types'] if d['lean_file']=='TypesExternal_Template.lean'] == [CHUNKS]
    t = (raw/'TypesExternal_Template.lean').read_text()
    assert re.findall(r'^axiom (.*)$', t, re.M) == [CHUNKS+' (T : Type _) : Type']
    funs = (raw/'Funs.lean').read_bytes()
    warnings = iterator_models(diagnostics, funs)
    assert funs.count(b'Iterator.zip.trait_default') == 3
    assert funs.count(b'Zip.Insts.CoreIterTraitsIteratorIteratorPair.next') == 3
    ns = b'namespace actual_api\n'
    host = b'variable [host : Runtime] [pending : Pending] [groups : TweakGroups] [hot : RootCalls]\n'
    # Parameter `platform` shadows the namespace in one invocation.
    # Keep this qualification independent of the dispatcher's reversible bindings.
    use = b'platform.Platform.compress_in_place platform '
    assert funs.count(ns) == funs.count(use) == 1
    qualified = b'actual_api.' + use
    bound = funs.replace(ns, ns+host).replace(use, qualified)
    assert bound.replace(host, b'').replace(qualified, use) == funs
    (gen/'Api').mkdir()
    (gen/'Api/Types.lean').write_bytes((raw/'Types.lean').read_bytes())
    (gen/'Api/Funs.lean').write_bytes(bind_prefix(bind_dispatch(bound)))
    template = (raw/'FunsExternal_Template.lean').read_text()
    (gen/'Signatures.lean').write_text(signatures(template, funs, models))
    return warnings


def signatures(template, funs, models):
    """Type-check every supplied service under the same pointer model."""
    assert b'CoreOpsDropDrop' not in funs, 'review destructor invocation'
    examples = ['import Api.Funs', 'open Aeneas Aeneas.Std Result actual_api',
                'example (T : Type) : Type := actual_api.'+CHUNKS+' T']
    seen = set()
    for name, sig in re.findall(r'^axiom\s+([\w.]+)(.*?)(?=\n\n|\Z)', template, re.M | re.S):
        assert name not in seen
        seen.add(name)
        if name == DROP:
            assert ' '.join(sig.split()) == ': platform.Sme2Turn → Result platform.Sme2Turn'
            continue
        pointer = name in ('core.slice.Slice.as_ptr', 'neon_hybrid.hash_chunk_with')
        assert sig.count('ConstRawPtr') == int(pointer) and 'PrefixPtr' not in sig
        sig = sig.replace('ConstRawPtr', 'PrefixPtr')
        ext = name in CUTS.values()
        slot = ('RootCalls' if name in HOT.values() else 'TweakGroups' if name == GROUPS
                else 'Pending' if name in PENDING.values() else 'Runtime')
        args = (' r' if ext else '') + ''.join(' '+v for v in re.findall(r'[({](\w+)\s*:\s+', sig))
        examples.append('example' + (f' (r : {slot})' if ext else '') + sig.rstrip() +
                        ' := @actual_api.' + name + args)
    assert seen == models | set(CUTS.values()) and len(seen) == template.count('axiom')
    return '\n'.join(examples)+'\n'
