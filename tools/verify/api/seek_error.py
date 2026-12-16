"""Bind the two opaque io::Error::new(&str) calls in OutputReader::seek.

Aeneas b89ab1e cannot represent dyn Error in the stdlib *type witness*
for E: Into<Box<dyn Error + Send + Sync>>. Here E is &str. Keep the kind,
message and call, and provide the opaque constructor at this concrete
boundary. No value or operation in the reader is replaced. This is a
checked extraction adapter, not a proof of LLBC or standard-library code.
"""
from hashlib import sha256
import json


def nodes(value):
    if isinstance(value, list):
        for obj in value:
            yield from nodes(obj)
    elif isinstance(value, dict):
        yield value
        for obj in value.values():
            yield from nodes(obj)


def name(decl):
    path = decl['item_meta']['name']
    parts = []
    while path:
        node = path['Untagged']
        (kind, value), = node['elem'].items()
        parts.append(value[0] if kind == 'Ident' else kind)
        path = node['parent']
    return '::'.join(reversed(parts))


def check_inputs(doc, src, target, profile, charon):
    assert doc['charon_version'] == charon and doc['has_errors'] is False
    crate = doc['translated']
    assert crate['preset'] == 'Aeneas' and crate['crate_name'] == 'blake3_servil'
    host, = crate['target_information']
    assert host['key'] == target and host['value']['target_pointer_size'] == 8 and host['value']['is_little_endian']
    assert profile in ('dev', 'release')
    assert crate['runtime_checks'] == dict(ub_checks=profile == 'dev', overflow_checks=profile == 'dev',
                                           contract_checks=False)
    inputs = {}
    for f in crate['files']:
        if f and f['crate_name'] == 'blake3_servil':
            rel = f['name']['Local']
            file = src / rel
            assert rel not in inputs and file.resolve().is_relative_to(src.resolve()), rel
            data = file.read_bytes()
            assert f['contents'].encode() == data, rel
            inputs[rel] = sha256(data).hexdigest()
    assert {'threads/src/' + n + '.rs' for n in ('lib', 'block', 'wrappers', 'io')} <= inputs.keys()
    return inputs


def shared_str(ty):
    _, element, kind = ty['Untagged']['Ref']
    return kind == 'Shared' and element['Untagged']['Adt']['builtin'] == 'Str'


def error_box(crate, ty):
    box = ty['Untagged']['Adt']
    assert box['builtin'] == 'Box' and name(crate['type_decls'][box['id']]) == 'alloc::boxed::Box'
    dynamic, = box['generics']['types']
    binder = dynamic['Untagged']['DynTrait']['binder']
    assert binder['skip_binder'] == {'Untagged': {'TypeVar': {'Bound': [0, 0]}}}
    clauses = binder['params']['trait_clauses']
    assert [name(crate['trait_decls'][c['trait_']['skip_binder']['id']]) for c in clauses] == [
        'core::error::Error', 'core::marker::Send', 'core::marker::Sync']


def calls(crate, seek, new, into_id, impl_id):
    """Check every use before touching any dictionary. Even a third call
    outside `seek` requires a new review. The argument *values* (including
    the selected error kinds) are inputs to the proof, not checked here.
    """
    target = {'Fun': new['def_id']}
    assert sum(n == target for n in nodes(crate['fun_decls'])) == 2
    result = []
    for node in nodes(seek['body']['Structured']):
        call = node.get('call')
        if not call or call['func'].get('Regular', {}).get('kind') != target:
            continue
        k, msg = call['args']
        assert k['Move']['ty'] == new['signature']['inputs'][0] and shared_str(msg['Move']['ty'])
        params = call['func']['Regular']['generics']
        assert not params['regions'] and not params['const_generics']
        ty, = params['types']
        assert shared_str(ty)
        proof, = params['trait_refs']
        witness = proof['skip_binder']['Untagged']
        assert witness['trait_decl_ref']['id'] == into_id
        via = witness['kind']['TraitImpl']
        assert name(crate['trait_impls'][via['id']]) == 'core::convert::Impl'
        inner, = via['generics']['trait_refs']
        assert inner['skip_binder']['Untagged']['kind']['TraitImpl']['id'] == impl_id
        result.append(params)
    assert len(result) == 2
    return result


def bind(crate, change):
    functions = crate['fun_decls']

    def get(expected, local=False):
        f, = [d for d in functions if d and name(d) == expected]
        assert functions[f['def_id']] is f and not f['item_meta']['has_errors']
        assert f['item_meta']['is_local'] is local
        if not local:
            assert f['body'] == 'Opaque'
        return f

    seek = get('blake3_servil::wrappers::Impl::seek', local=True)
    file_id = seek['item_meta']['span']['Untagged']['data']['file_id']
    assert crate['files'][file_id]['name'] == {'Local': 'threads/src/wrappers.rs'}
    trait = seek['src']['TraitImpl']['impl_ref']['id']
    assert name(crate['trait_decls'][crate['trait_impls'][trait]['impl_trait']['id']]) == 'core::io::seek::Seek'
    new = get('alloc::io::error::Impl::new')
    sig, params = new['signature'], new['generics']
    assert not sig['is_unsafe'] and not sig['is_variadic']
    assert not (params['regions'] or params['const_generics'] or params['outlives'] or params['trait_type_constraints'])
    assert len(params['types']) == 1
    kind, message = sig['inputs']
    assert name(crate['type_decls'][kind['Untagged']['Adt']['id']]) == 'core::io::error::ErrorKind'
    assert name(crate['type_decls'][sig['output']['Untagged']['Adt']['id']]) == 'core::io::error::Error'
    assert sig['output'] == new['src']['InherentImpl']['self_ty']
    clause, = params['trait_clauses']
    into = clause['trait_']['skip_binder']
    assert name(crate['trait_decls'][into['id']]) == 'core::convert::Into'
    arg, boxed = into['generics']['types']
    assert arg == message == {'Untagged': {'TypeVar': {'Free': 0}}}
    error_box(crate, boxed)

    convert = get('alloc::boxed::convert::Impl::from')
    string, = convert['signature']['inputs']
    assert shared_str(string)
    error_box(crate, convert['signature']['output'])
    index = convert['src']['TraitImpl']['impl_ref']['id']
    foreign = crate['trait_impls'][index]
    assert name(foreign) == 'alloc::boxed::convert::Impl' and not foreign['item_meta']['is_local']
    assert name(crate['trait_decls'][foreign['impl_trait']['id']]) == 'core::convert::From'
    method, = foreign['methods']
    assert method['skip_binder']['id'] == convert['def_id']
    for args in calls(crate, seek, new, into['id'], index):
        change(args, 'trait_refs', [])
    change(params, 'trait_clauses', [])
    change(functions, convert['def_id'], None)
    change(crate['trait_impls'], index, None)
    removed = [{'Fun': convert['def_id']}, {'TraitImpl': index}]
    order = crate['ordered_decls'].copy()
    for key in removed:
        (k, n), = key.items()
        order.remove({k: {'NonRec': n}})
    change(crate, 'ordered_decls', order)
    for k in ('item_names', 'short_names'):
        change(crate, k, [x for x in crate[k] if x['key'] not in removed])
    assert not any('DynTrait' in n for n in nodes(crate)), 'unexpected dynamic trait use'


def adapt(original, dest, src, target, profile, charon):
    raw = original.read_bytes()
    doc = json.loads(raw)
    inputs = check_inputs(doc, src, target, profile, charon)
    undo = []

    def change(node, key, value):
        undo.append((node, key, node[key]))
        node[key] = value

    bind(doc['translated'], change)
    with dest.open('xb') as out:
        out.write(json.dumps(doc, separators=(',', ':'), allow_nan=False).encode())
    translated = dest.read_bytes()
    assert json.loads(translated) == doc
    for node, key, value in reversed(undo):
        node[key] = value
    assert doc == json.loads(raw), 'unaccounted LLBC change'
    return dict(inputs=inputs, charon_sha256=sha256(raw).hexdigest(),
                api_sha256=sha256(translated).hexdigest(), opaque_error_calls=2)
