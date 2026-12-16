"""Separate the full and padded borrows of `last` in three functions.

The pinned Aeneas cannot join them (InterpReduceCollapse.ml:1151).
Distribute each common suffix through its one Result match without changing
any operation or operand. Compare the entire remaining crate and both
paths of each match, and emit three order proofs. See Flow.lean for scope.
"""
from hashlib import sha256
import json


def _path(*parts):
    parent = None
    for part in ('blake3_servil_core', *parts):
        parent = {'Untagged': {'parent': parent, 'elem': {'Ident': [part, 0]}}}
    return parent


# Fixed, trusted Lean identifier suffixes. No strings from LLBC enter Lean.
READERS = {'': _path('hash_one_block_root'), 'Chunk': _path('hash_one_chunk_root'),
           'Unrolled': _path('neon_hybrid', 'hash_chunk_slice_unrolled')}
LINEAR = {'StorageLive', 'StorageDead', 'Assign', 'Borrowck', 'Call'}


def _bytes(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def _op(s):
    k = s['kind']
    if isinstance(k, str):
        return k
    name, = k
    return name


def _match(program, name):
    # --no-dedup-serialized-ast: no numbered serialization aliases whose
    # definition/use order could change when duplicating a statement.
    decl, = (d for d in program['translated']['fun_decls'] if d and d['item_meta']['name'] == name)
    assert decl['item_meta']['is_local'] and not decl['item_meta']['has_errors']
    steps = decl['body']['Structured']['body']['statements']
    i, = (i for i, s in enumerate(steps) if _op(s) == 'Switch' and
          'Discriminant' in s['kind']['Switch']['data']['scrutinee'])
    switch = steps[i]['kind']['Switch']
    assert switch['data']['fallback'] is None
    assert [(key['Untagged']['kind']['Discriminant'][1], branch)
            for key, branch in switch['data']['branches']] == [(0, 0), (1, 1)]
    left, right = switch['branches']
    return steps, i, left['statements'], right['statements']


def distribute(original, target):
    program = json.loads(original.read_bytes())
    for name in READERS.values():
        steps, i, full, partial = _match(program, name)
        suffix = steps[i+1:]
        assert full and partial and suffix and _op(suffix[-1]) == 'Return'
        assert all(_op(s) in LINEAR for s in full + partial + suffix[:-1])
        # The statement IDs/spans of the shared instructions stay identical
        # on both paths. They are not branch destinations in structured LLBC.
        full.extend(suffix)
        partial.extend(suffix)
        del steps[i+1:]
    with target.open('xb') as out:
        out.write(json.dumps(program, separators=(',', ':'), allow_nan=False).encode())


def validate(original, target, proof):
    """Intern complete JSON nodes (not hashes), including the match header.
    Strip only those nodes before comparing everything else in the crate.
    No input text other than fresh nonnegative numbers goes into Lean.
    """
    ids = {}

    def atom(obj):
        return ids.setdefault(_bytes(obj), len(ids))

    def read(path):
        program = json.loads(path.read_bytes())
        plans = {}
        for label, name in READERS.items():
            steps, i, left, right = _match(program, name)
            pre = list(map(atom, steps[:i]))
            a, b, tail = [list(map(atom, arm)) for arm in (left, right, steps[i+1:])]
            left.clear()
            right.clear()
            tag = atom(steps[i])  # includes both branch headers, not their bodies
            steps.clear()
            plans[label] = pre, tag, a, b, tail
        return _bytes(program), plans

    rest, first = read(original)
    rest2, second = read(target)
    assert rest == rest2, 'changed outside the three functions'

    def literal(plan):
        return '⟨' + ', '.join(map(str, plan)) + '⟩'

    lines = ['import Flow\nnamespace HotFlow\n']
    records = {}
    for label in READERS:
        p, q = first[label], second[label]
        assert p[:2] == q[:2], 'changed selector or prefix'
        assert p[4] and not q[4] and p[2] + p[4] == q[2] and p[3] + p[4] == q[3], 'changed statement path'
        lines.append(f'''
def original{label} : Plan := {literal(p)}
def separated{label} : Plan := {literal(q)}

theorem checked{label} {{State Stop : Type}} (e : Effects State Stop) (s : State) :
    execute e original{label} s = execute e separated{label} s :=
  distribute e original{label} separated{label} rfl rfl rfl rfl s
''')
        records[label or 'Block'] = dict(prefix=len(p[0]), arms=[len(p[2]),len(p[3])],
                                          shared=len(p[4]), paths=[len(q[2]),len(q[3])])
    proof.write_text(''.join(lines) + 'end HotFlow\n')
    return dict(plans=records, atoms=[sha256(obj).hexdigest() for obj in ids])
