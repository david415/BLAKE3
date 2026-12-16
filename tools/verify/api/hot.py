"""Keep the two borrows of hash_one_block_root separate in Charon LLBC.

The pinned Aeneas cannot join `last = full` and `last = &padded`
(InterpReduceCollapse.ml:1151). Distribute the common suffix through that
one match, without changing a Rust file or any operation/operand. Retain
both LLBC files. Validate both paths from disk and emit their order proof
for the same kernel replay as the Rust claims. See Flow.lean for scope.
"""
from hashlib import sha256
import json


NAME = {'Untagged': {
    'parent': {'Untagged': {'parent': None, 'elem': {'Ident': ['blake3_servil_core', 0]}}},
    'elem': {'Ident': ['hash_one_block_root', 0]},
}}
LINEAR = {'StorageLive', 'StorageDead', 'Assign', 'Borrowck', 'Call'}


def _bytes(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def _op(s):
    k = s['kind']
    if isinstance(k, str):
        return k
    name, = k
    return name


def _match(program):
    # --no-dedup-serialized-ast: no numbered serialization aliases whose
    # definition/use order could change when duplicating a statement.
    decl, = (d for d in program['translated']['fun_decls'] if d and d['item_meta']['name'] == NAME)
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
    steps, i, full, partial = _match(program)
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
        steps, i, left, right = _match(program)
        pre = list(map(atom, steps[:i]))
        a, b, tail = [list(map(atom, arm)) for arm in (left, right, steps[i+1:])]
        left.clear()
        right.clear()
        tag = atom(steps[i])  # includes both branch headers, not their bodies
        steps.clear()
        return _bytes(program), (pre, tag, a, b, tail)

    rest, p = read(original)
    rest2, q = read(target)
    assert rest == rest2 and p[:2] == q[:2], 'changed outside the two arms and suffix'
    assert p[4] and not q[4] and p[2] + p[4] == q[2] and p[3] + p[4] == q[3], 'changed statement path'

    def literal(plan):
        return '⟨' + ', '.join(map(str, plan)) + '⟩'

    proof.write_text(f'''import Flow
namespace HotFlow

def original : Plan := {literal(p)}
def separated : Plan := {literal(q)}

theorem checked {{State Stop : Type}} (e : Effects State Stop) (s : State) :
    execute e original s = execute e separated s :=
  distribute e original separated rfl rfl rfl rfl s
end HotFlow
''')
    return dict(function='hash_one_block_root', prefix=len(p[0]), arms=[len(p[2]), len(p[3])],
                shared=len(p[4]), paths=[len(q[2]), len(q[3])],
                atoms=[sha256(obj).hexdigest() for obj in ids])
