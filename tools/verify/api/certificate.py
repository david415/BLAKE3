"""Replay terms only, using this local script, Lean and an independently chosen digest.

    python3 -I -B certificate.py proof.ndjson TRUSTED_POLICY.json dev|release

Does NOT run Cargo, Lean elaboration or scripts from the proof's directory.
This checks a particular proof, not its source correspondence or a binary.
"""
from array import array
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}


# Additional path policy for the two suites with the full serial caller.
# All suites also require every name in the supplied policy.
PROOF_PATHS = {
    'Entry.derive': ('Entry.equivalent', 'Entry.first', 'Entry.context', 'Blake3.derive_key'),
    'Entry.equivalent': ('Entry.receiver', 'Entry.hash_with', 'actual_api.Hash.as_bytes', 'Entry.output'),
    'Entry.context': ('Entry.regular', 'Serial.from_platform', 'Serial.route', 'Backend.serial', 'Walk.hash',
                      'actual_api.throughput.context_key', 'Blake3.blake3', 'Blake3.DERIVE_KEY_CONTEXT'),
    'Entry.hash_with': ('Entry.mode', 'OneBlock.load', 'OneBlock.scratch', 'Entry.cold', 'Entry.context',
                        'actual_api.convenience.hash_with', 'Blake3.DERIVE_KEY_MATERIAL'),
    'Entry.receiver': ('Entry.prepare', 'Entry.mode', 'OneBlock.setup', 'HashAll.hash', 'Backend.serial',
                       'actual_api.throughput.TreeHasher.hash'),
    'Entry.window': ('OneBlock.derive', 'Entry.context', 'actual_api.throughput.TreeHasher.compress_at',
                     'Blake3.derive_key'),
}
# Require actual use of the publication and compression results on Arm.
# Unused theorems about the same operations would also be exportable.
ARM_PATHS = {
    'Launch.reused': ('Launch.inspected',),
    'Launch.short': ('Launch.invoke', 'Launch.first', 'Launch.published',
                     'Serial.plain_short', 'Serial.keyed_short', 'Serial.derive_short',
                     'actual_api.convenience.hash', 'actual_api.convenience.hash_with'),
    'Launch.first': ('Launch.inspected', 'Launch.slow', 'Launch.record_step', 'Launch.replace'),
    'Launch.too_early': ('Launch.premature', 'actual_api.convenience.hash'),
    'Serial.plain_short': ('Serial.short', 'Blake3.hash'),
    'Serial.keyed_short': ('Serial.short', 'Blake3.keyed_hash'),
    'Serial.derive_short': ('Serial.short', 'Entry.context_from', 'Entry.first', 'Blake3.derive_key'),
    'Serial.short': ('Serial.local_turn', 'ChunkKernel.ordinary', 'ChunkKernel.calls_iff'),
    'HashAll.one_plain': ('ChunkKernel.unrolled', 'ChunkKernel.one', 'ChunkKernel.calls_iff'),
    'ChunkKernel.calls_iff': ('ChunkProgram.unique', 'ChunkKernel.agreement'),
    'ChunkKernel.agreement': ('ChunkProgram.checked', 'ChunkProgram.leading', 'ChunkProgram.run'),
}
ARM_CODE_PATHS = {
    'Launch.invoke': tuple('actual_api.' + n for n in (
        'initialize', 'self_test.ensure', 'platform.is_initialized', 'self_test.ensure_slow_loop.body',
        'self_test.run_checks', 'platform.Platform.record_loop.body', 'platform.with_platform',
        'core.sync.atomic.AtomicU64Align8U64.compare_exchange', 'core.sync.atomic.AtomicU64Align8U64.store',
        'core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak', 'Hash.as_bytes')),
    'actual_api.platform.Platform.detect': ('actual_api.platform.not_initialized',
        'actual_api.core.intrinsics.transmute', 'actual_api.core.sync.atomic.AtomicU16Align2U16.load'),
    'actual_api.convenience.hash': ('actual_api.platform.Platform.detect', 'actual_api.hash_serial_cold'),
}
WALK = tuple('actual_api.' + name for name in (
    'hash_serial_on', 'tree.hash', 'tree.hash_tree', 'tree.root_children', 'tree.wide',
    'tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunk_root',
    'tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.parent_root'))
CONTEXT = ('actual_api.throughput.context_key', 'actual_api.domain.Domain.from_mode',
           'actual_api.platform.words_from_le_bytes_32')
CODE_PATHS = {
    'Entry.prepare': CONTEXT + ('actual_api.throughput.TreeHasher.new',
                                'actual_api.throughput.TreeHasher.impl.on_this_core'),
    'actual_api.convenience.hash_with': CONTEXT + WALK + (
        'actual_api.Mode.key', 'actual_api.Mode.key_and_flags', 'actual_api.hash_serial_cold',
        'actual_api.core.mem.maybe_uninit.MaybeUninit.write'),
    'actual_api.throughput.context_key': WALK + ('actual_api.core.str.Str.as_bytes', 'actual_api.hash_serial',
                                                'actual_api.hash_serial_from', 'actual_api.DERIVE_KEY_CONTEXT'),
    'actual_api.throughput.TreeHasher.hash': WALK + ('actual_api.throughput.TreeHasher.turn',
                                                    'actual_api.platform.Sme2Turn.impl.platform'),
}


def require_paths(names, declarations, bodies, edges, paths, *, code):
    count = 0
    for root, targets in paths.items():
        assert declarations[root] == ('def' if code else 'thm'), root
        missing = set(targets)
        assert missing and root not in missing and len(missing) == len(targets)
        stack = [bodies[root][1]] if code else list(bodies[root])
        seen = {-1}
        while stack and (missing or code):
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            if i >= 0:
                stack.extend(edges[3*i:3*i+3])
                continue
            name = names[-2-i]
            if code:
                # A proof may use C2SP, a witness, or a theorem. An operation
                # must reach its callees without following any theorem bodies.
                if declarations.get(name) != 'def':
                    continue
                assert not name.startswith('Blake3.') and name not in (
                    'Entry.output', 'Entry.domainOf', 'Walk.exampleOps', 'OneBlock.exampleHost'), (root, name)
                if root == 'actual_api.throughput.TreeHasher.hash':
                    assert name not in CONTEXT, f'repeated hash calls key setup: {name}'
                stack.append(bodies[name][1])
            else:
                stack.extend(bodies.get(name, ()))
            missing.discard(name)
        assert not missing, f'{root}: missing dependency paths to {sorted(missing)}'
        count += len(targets)
    return count


def inspect(path, claims, definitions):
    names = {0: ''}
    declarations = {}
    arm = 'ChunkKernel.Calls' in definitions or bool(ARM_PATHS.keys() & set(claims))
    paths = PROOF_PATHS | ARM_PATHS if arm else PROOF_PATHS
    code = CODE_PATHS | ARM_CODE_PATHS if arm else CODE_PATHS
    entry = arm or bool(PROOF_PATHS.keys() & set(claims)) or 'Entry.prepare' in definitions
    bodies = {}
    # At most three outgoing expression edges; -1 empty and -2-i name i.
    edges = array('i')

    def add(kind, item):
        name = names[item['name']]
        assert name and name not in declarations
        assert not item.get('isUnsafe', False) and item.get('safety', 'safe') == 'safe', name
        if kind == 'opaque':
            assert name.startswith(('Aeneas.Std.', 'System.Platform.', 'String.Internal.', 'Lean.')), name
        declarations[name] = kind
        if entry and kind in ('def', 'thm', 'opaque', 'types', 'ctors'):
            bodies[name] = (item['type'], item.get('value', -1))

    with path.open('rb') as stream:
        meta = json.loads(next(stream))['meta']
        assert meta['lean'] == {'version': '4.36.0', 'githash': LEAN}
        assert meta['format']['version'] == '3.1.0'
        for line in stream:
            row = json.loads(line)
            if 'in' in row:
                t = row.get('str') or row['num']
                assert row['in'] not in names
                names[row['in']] = (names[t['pre']]+'.'+str(t.get('str', t.get('i')))).lstrip('.')
            elif 'ie' in row:
                if not entry:
                    continue
                assert row.pop('ie') * 3 == len(edges)
                (tag, e), = row.items()
                a = b = c = -1
                if tag == 'app':
                    a, b = e['fn'], e['arg']
                elif tag == 'const':
                    a = -2 - e['name']
                elif tag == 'proj':
                    a, b = e['struct'], -2 - e['typeName']
                elif tag in ('lam', 'forallE', 'letE'):
                    a, b, c = e['type'], e['body'], e.get('value', -1)
                else:
                    assert tag in ('strVal', 'natVal', 'sort', 'bvar'), tag
                edges.extend((a, b, c))
            elif 'il' not in row:
                (kind, item), = row.items()
                if kind == 'inductive':
                    for part in ('types', 'ctors', 'recs'):
                        for declaration in item[part]:
                            add(part, declaration)
                else:
                    assert kind in ('def', 'thm', 'opaque', 'axiom', 'quot')
                    add(kind, item)
    assert {n for n,k in declarations.items() if k == 'axiom'} == AXIOMS
    assert not {'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat'} & declarations.keys()
    assert claims and definitions, 'require theorem and definition names'
    for n in claims:
        assert declarations.get(n) == 'thm', n
    for n in definitions:
        assert declarations.get(n) == 'def', n
    result = dict(lean=meta['lean'], declarations=len(declarations), axioms=sorted(AXIOMS),
                  claims=list(claims), definitions=sorted(set(definitions)))
    if entry:
        assert paths.keys() <= set(claims) and code.keys() <= set(definitions)
        graph = names, declarations, bodies, edges
        result.update(proof_paths=require_paths(*graph, paths, code=False),
                      execution_paths=require_paths(*graph, code, code=True))
    return result


def replay(path, expected, claims, definitions):
    if not __debug__:
        raise SystemExit('require assertions')
    assert path.is_file() and 0 < path.stat().st_size < 512*1024*1024
    assert sha256(path.read_bytes()).hexdigest() == expected, 'wrong proof digest'
    result = inspect(path, claims, definitions)
    tools = Path(os.environ['LEANBIN']).resolve()
    env = os.environ.copy()
    for name in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT'):
        env.pop(name, None)
    checkers = {}
    for name, limit in (('leanchecker', 42), ('leanchecker-paranoid', 90)):
        tool = tools / name
        msg = subprocess.check_output(['timeout', '-k', '2s', f'{limit}s', tool, '--from-export', path.resolve()],
                                      timeout=limit+4, env=env, stderr=subprocess.STDOUT, text=True)
        assert msg.strip() == 'Lean default kernel accepts the solution', (name, msg[-1000:])
        assert sha256(path.read_bytes()).hexdigest() == expected, 'export changed during replay'
        checkers[name] = sha256(tool.read_bytes()).hexdigest()
    return result | dict(sha256=expected, size=path.stat().st_size, kernel=checkers['leanchecker'], checkers=checkers)


def from_policy(path, policy, profile):
    """Exact export and required declarations from the user's trusted policy.

    The digest commits to the types, bodies and their dependencies as well
    as the names. A new export needs a new review even if all names match.
    """
    if not __debug__:
        sys.exit('require assertions')
    assert policy['format'] == 1 and set(policy['axioms']) == AXIOMS
    assert set(policy['exports']) == {'dev', 'release'}
    assert policy['exports']['dev']['sha256'] != policy['exports']['release']['sha256']
    selected = policy['exports'][profile]
    assert path.stat().st_size == selected['size']
    return replay(path, selected['sha256'], policy['claims'], policy['definitions'])


if __name__ == '__main__':
    if len(sys.argv) != 4 or sys.argv[3] not in ('dev','release'):
        sys.exit(__doc__)
    result = from_policy(Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_bytes()), sys.argv[3])
    print('Accepted Lean terms only:', result['sha256'], result['claims'])
