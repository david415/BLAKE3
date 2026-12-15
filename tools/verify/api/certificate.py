"""Replay terms only, using this local script, Lean and an independently chosen digest.

    python3 -I -B certificate.py proof.ndjson TRUSTED_POLICY.json dev|release

Does NOT run Cargo, Lean elaboration or scripts from the proof's directory.
This checks a particular proof, not its source correspondence or a binary.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}


def inspect(path, claims, definitions):
    names = {0: ''}
    declarations = {}

    def add(kind, item):
        name = names[item['name']]
        assert name and name not in declarations
        assert not item.get('isUnsafe', False) and item.get('safety', 'safe') == 'safe', name
        if kind == 'opaque':
            assert name.startswith(('Aeneas.Std.', 'System.Platform.', 'String.Internal.', 'Lean.')), name
        declarations[name] = kind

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
            elif 'ie' not in row and 'il' not in row:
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
    return dict(lean=meta['lean'], declarations=len(declarations), axioms=sorted(AXIOMS),
                claims=list(claims), definitions=sorted(set(definitions)))


def replay(path, expected, claims, definitions):
    if not __debug__:
        raise SystemExit('require assertions')
    assert path.is_file() and 0 < path.stat().st_size < 512*1024*1024
    assert sha256(path.read_bytes()).hexdigest() == expected, 'wrong proof digest'
    result = inspect(path, claims, definitions)
    tool = Path(os.environ['LEANBIN']).resolve()/'leanchecker'
    env = os.environ.copy()
    for name in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT'):
        env.pop(name, None)
    msg = subprocess.check_output(['timeout', '-k', '2s', '42s', tool, '--from-export', path.resolve()],
                                  timeout=46, env=env, stderr=subprocess.STDOUT, text=True)
    assert msg.strip() == 'Lean default kernel accepts the solution', msg[-1000:]
    assert sha256(path.read_bytes()).hexdigest() == expected
    return result | dict(sha256=expected, size=path.stat().st_size, kernel=sha256(tool.read_bytes()).hexdigest())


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
