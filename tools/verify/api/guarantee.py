#!/usr/bin/env python3
"""Say what a checked proof export gives a caller of the Rust API, and what it still assumes.

A *result* is a checked theorem whose statement itself names a public Rust
function and a C2SP BLAKE3 definition. For each result, list the premises its
driver declares and sort them: checked against the release machine code in
this run, or still assumed. A premise this file does not know is an error, so
a new assumption cannot go unreported.

This reads statements, not meanings. It does not decide for which inputs a
theorem applies, and a premise marked as checked was checked by the chunk
tool outside Lean. Read the named theorem before relying on it.
"""
from array import array
from importlib import import_module
import json
from pathlib import Path
import sys

SPEC = 'Blake3.'
RUST = 'actual_api.'
# Callable public items. Type names and their fields are in most statements and say nothing.
PUBLIC = ('convenience.hash', 'convenience.hash_with', 'convenience.hash_xof', 'throughput.hash_blocks',
          'throughput.hash_many', 'throughput.context_key', 'throughput.TreeHasher.hash',
          'throughput.TreeHasher.root_hash', 'throughput.TreeHasher.compress_at',
          'throughput.TreeHasher.compress_many_at_trunc16', 'initialize')
ARM, X86 = 'arm-chunk', 'x86-chunk'
CHECKED, BUNDLE, ASSUMED = 'checked', 'bundle', 'assumed'
# Every label used by an entry driver. `X if Y` is reported as X.
PREMISES = {
    'ChunkKernel.Calls false': (CHECKED, ARM, 'the ordinary Arm64 chunk worker returns the checked program\'s words'),
    'ChunkKernel.Calls true': (CHECKED, ARM, 'the unrolled Arm64 chunk worker returns the checked program\'s words'),
    'X86Chunk.Kernel': (CHECKED, X86, 'the selected x86-64 chunk-root kernel returns the checked program\'s words'),
    'X86Chunk.Padding': (CHECKED, X86, '`pad_block` writes the input bytes followed by zeros for lengths 0..=64'),
    # x86/Route.lean: `abbrev Lower := HashAll.Inputs`. The two families share labels, not meanings.
    'Serial.Lower': {'aarch64': (BUNDLE, ('Ready', 'HashAll.Available', 'C1', 'ChunkKernel.Calls false', 'Walk.Batches')),
                     'x86': (BUNDLE, ('HashAll.Inputs',))},
    # `Launch.long` takes the bundle on the published runtime, where its `ready` field is a theorem.
    'Serial.Lower after startup': {'aarch64': (BUNDLE, ('HashAll.Available', 'C1', 'ChunkKernel.Calls false', 'Walk.Batches')),
                                   'x86': (BUNDLE, ('C1_x86', 'Backend.OpenRows'))},
    'HashAll.Inputs': {'aarch64': (BUNDLE, ('Ready', 'ChunkKernel.Calls true', 'HashAll.Pairs', 'C1u',
                                            'HashAll.Available', 'C1', 'Walk.Batches')),
                       'x86': (BUNDLE, ('Ready', 'C1_x86', 'Backend.OpenRows'))},
    'X86Chunk.Laws': (BUNDLE, ('X86Chunk.Kernel', 'X86Chunk.Padding')),
    'Ready': (ASSUMED, 'startup has published a detected platform'),
    'detected platform': (ASSUMED, 'x86-64 detection returned the platform the theorem names'),
    'C1': (ASSUMED, 'the one-block compression kernel returns the C2SP compression words'),
    'C1_x86': (ASSUMED, 'the x86-64 one-block compression kernel returns the C2SP compression words'),
    'C1u': (ASSUMED, 'a premise of the theorem; read it there'),
    'C1out': (ASSUMED, 'the one-block chunk call writes the C2SP compression words'),
    'HashAll.Pairs': (ASSUMED, 'the two-chunk helper returns both unrooted chunk values'),
    'pair result': (ASSUMED, 'a premise of the theorem; read it there'),
    'HashAll.Available': (ASSUMED, 'taking the SME2 turn succeeds'),
    'Walk.Batches': (ASSUMED, 'a premise of the theorem; read it there'),
    'Walk.Laws': (ASSUMED, 'a premise of the theorem; read it there'),
    'Backend.OpenRows': (ASSUMED, 'the two x86-64 batch operations and the single-chunk services return their rows'),
    'Wide': (ASSUMED, 'a premise of the theorem; read it there'),
    'Serial.Prefetch': (ASSUMED, 'the prefetch call returns'),
    'Tweak.Groups': (ASSUMED, 'the grouped tweak kernel returns a bounded prefix of its row'),
    'Dispatch.Laws': (ASSUMED, 'a premise of the theorem; read it there'),
    'DomainOf': (ASSUMED, 'a premise of the theorem; read it there'),
    'context_key': (ASSUMED, 'a premise of the theorem; read it there'),
}
FAMILY = {'check.py': 'aarch64', 'x86_check.py': 'x86'}
FLAG = {'aarch64': ARM, 'x86': X86}
# Premises that exist in one family only. Reaching one from the other family is a wrong expansion.
ONLY = {**dict.fromkeys(('ChunkKernel.Calls false', 'ChunkKernel.Calls true', 'C1', 'C1u', 'C1out', 'HashAll.Pairs',
                         'pair result', 'HashAll.Available', 'Walk.Batches', 'Serial.Prefetch', 'Tweak.Groups',
                         'Dispatch.Laws'), 'aarch64'),
        **dict.fromkeys(('X86Chunk.Kernel', 'X86Chunk.Laws', 'X86Chunk.Padding', 'detected platform', 'C1_x86',
                         'Backend.OpenRows', 'Wide'), 'x86')}


def statements(path, claims):
    """The constants each claimed theorem's own statement names. Definitions are not unfolded."""
    names, edges, types = {0: ''}, array('i'), {}
    with Path(path).open('rb') as stream:
        assert 'meta' in json.loads(next(stream))
        for line in stream:
            row = json.loads(line)
            if 'in' in row:
                t = row.get('str') or row['num']
                names[row['in']] = (names[t['pre']] + '.' + str(t.get('str', t.get('i')))).lstrip('.')
            elif 'ie' in row:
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
                if kind == 'thm':
                    types[names[item['name']]] = item['type']
    found = {}
    for claim in claims:
        assert claim in types, f'{claim} is not a theorem of {path}'
        seen, out, stack = {-1}, set(), [types[claim]]
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            if i >= 0:
                stack.extend(edges[3*i:3*i+3])
            else:
                out.add(names[-2-i])
        found[claim] = out
    return found


def results(found, claims):
    """(theorem, public functions, C2SP names, declared premises) for each result, in driver order."""
    rows = []
    for claim, premises in claims.items():
        named = found[claim]
        api = sorted(n for n in PUBLIC if RUST + n in named)
        spec = sorted(n[len(SPEC):] for n in named if n.startswith(SPEC))
        if api and spec:
            rows.append((claim, api, spec, list(premises)))
    return rows


def classify(premises, family, ran):
    """Expand bundles. `ran` holds the machine-code checks that passed for this suite.
    Return ({checked label: text}, {assumed label: text})."""
    checked, assumed, stack, seen = {}, {}, list(premises), set()
    while stack:
        label = stack.pop().split(' if ')[0]
        if label in seen:
            continue
        seen.add(label)
        assert label in PREMISES, f'premise {label!r} is not classified in guarantee.py'
        assert ONLY.get(label, family) == family, f'{label!r} is not a premise of the {family} family'
        entry = PREMISES[label]
        if isinstance(entry, dict):
            entry = entry[family]
        if entry[0] == BUNDLE:
            stack.extend(entry[1])
            continue
        # A kernel can be discharged only by its own family's archive check.
        assert entry[0] == ASSUMED or entry[1] == FLAG[family], f'{label!r} is not a premise of the {family} family'
        if entry[0] == CHECKED and entry[1] in ran:
            checked[label] = entry[2]
        else:
            assumed[label] = entry[-1] + (f' (not checked in this run: needs --{entry[1]})' if entry[0] == CHECKED else '')
    return checked, assumed


def report(out_dir, suite, script, ran):
    """Lines for one entry suite, and the number of results with something still assumed."""
    family = FAMILY[script]
    claims = import_module(script.removesuffix('.py')).CLAIMS
    per = [results(statements(Path(out_dir)/suite/profile/'proof.ndjson', claims), claims) for profile in ('dev', 'release')]
    assert per[0] == per[1] and per[0], f'{suite}: the two profiles state different results'
    lines, open_results = [f'[guarantee] {suite}: {len(per[0])} of {len(claims)} checked theorems state a C2SP result for a public function'], 0
    for claim, api, spec, premises in per[0]:
        checked, assumed = classify(premises, family, ran)
        open_results += bool(assumed)
        lines.append(f'  {claim}: {", ".join(api)} = C2SP {", ".join(spec)}')
        for label in sorted(checked):
            lines.append(f'      checked against the release machine code: {label} ({checked[label]})')
        for label in sorted(assumed):
            lines.append(f'      STILL ASSUMED: {label} ({assumed[label]})')
        if not premises:
            lines.append('      no premise')
    return lines, open_results


def main(out_dir, suites, ran, scripts, require_closed=False):
    total, said = 0, False
    for suite in suites:
        if scripts[suite][0] not in FAMILY:
            continue
        lines, n = report(out_dir, suite, scripts[suite][0], ran[suite])
        print('\n'.join(lines), flush=True)
        total, said = total + n, True
    print('[guarantee] not in this report: the incremental hasher, output reader and stream suites; translation, ABI and '
          'memory; and whether a theorem covers your inputs. Read the named theorem.', flush=True)
    assert said, 'the guarantee report needs an entry suite (aarch64, x86-linux or x86-macos)'
    print(f'[guarantee] {total} result(s) still rest on an assumed premise.', flush=True)
    if require_closed and total:
        raise SystemExit('[guarantee] --require-closed: not every result is free of assumed premises')
    return total
