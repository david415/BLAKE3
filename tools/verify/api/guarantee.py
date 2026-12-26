#!/usr/bin/env python3
"""Say what a checked proof export gives a caller of the Rust API, and what it still assumes.

A *result* is a checked theorem whose statement itself names a public Rust
function and a C2SP BLAKE3 definition. For each result, list the premises its
driver declares and sort them: checked against the release machine code in
this run, or still assumed. A premise this file does not know is an error, so
a new assumption cannot go unreported. The declared list is held to the
theorem: a hypothesis that names, directly or through definitions, anything
that depends on the external services must be accounted for by a declared
premise, and each declared premise must be named by a hypothesis.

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
          'throughput.TreeHasher.root_hash', 'throughput.Compressor.compress_at',
          'throughput.Compressor.compress_many_at', 'throughput.Compressor.compress_many_at_trunc16', 'initialize')
ARM, X86 = 'arm-chunk', 'x86-chunk'
CHECKED, BUNDLE, ASSUMED, CALLER, STD = 'checked', 'bundle', 'assumed', 'caller', 'std'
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
    # The crate's stated contract: `initialize()` once, before any other call (a call before it panics).
    'Ready': (CALLER, '`initialize()` has returned and published a platform; `Launch.first` and '
                      '`Launch.published` show that an uncontended first call does so'),
    'detected platform': (CALLER, '`initialize()` has returned and published the platform the theorem names'),
    'C1': (CHECKED, ARM, 'the ordinary Arm64 kernel in the archive, at one block in place, returns the C2SP '
                         'compression words; `call_in_place` passes it exactly those arguments (probe build)'),
    # x86/Kernel.lean `C1` is three facts: the two kernel laws, and that `wide_avx512` returns.
    'C1_x86': (BUNDLE, ('C1_x86 kernels', 'wide_avx512 returns')),
    'C1_x86 kernels': (CHECKED, X86, 'the SSE4.1 and AVX-512 one-block kernels in the archive return the C2SP '
                                    'compression words; each Rust shim is that kernel\'s tail call (probe build)'),
    'wide_avx512 returns': (ASSUMED, 'reading the cached CPU-feature word returns some answer'),
    'C1u': (CHECKED, ARM, 'the unrolled Arm64 kernel in the archive, at one block in place, returns the C2SP '
                          'compression words; `call_in_place` passes it exactly those arguments (probe build)'),
    # `ChunkKernel.one` derives it from the unrolled worker's contract; see DERIVED.
    'C1out': (BUNDLE, ('ChunkKernel.Calls true',)),
    'HashAll.Pairs': (ASSUMED, 'the two-chunk helper returns both unrooted chunk values'),
    'pair result': (ASSUMED, 'a premise of the theorem; read it there'),
    # `HashAll.available`: the extracted `Sme2Turn::take` returns once the flag's two operations do; see DERIVED.
    'HashAll.Available': (BUNDLE, ('HashAll.Flag',)),
    'HashAll.Flag': (STD, '`AtomicBool::load` returns some value and `AtomicBool::store` returns'),
    'Walk.Batches': (ASSUMED, 'a premise of the theorem; read it there'),
    'Walk.Laws': (ASSUMED, 'a premise of the theorem; read it there'),
    'Backend.OpenRows': (ASSUMED, 'the x86-64 chunk batch operation, the batch worker on whole parent blocks and the '
                                  'single-chunk services return their rows'),
    'Rows.Blocks': (ASSUMED, 'the x86-64 batch worker on whole 64-byte inputs, one counter and no start or end '
                             'flags, writes one compression each'),
    'Wide': (ASSUMED, 'a premise of the theorem; read it there'),
    'Serial.Prefetch': (ASSUMED, 'the prefetch call returns'),
    'Tweak.Groups': (ASSUMED, 'the grouped tweak kernel returns a bounded prefix of its row'),
    'OneBlock.Short': (ASSUMED, 'the AArch64 <= 32 B one-block kernel returns the requested prefix of the C2SP root compression (Z3-proved in tools/verify/prove_packed_aarch64.py)'),
    'Dispatch.Laws': (ASSUMED, 'a premise of the theorem; read it there'),
    # Both are theorems for every mode and context string (`Entry.mode`, `Entry.context`); see DERIVED.
    # Only a raw context string (`Mode::DeriveKey`) needs the first phase, an ordinary hash of the string.
    'DomainOf': (BUNDLE, ('Serial.Lower',)),
    'context_key': (BUNDLE, ('Serial.Lower',)),
}
FAMILY = {'check.py': 'aarch64'}
# A bundle that stands for a checked theorem: label -> (theorem, the definition its statement must name).
# The theorem's declared premises must be exactly the bundle's members.
DERIVED = {'C1out': ('ChunkKernel.one', 'Hot.C1out'),
           'DomainOf': ('Entry.mode', 'OneBlock.DomainOf'),
           'context_key': ('Entry.context', 'actual_api.throughput.context_key'),
           'HashAll.Available': ('HashAll.available', 'HashAll.Available')}
FLAG = {'aarch64': ARM, 'x86': X86}
# The parameters through which the extracted Rust reaches anything outside it.
SERVICES = ('actual_api.Runtime', 'actual_api.Pending', 'actual_api.RootCalls', 'actual_api.TweakGroups')
KERNELS = 'actual_api.tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels'
# For each label a driver declares on a result: the constants by which a theorem's hypotheses state it.
# `unexplained` requires that every hypothesis constant that depends on a service is named by a declared label,
# so a theorem cannot take a premise about the services that its driver does not declare. By name only: this
# does not compare how a hypothesis uses the constant.
NAMED = {
    'Ready': ('OneBlock.Ready',), 'detected platform': ('actual_api.platform.Platform.detect',),
    'C1': ('OneBlock.C1',), 'C1u': ('Top.C1u',), 'C1out': ('Hot.C1out',), 'C1_x86': ('OneBlock.C1', 'Top.C1u'),
    'ChunkKernel.Calls false': ('ChunkKernel.Calls',), 'ChunkKernel.Calls true': ('ChunkKernel.Calls',),
    'X86Chunk.Kernel': ('X86Chunk.Kernel',), 'X86Chunk.Padding': ('X86Chunk.Fits',),
    'Serial.Lower': {'aarch64': ('Serial.Lower',), 'x86': ('Serial.Lower', 'HashAll.Inputs')},
    # `∀ p, Ready (after …) → Serial.Lower (after …)`: the bundle on the published runtime.
    'Serial.Lower after startup': ('Serial.Lower', 'OneBlock.Ready', 'Launch.after'),
    'HashAll.Inputs': ('HashAll.Inputs',), 'HashAll.Pairs': ('HashAll.Pairs',),
    'HashAll.Available': ('HashAll.Available',), 'HashAll.Flag': ('HashAll.Flag',),
    'Walk.Batches': (KERNELS,), 'Serial.Prefetch': ('Serial.Prefetch',), 'Tweak.Groups': ('Tweak.Groups',),
    'OneBlock.Short': ('OneBlock.Short',),
    'DomainOf': ('OneBlock.DomainOf',), 'context_key': ('actual_api.throughput.context_key',),
}
# x86/Route.lean: `Prefetch _ := True`. The shared entry theorems take it and x86-64 declares nothing for it.
VACUOUS = {'x86': ('Serial.Prefetch',)}
# Premises that exist in one family only. Reaching one from the other family is a wrong expansion.
ONLY = {**dict.fromkeys(('ChunkKernel.Calls false', 'ChunkKernel.Calls true', 'C1', 'C1u', 'C1out', 'HashAll.Pairs',
                         'pair result', 'HashAll.Available', 'HashAll.Flag', 'Walk.Batches', 'Serial.Prefetch', 'Tweak.Groups',
                         'OneBlock.Short', 'Dispatch.Laws'), 'aarch64'),
        **dict.fromkeys(('X86Chunk.Kernel', 'X86Chunk.Laws', 'X86Chunk.Padding', 'detected platform', 'C1_x86',
                         'C1_x86 kernels', 'wide_avx512 returns',
                         'Backend.OpenRows', 'Rows.Blocks', 'Wide'), 'x86')}


class Export:
    """A proof export: names, expression edges, which expressions are binders, and each declaration's type and value."""

    def __init__(self, path):
        self.path, self.names, self.edges, self.binder = path, {0: ''}, array('i'), bytearray()
        self.theorems, self.types, self.values = {}, {}, {}
        names, edges = self.names, self.edges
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
                    self.binder.append(tag == 'forallE')
                elif 'il' not in row:
                    (kind, item), = row.items()
                    if kind == 'inductive':
                        for part in ('types', 'ctors', 'recs'):
                            for d in item[part]:
                                self.types[names[d['name']]] = d['type']
                        continue
                    name = names[item['name']]
                    self.types[name] = item['type']
                    if kind == 'thm':
                        self.theorems[name] = item['type']
                    elif 'value' in item:
                        self.values[name] = item['value']

    def constants(self, start):
        """The constants an expression names. Definitions are not unfolded."""
        seen, out, stack = {-1}, set(), [start]
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            if i >= 0:
                stack.extend(self.edges[3*i:3*i+3])
            else:
                out.add(self.names[-2-i])
        return out

    def statement(self, claim):
        assert claim in self.theorems, f'{claim} is not a theorem of {self.path}'
        return self.constants(self.theorems[claim])

    def hypotheses(self, claim):
        """The constants in the domains of the statement's leading binders: what the theorem is given."""
        i, out = self.theorems[claim], set()
        while self.binder[i]:
            out |= self.constants(self.edges[3*i])
            i = self.edges[3*i+1]
        return out

    def reaching(self, roots):
        """Every declaration that names one of `roots`, directly or through other declarations.
        A theorem counts by its statement, a definition also by its value."""
        users = {}
        for name, type_ in self.types.items():
            for used in self.constants(type_) | (self.constants(self.values[name]) if name in self.values else set()):
                users.setdefault(used, []).append(name)
        found, stack = set(), list(roots)
        while stack:
            name = stack.pop()
            if name not in found:
                found.add(name)
                stack.extend(users.get(name, ()))
        return found


def statements(path, claims):
    """The constants each claimed theorem's own statement names. Definitions are not unfolded."""
    export = Export(path)
    return {claim: export.statement(claim) for claim in claims}


def unexplained(export, family, claim, premises):
    """Hypothesis constants of `claim` that say something about a service and that no declared premise accounts for,
    and declared premises none of whose constants the hypotheses name. Both must be empty."""
    services = [s for s in SERVICES if s in export.types]
    assert services, f'{export.path} has no service class'
    neutral = set(services)
    for name in VACUOUS.get(family, ()):
        # A definition that takes a service and says nothing: its value may name the services and `True` only.
        if name in export.values:
            assert export.constants(export.values[name]) <= neutral | {'True'}, f'{name} is no longer vacuous'
            neutral.add(name)
    given = (export.hypotheses(claim) & export.reaching(services)) - neutral
    explained, stale = set(), []
    for premise in premises:
        label = premise.split(' if ')[0]
        assert label in NAMED, f'premise {label!r} has no hypothesis registered in guarantee.py'
        entry = NAMED[label]
        entry = set(entry[family] if isinstance(entry, dict) else entry)
        explained |= entry
        if not entry & given:
            stale.append(label)
    return sorted(given - explained), stale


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


def classify(premises, family, ran, caller=None, library=None):
    """Expand bundles. `ran` holds the machine-code checks that passed for this suite.
    Return ({checked label: text}, {assumed label: text}). The caller's own
    obligations go to `caller` when it is given, and what is taken from the standard
    library to `library`; each counts as assumed otherwise."""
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
        assert entry[0] in (ASSUMED, CALLER, STD) or entry[1] == FLAG[family], f'{label!r} is not a premise of the {family} family'
        if entry[0] == CALLER and caller is not None:
            caller[label] = entry[1]
        elif entry[0] == STD and library is not None:
            library[label] = entry[1]
        elif entry[0] == CHECKED and entry[1] in ran:
            checked[label] = entry[2]
        else:
            assumed[label] = entry[-1] + (f' (not checked in this run: needs --{entry[1]})' if entry[0] == CHECKED else '')
    return checked, assumed


def report(out_dir, suite, script, ran):
    """Lines for one entry suite, the number of results with something still assumed,
    and the number of the others that rest on the caller's obligation."""
    family = FAMILY[script]
    claims = import_module(script.removesuffix('.py')).CLAIMS
    exports = [Export(Path(out_dir)/suite/profile/'proof.ndjson') for profile in ('dev', 'release')]
    found = [{claim: export.statement(claim) for claim in claims} for export in exports]
    per = [results(names, claims) for names in found]
    assert per[0] == per[1] and per[0], f'{suite}: the two profiles state different results'
    for label, (theorem, conclusion) in DERIVED.items():
        if ONLY.get(label, family) == family:
            members = PREMISES[label][1]
            assert claims.get(theorem) == list(members), f'{theorem} must derive {label} from exactly {members}'
            assert all(conclusion in names[theorem] for names in found), f'{theorem} does not state {conclusion}'
    # What the report prints is declared by the driver. Hold each printed theorem, and each deriving one, to it.
    for claim in [row[0] for row in per[0]] + [theorem for label, (theorem, _) in DERIVED.items()
                                                 if ONLY.get(label, family) == family]:
        for export in exports:
            extra, stale = unexplained(export, family, claim, claims[claim])
            assert not extra, f'{claim} takes a hypothesis its driver does not declare: {extra}'
            assert not stale, f'{claim} declares a premise its statement does not name: {stale}'
    lines, open_results, obliged = [f'[guarantee] {suite}: {len(per[0])} of {len(claims)} checked theorems state a C2SP result for a public function'], 0, 0
    for claim, api, spec, premises in per[0]:
        caller, library = {}, {}
        checked, assumed = classify(premises, family, ran, caller, library)
        open_results += bool(assumed)
        obliged += bool(caller) and not assumed
        lines.append(f'  {claim}: {", ".join(api)} = C2SP {", ".join(spec)}')
        for label in sorted(checked):
            lines.append(f'      checked against the release machine code: {label} ({checked[label]})')
        for label in sorted(caller):
            lines.append(f"      the caller's obligation: {label} ({caller[label]})")
        for label in sorted(library):
            lines.append(f'      taken from the standard library: {label} ({library[label]})')
        for label in sorted(assumed):
            lines.append(f'      STILL ASSUMED: {label} ({assumed[label]})')
        if not premises:
            lines.append('      no premise')
    return lines, open_results, obliged


def main(out_dir, suites, ran, scripts, require_closed=False):
    total, obliged, said = 0, 0, False
    for suite in suites:
        if scripts[suite][0] not in FAMILY:
            continue
        lines, n, given = report(out_dir, suite, scripts[suite][0], ran[suite])
        print('\n'.join(lines), flush=True)
        total, obliged, said = total + n, obliged + given, True
    print('[guarantee] not in this report: the incremental hasher, output reader and stream suites; translation, ABI and '
          'memory; and whether a theorem covers your inputs. Read the named theorem.', flush=True)
    assert said, 'the guarantee report needs an entry suite (aarch64)'
    print(f'[guarantee] {total} result(s) still rest on an assumed premise. {obliged} more rest only on the '
          "caller's obligation to have called `initialize()`.", flush=True)
    if require_closed and total:
        raise SystemExit('[guarantee] --require-closed: not every result is free of assumed premises')
    return total
