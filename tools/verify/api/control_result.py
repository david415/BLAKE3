"""Require a proof failure, not just an unsuccessful process, for a planted fault."""
from pathlib import Path
import re
import shutil
import subprocess
import sys

if not __debug__:
    raise SystemExit('Proof controls require Python assertions; do not use -O')

# A failed goal can leave simp arguments unused. When the recursive proof
# term fails to elaborate, Lean can also report an unused termination hint.
# Neither diagnostic nor a simplification stuck on its own is evidence.
_SECONDARY = ('This simp argument is unused:', 'unused termination hints, function is not recursive',
              '`simp` made no progress')
_LOCATION = re.compile(r'^(.+\.lean):\d+:\d+: error(?:\([^)]*\))?: (.*)$')
_PROOF_ERRORS = ('unsolved goals', 'Tactic `', 'Type mismatch', 'Application type mismatch',
                 'Not a definitional equality: the left-hand side', 'omega could not')
_UNLOCATED = re.compile(r'(?:^|:)\s*error(?:\([^)]*\))?:', re.I)
# A tactic diagnostic can continue with the actual failure on a later line.
_INVALID = ('timeout', 'timed out', 'maximum number of steps', 'maximum recursion depth', 'deep recursion',
            'excessive memory consumption', 'out of memory', 'stack overflow', 'unknown identifier', 'unknown constant')


# These guard mutations previously left only a stuck simplification. Require
# the complete left and right sides, plus any local facts that identify the
# disputed input. In particular an inverted FIFO must fail in both cases.
_GUARDS = {
    'level_of_pow2': [('core.num.U64.trailing_zeros 3#u64', 'fail Error.assertionFailure')],
    'level_of_skip_power_of_two': [('core.num.U64.trailing_zeros q', 'fail Error.assertionFailure',
                                   'hq : len / 1024#u64 = ok q', 'check : core.num.U64.is_power_of_two q = ok false')],
    'index_ring_is_empty_inverted': [('ok (0#u32 != 0#u32)', 'ok true', 'empty : r.len = 0#u32'),
                                     ('ok (r.len != 0#u32)', 'ok false', 'empty : ¬r.len = 0#u32')],
}


def require_rejection(name: str, module: str, rc: int, output: str) -> str:
    def refusal(detail: str) -> AssertionError:
        return AssertionError(f'{name}: expected a proof error in {module}, rc={rc}:\n{detail[:1200]}')

    if rc != 1:
        raise refusal(output)
    found = None
    for line in output.splitlines():
        location = _LOCATION.match(line)
        # Ignore directory names such as /home/timeout-lab, not messages
        # continued on subsequent lines (e.g. a nested recursion-depth error).
        message = location[2] if location else line
        lower = message.lower()
        if any(word in lower for word in _INVALID):
            raise refusal(line)
        if not location:
            if _UNLOCATED.search(line):
                raise refusal(line)
            continue
        if not ('/' + location[1]).endswith('/' + module + '.lean'):
            raise refusal(line)
        if message in _SECONDARY:
            continue
        # A genuine proof error must not mask another compilation error.
        if not message.startswith(_PROOF_ERRORS):
            raise refusal(line)
        found = found or line
    if not found:
        raise refusal(output)
    if name in _GUARDS:
        goals = equalities(name, found, output)
        assert len(goals) == len(_GUARDS[name]), (name, goals)
        for (facts, lhs, rhs), (left, right, *expected) in zip(goals, _GUARDS[name], strict=True):
            assert (lhs, rhs) == (left, right), (name, lhs, rhs)
            assert all(term in facts.splitlines() for term in expected), (name, facts)
    return found


def equalities(name, proof_error, errors):
    """Separate the local hypotheses from each actual failed equation.
    Never collect terms from hints or from another diagnostic.
    """
    assert proof_error.endswith('unsolved goals') and proof_error in errors.splitlines(), name
    results = []
    for block in re.split(r'(?m)^.+\.lean:\d+:\d+: error(?:\([^)]*\))?: ', errors)[1:]:
        kind, _, detail = block.partition('\n')
        if kind in _SECONDARY:
            continue
        assert kind == 'unsolved goals', (name, kind)
        lines = re.findall(r'(?m)^⊢ [^\n]*(?:\n +[^\n]*)*', detail)
        assert len(lines) == detail.count('⊢') == 1, (name, lines)
        # Ignore the nested comparisons in Boolean and platform-word
        # guards, and in the field `{ ..., held := decide ¬b2 = true }`.
        # The x86 filter compares the remainder length to zero in both guards.
        sep = r' = (?!0 then )' if name == 'x86-chunk-filter' else r' = (?!(?:true|0#u16) then |true })'
        sides = re.split(sep, ' '.join(lines[0][2:].split()))
        assert len(sides) == 2, (name, lines)
        results.append((detail.partition('⊢')[0], *sides))
    # Account for the entire diagnostic stream, including any goals before
    # the first location or attached to an ignored simp/linter diagnostic.
    assert results and len(results) == errors.count('⊢'), name
    return results


def check_mutation(driver, folder, name, file, old, new, profile, module, timeout):
    """Run the full check driver and verify its failed module, profile and evidence."""
    root = Path(__file__).resolve().parents[3]
    folder.mkdir()
    copy = folder / 'candidate'
    shutil.copytree(root, copy, symlinks=True, ignore=shutil.ignore_patterns(
        '.git', '.lake', 'target', 'tmp', '__pycache__', '*.olean*'))
    path = copy / 'src' / file
    text = path.read_text()
    assert text.count(old) == 1, 'update control: ' + name
    path.write_text(text.replace(old, new, 1))
    work = folder / 'check'
    log = folder / 'run.log'
    with log.open('xb') as out:
        result = subprocess.run(['timeout', '-k', '3s', f'{timeout}s', sys.executable, '-I', '-B', '-u',
                                 copy / 'tools/verify/api' / driver, work], timeout=timeout + 10, stdout=out, stderr=out)
    return driver_failure(folder, name, profile, module, result.returncode)


def driver_failure(folder: Path, name: str, profile: str, module: str, rc: int) -> tuple[str, str]:
    work = folder / 'check'
    assert rc == 1 and not (work / 'passed.json').exists(), name
    if profile == 'release':
        assert (work / 'dev/checked.json').exists(), 'dev should still pass: ' + name
    stage = work / profile
    assert (stage / 'obj/Api/Funs.olean').exists() and (stage / 'obj/Signatures.olean').exists(), name
    # The wrapper exits 1 for *any* failed subprocess, even a killed Lean.
    # Require the exit status of the actual module as well.
    lean_module = module.replace('-', '/')
    assert f'{lean_module}: exit 1' in (folder / 'run.log').read_text().splitlines(), name
    errors = (stage / 'log' / (module + '.log')).read_text()
    return require_rejection(name, lean_module, rc, errors), errors
