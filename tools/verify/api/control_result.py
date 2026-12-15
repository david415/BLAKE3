"""Require a proof failure, not just an unsuccessful process, for a planted fault."""
from pathlib import Path
import re
import shutil
import subprocess
import sys

if not __debug__:
    raise SystemExit('Proof controls require Python assertions; do not use -O')

# The pinned Lean version can report unused simp arguments before the actual
# failed goal. Neither a lint by itself nor a resource failure counts.
_LOCATION = re.compile(r'^(.+\.lean):\d+:\d+: error(?:\([^)]*\))?: (.*)$')
_PROOF_ERRORS = ('unsolved goals', 'Tactic `', 'Type mismatch', 'Application type mismatch',
                 'omega could not', '`simp` made no progress')
_INVALID = ('timeout', 'unknown identifier', 'maximum recursion depth', 'out of memory', 'stack overflow')


def proof_error(rc: int, output: str, module: str) -> str | None:
    if rc != 1:
        return None
    found = None
    for line in output.splitlines():
        location = _LOCATION.match(line)
        # Ignore directory names such as /home/timeout-lab, not messages
        # continued on subsequent lines (e.g. a nested recursion-depth error).
        message = location[2] if location else line
        lower = message.lower()
        if any(word in lower for word in _INVALID):
            return None
        if location:
            if not ('/' + location[1]).endswith('/' + module + '.lean'):
                return None
            if not found and message.startswith(_PROOF_ERRORS):
                found = line
    return found


def require_rejection(name: str, module: str, rc: int, output: str) -> str:
    line = proof_error(rc, output, module)
    if line is None:
        raise AssertionError(f'{name}: expected a proof error in {module}, rc={rc}:\n{output[:1200]}')
    return line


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
