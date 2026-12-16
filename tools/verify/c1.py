"""The compression programs used by prove_c1 and checked by Lean.

One row per block count (1..16). A step selects the message byte offset,
length, and whether to OR in the start and end bytes. None selects the
separate last block or its supplied length. No solver or Lean dependency.
"""
PROGRAMS = tuple(
    tuple((64*i, 64, i == 0, False) for i in range(pre)) + ((None, None, pre == 0, True),)
    for pre in range(16)
)


def lean():
    """Render only the concrete data. ChunkProgram defines its meaning."""
    def option(x):
        if x is None:
            return 'none'
        assert type(x) is int and x >= 0
        return f'some {x}'

    def step(offset, length, first, final):
        assert type(first) is type(final) is bool
        return f'⟨{option(offset)}, {option(length)}, {str(first).lower()}, {str(final).lower()}⟩'

    rows = ',\n  '.join('[' + ', '.join(step(*s) for s in row) + ']' for row in PROGRAMS)
    return f'''import ChunkProgram
namespace ChunkProgram

def programs : Vector (List Step) 16 := #v[
  {rows}]

theorem checked : programs = Vector.ofFn (fun i => standard i.val) := by rfl

end ChunkProgram
'''
