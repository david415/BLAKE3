"""Check the pointer arrangements passed to the symbolic executor, not just their labels."""
import unittest
from types import SimpleNamespace
from unittest.mock import patch

import prove_hybrid as hybrid


class HybridAliasTests(unittest.TestCase):
    def test_call_shapes(self):
        # Inspect the real argument setup just before execution. This test
        # needs neither an assembler nor host Arm hardware. prove_hybrid.py
        # executes all these cases with no mocks.
        class AtEntry(Exception):
            pass

        seen = []

        class StopAtEntry:
            def __init__(self, obj, entry, end, regions):
                self.entry, self.regions = entry, regions
                self.m = SimpleNamespace(x={})

            def run_and_check_abi(self):
                x = self.m.x
                writable = [name for name, region in self.regions.items() if region.writable]
                if writable != [x[5].region] or self.regions[x[5].region].size != 32:
                    raise AssertionError('only the selected 32-byte output is writable')
                if x[5].region == 'out' and self.regions['out'].initial is not None:
                    raise AssertionError('the separate output must not be readable before a write')
                seen.append((self.entry, x[1].as_long(), tuple((x[i].region, x[i].offset) for i in (0, 6, 2, 5)),
                             self.regions['input'].size, self.regions['last'].size))
                raise AtEntry

        with patch.object(hybrid, 'OBJ', 'unused'), patch.object(hybrid, 'Setup', StopAtEntry):
            for case in hybrid.cases({'c1', 'c1u'}):
                with self.assertRaises(AtEntry):
                    hybrid.prove_case(case)

        expected = []
        for symbol in ('blake3_servil_hybrid_c1', 'blake3_servil_hybrid_c1u'):
            for n in range(1, 17):
                for dest in ('out', 'key'):
                    expected.append((symbol, n, (('input', 0), ('last', 0), ('key', 0), (dest, 0)), 64 * (n-1), 64))
            for dest in ('out', 'key'):
                expected.append((symbol, 1, (('last', 0), ('last', 0), ('key', 0), (dest, 0)), 0, 64))
        self.assertCountEqual(seen, expected)

    def test_shared_block_requires_count_one(self):
        for blocks, alias in ((0, False), (0, True), (2, True), (2, False)):
            with self.assertRaises(ValueError):
                hybrid.prove_c1('unused', blocks, alias, input_is_last=True)
