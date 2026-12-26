"""Regression tests for the AArch64 block, chunk and hash paths."""
from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

API = Path(__file__).resolve().parent / 'api'
sys.path.insert(0, str(API))
import block
import check
import controls


class HotPaths(unittest.TestCase):
    def test_charon_input_bytes_match_the_checkout(self):
        common = ('lib', 'throughput', 'ffi_packed', 'platform', 'tree', 'hasher', 'trace', 'convenience')
        for arm, native in ((True, ('ffi_neon_hybrid', 'self_test')), (False, ('ffi_chunk_root', 'ffi_avx512', 'ffi_sse41'))):
            paths = [f'src/{p}.rs' for p in common + native]
            original = {p: sha256(p.encode()).hexdigest() for p in paths}
            files = [dict(crate_name='blake3_servil_core', name={'Local': p}, contents=p) for p in paths]
            self.assertEqual(block.source_files({'files': files}, original, arm), sorted(paths))
            changed = files[0] | {'contents': files[0]['contents'] + ' '}
            for bad in (files[1:], files[:-1], files + files, [changed, *files[1:]], files[:7] + files[8:]):
                with self.assertRaises(AssertionError):
                    block.source_files({'files': bad}, original, arm)

    def test_checked_paths_and_claims_are_wired(self):
        self.assertIn('throughput::TreeHasher::hash', check.ROOTS)
        for name in ('hash_one_block_root', 'one_block_root', 'hash_one_chunk_root', 'neon_hybrid::hash_chunk_slice',
                     'neon_hybrid::hash_chunk_tail', 'neon_hybrid::hash_chunk_slice_unrolled',
                     'throughput::_::hash_long', 'tree::_::chunk_root', 'platform::_::platform'):
            self.assertNotIn(name, block.CUTS)
        self.assertEqual(set(block.PENDING), {'tree::_::' + name for name in ('chunks', 'parents', 'children', 'subtree')})
        self.assertEqual(set(block.HOT), {'neon_hybrid::hash_chunk_with', 'neon_hybrid::hash_two_chunks_unrolled'})
        self.assertNotIn('platform::_::take', block.CUTS)
        for op in ('load', 'store', 'new'):
            self.assertIn('core.sync.atomic.AtomicBoolAlign1U8.' + op, check.MODELS)
        self.assertEqual(check.CLAIMS['Serial.local_turn'], [])
        for entry in ('Serial.short', 'Serial.plain_short', 'Serial.keyed_short', 'Serial.derive_short'):
            self.assertEqual(check.CLAIMS[entry], ['Ready', 'ChunkKernel.Calls false'])
        self.assertEqual(block.CUTS['platform::_::drop'], block.DROP)
        claims = (API / 'Claims.lean').read_text().splitlines()
        for mod in ('Hot', 'Entry', 'Short'):
            self.assertIn('import ' + mod, claims)
            self.assertIn(mod, check.MODULES)
        # The extraction is translated as Charon gives it: no rewriter, and no module that accounts for one.
        self.assertFalse(any((API / name).exists() for name in ('hot.py', 'Flow.lean')))
        self.assertFalse({'Flow', 'FlowCheck'} & set(check.MODULES))
        self.assertFalse([name for name in (*check.CLAIMS, *check.REQUIRED) if name.startswith('HotFlow.')])
        self.assertNotIn('hot', vars(check))
        for mod in ('Chaining', 'ChunkInput', 'ChunkKernel', 'Backend', 'HashRoute', 'HashAll'):
            self.assertIn(mod, check.MODULES)
        self.assertEqual([s.removeprefix('#print axioms ') for s in claims if s.startswith('#print')], list(check.CLAIMS))
        for name in ('Hot.arguments', 'Hot.route', 'ChunkInput.arguments', 'ChunkInput.refused', 'HashRoute.medium',
                     'Backend.chunkArgs', 'HashAll.realized'):
            self.assertEqual(check.CLAIMS[name], [])
        self.assertEqual(check.CLAIMS['Hot.hash'], ['Ready', 'C1out'])
        self.assertEqual(check.CLAIMS['Hot.same'], ['Ready', 'C1out', 'C1', 'OneBlock.Short'])
        self.assertEqual(check.CLAIMS['HashAll.one'], ['Ready', 'ChunkKernel.Calls true'])
        self.assertEqual(check.CLAIMS['HashAll.two'], ['Ready', 'HashAll.Pairs', 'C1u'])
        self.assertEqual(check.CLAIMS['HashAll.many'], ['Ready', 'HashAll.Available', 'C1', 'Walk.Batches'])
        self.assertEqual(check.CLAIMS['Backend.chunk'], ['ChunkKernel.Calls false'])
        for name in ('hash', 'plain', 'keyed', 'prepared'):
            self.assertEqual(check.CLAIMS['HashAll.' + name], ['HashAll.Inputs'])
        self.assertEqual(check.CLAIMS['HashAll.derive'], ['HashAll.Inputs', 'context_key'])

    def test_the_two_leaves_take_the_prefix_pointer_and_no_declaration_is_rewritten(self):
        use = b'core.slice.Slice.as_ptr input'
        reads = [b'def ' + name + b'\n  ' + use for name in (b'one_block_root', b'neon_hybrid.hash_chunk_tail')]
        raw = b'\n\n'.join(reads)
        self.assertEqual(block.bind_prefix(raw), raw)
        for bad in (raw + b' ConstRawPtr', raw + b' PrefixPtr', raw.replace(use, b'', 1), raw + use,
                    raw + b'\n\ndef extra\n  ' + use,
                    raw.replace(use, b'', 1) + b'\n\n' + use, raw.replace(reads[1], reads[0]),
                    raw.replace(b'def one_block_root', b'def hash_one_block_root')):
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                block.bind_prefix(bad)

    def test_startup_is_transparent_and_rejects_transmute(self):
        self.assertIn('initialize', check.ROOTS)
        for name in ('platform::_::detect', 'platform::_::record', 'self_test::ensure',
                     'self_test::ensure_slow', 'self_test::run'):
            self.assertNotIn(name, block.CUTS)
        self.assertIn('self_test::run_checks', block.CUTS)
        self.assertEqual(check.CLAIMS['Launch.short'], ['ChunkKernel.Calls false'])
        for name in ('Launch.first', 'Launch.published', 'Launch.record_step', 'Launch.too_early'):
            self.assertEqual(check.CLAIMS[name], [])
        self.assertNotIn('core.intrinsics.transmute', block.MODELS)
        template = 'axiom core.intrinsics.transmute {Src : Type _} (Dst : Type _) : Src → Result Dst'
        with self.assertRaises(AssertionError):
            block.signatures(template, b'', block.MODELS, cuts={})

    def test_only_the_release_pid_shift_needs_a_count_cast(self):
        start = b'def self_test.ensure_slow : Result Unit := do\n'
        checked = '  let i ← 1#u64 <<< 32#i32\n'.encode()
        release = '  let i ← lift (Std.U64.wrapping_shl 1#u64 32#i32)\n'.encode()
        self.assertEqual(block.bind_shift(start + checked, False), start + checked)
        self.assertEqual(block.bind_shift(start + release, True),
                         start + release.replace(b'32#i32', b'(IScalar.hcast .U32 32#i32)'))
        for wrong in (release, start + checked, start + release*2, start + release.replace(b'32#', b'33#')):
            with self.assertRaises(AssertionError):
                block.bind_shift(wrong, True)
        with self.assertRaises(AssertionError):
            block.bind_shift(start + release, False)

    def test_only_the_two_unlinked_startup_symbols(self):
        names = [*block.CUTS.values(), 'self_test.ensure_slow.getpid', 'self_test.ensure_slow.usleep']
        opaque = dict(enumerate(names))
        def unlinked(name):
            return {'Extern': {'symbol': name, 'definition': 'Unlinked'}}
        bodies = dict.fromkeys(opaque, 'Opaque')
        i = len(names)-2
        bodies.update({i: unlinked('getpid'), i+1: unlinked('usleep')})
        block.check_local(opaque, bodies)
        for bad in (bodies | {i: unlinked('other')}, bodies | {i: 'Opaque'},
                    bodies | {0: unlinked('usleep')}, bodies | {i+2: 'Opaque'}):
            with self.assertRaises(AssertionError):
                block.check_local(opaque, bad)

    def test_templates_check_unused_drops_and_bind_only_matching_pointers(self):
        # Minimal template to isolate the inventory (Lean checks the real types).
        models = {'core.slice.Slice.as_ptr'}
        signatures = {name: ': Unit' for name in block.CUTS.values()}
        signatures[block.DROP] = ': platform.Sme2Turn → Result platform.Sme2Turn'
        signatures[block.GUARD] = ': self_test.Failed → Result self_test.Failed'
        signatures['core.slice.Slice.as_ptr'] = '{T : Type _} : Slice T → Result (ConstRawPtr T)'
        signatures['neon_hybrid.hash_chunk_with'] = '(UNROLLED : Bool) : ConstRawPtr Std.U8 → Result Unit'
        template = '\n\n'.join(f'axiom {name} {sig}' for name, sig in signatures.items())
        generated = block.signatures(template, b'', models)
        self.assertNotIn('axiom', generated)
        self.assertNotIn('ConstRawPtr', generated)
        self.assertNotIn(block.DROP, generated)
        self.assertNotIn(block.GUARD, generated)
        self.assertEqual(generated.count('PrefixPtr'), 2)
        self.assertEqual(generated.count('example (r : RootCalls)'), 2)
        self.assertEqual(generated.count('example (r : Pending)'), 4)
        self.assertIn('@actual_api.neon_hybrid.hash_chunk_with r UNROLLED', generated)
        for destructor in (block.DROP, block.GUARD):
            with self.assertRaises(AssertionError):
                block.signatures(template, destructor.encode(), models)
        for bad in (template.replace('Result platform.Sme2Turn', 'Result Unit'),
                    template.replace('Result self_test.Failed', 'Result Unit'),
                    template.replace(block.DROP, 'other.drop'), template + '\n\naxiom extra : Unit',
                    template.replace('ConstRawPtr T', 'T'), template.replace('ConstRawPtr Std.U8', 'PrefixPtr Std.U8'),
                    template.replace(': Unit', ': ConstRawPtr Std.U8', 1)):
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                block.signatures(bad, b'', models)

    def test_reviewed_boundaries_reject_a_changed_pair_service_or_cleanup(self):
        sandbox = tempfile.TemporaryDirectory()
        self.addCleanup(sandbox.cleanup)
        src = Path(sandbox.name) / 'src'
        src.mkdir()
        for name in ('platform.rs', 'ffi_neon_hybrid.rs', 'trace.rs', 'lib.rs', 'self_test.rs'):
            (src / name).write_bytes((API.parents[2] / 'src' / name).read_bytes())
        block.reviewed(src.parent, block.NATIVE)
        for file, snippet in (('platform.rs', 'impl Drop for Sme2Turn {'), ('self_test.rs', 'impl Drop for Failed {'),
                              ('self_test.rs', 'fn run_checks()'), ('ffi_neon_hybrid.rs', 'pub fn hash_two_chunks_unrolled(')):
            path = src / file
            original = path.read_text()
            path.write_text(original.replace(snippet, snippet + ' '))
            with self.assertRaisesRegex(AssertionError, 'review native boundary'):
                block.reviewed(src.parent, block.NATIVE)
            path.write_text(original)

    def test_fault_controls_check_both_operands_in_the_failed_goal(self):
        # Excerpts from the actual disputed handoffs. Both cutoffs leave
        # later branches unsolved as well as the one at the boundary.
        parent = 'platform.Platform.detect aarch64_parent_compress s.domain.key'
        serial = 'hash_serial_on x s.domain.key s.domain.flags turn.platform'
        evidence = {
            'hot-pad': ('Array.repeat 64#usize 1#u8', 'token (padded x h)'),
            'hot-length': ('TryFromIntError.try_from BLOCK_LEN', 'word ↑(Slice.len x)'),
            'hot-end': ('cv 0#u64 f 1#u8 2#u8', 'cv 0#u64 f 1#u8 10#u8'),
            'hot-kernel': ('RootCalls.chunk false', 'RootCalls.chunk true'),
            'hot-bounds': ('TryFromSharedArraySlice.try_from 64#usize x', 'fail Error.assertionFailure'),
            'hot-cut': ('Slice.len x < BLOCK_LEN', '(↑x).length ≤ 64'),
            'chunk-prefix': ('source := suffix x', 'source := x'),
            'chunk-count': ('{ source := x } 1#usize', '{ source := x } (word (length x))'),
            'chunk-pad': ('Array.repeat 64#usize 1#u8', '(word (length x)) (last x)'),
            'chunk-length': ('TryFromIntError.try_from BLOCK_LEN', 'word ↑(Slice.len (suffix x))'),
            'chunk-start': ('cv t f 0#u8 finish out', 'cv t f 1#u8 finish out'),
            'chunk-end': ('cv 0#u64 f 1#u8 2#u8', 'cv 0#u64 f 1#u8 10#u8'),
            'chunk-kernel': ('RootCalls.chunk true', 'RootCalls.chunk false'),
            'chunk-bounds': ('Usize.div_ceil (Slice.len x) BLOCK_LEN', 'fail Error.assertionFailure'),
            'chunk-adapter': ('hash_one_chunk_root x k.key 0#u8', 'hash_one_chunk_root x k.key k.flags'),
            'route-counter': ('s.domain.key 1#u64 s.domain.flags', 's.domain.key 0#u64 s.domain.flags'),
            'route-chunk': ('Slice.len x < CHUNK_LEN', 'platform.Platform.detect RootCalls.chunk true', parent, serial),
            'route-pair': ('Slice.len x < 2048#usize', parent, serial),
            'route-order': ('4#u8 ||| 8#u8) r l', '4#u8 ||| 8#u8) l r'),
            'route-threshold': ('Slice.len x > 16384#usize', '16384 ≤ (↑x).length'),
            'route-platform': ('platform.Platform.detect platform.Sme2Turn.take p',
                               'platform.Sme2Turn.take (if s.on_this_core = true then platform.Platform.NEON else p)'),
        }
        cases = [case for case in controls.CASES if case[-1] in ('Hot', 'ChunkInput', 'HashRoute')
                 or case[0] == 'chunk-adapter']
        self.assertCountEqual([case[0] for case in cases], evidence)
        for name, file, old, new, profile, module in cases:
            source = (API.parents[2] / 'src' / file).read_text()
            self.assertEqual(source.count(old), 1, name)
            self.assertNotEqual(old, new)
            x, y, *later = evidence[name]
            line = f'{module}.lean:11:2: error: unsolved goals'
            suffix = ''.join(f'\n{line}\n⊢ {x} = {z}' for z in later)
            with self.subTest(name=name), patch.object(controls, 'check_mutation') as run, patch('builtins.print'):
                run.return_value = (line, f'{line}\n⊢ {x} =\n  {y}{suffix}')
                controls.reject('unused', name, file, old, new, profile, module)
                wrong = 'dev' if profile == 'release' else 'release'
                with self.assertRaises(AssertionError):
                    controls.reject('unused', name, file, old, new, wrong, module)
                for bad in (f'{x}\n⊢ {y}', f'⊢ {x}\n{line}\n⊢ {y}', f'{x} = {y}', f'⊢ {y} = {x}',
                            f'⊢ {x} {y} = other', f'⊢ {x} = other\nHint: {y}', f'⊢ {x} = {y}\n{line}\n⊢ unrelated'):
                    run.return_value = (line, f'{line}\n{bad}{suffix}')
                    with self.assertRaises(AssertionError):
                        controls.reject('unused', name, file, old, new, profile, module)

    def test_small_turn_needs_an_atomic_call_in_the_goal(self):
        case, = [c for c in controls.CASES if c[0] == 'arm-entry-turn']
        error = 'Route.lean:81:53: error: unsolved goals'
        load = 'let b2 ← core.sync.atomic.AtomicBoolAlign1U8.load b1 core.sync.atomic.Ordering.Relaxed'
        result = 'ok { platform := p, held := false }'
        # Lean prints nested equations in the guard and the held field.
        goal = (f'{error}\n⊢ (do\n  {load}\n  if ¬b2 = true then '
                f'ok {{ platform := platform.Platform.SME2, held := decide ¬b2 = true }}\n'
                f'  else {result}) =\n  {result}\n')
        with patch.object(controls, 'check_mutation') as run, patch('builtins.print'):
            run.return_value = error, goal
            controls.reject(None, *case)
            for bad in (goal.replace('load', 'store'), goal.replace('false', 'true'),
                        goal.replace(load, '') + '\nHint: ' + load, goal.replace('Relaxed', 'SeqCst')):
                run.return_value = error, bad
                with self.assertRaises(AssertionError):
                    controls.reject(None, *case)


if __name__ == '__main__':
    unittest.main()
