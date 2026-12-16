"""Regression tests for the AArch64 block, chunk and hash paths."""
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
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
import hot


def statement(i, op):
    return {'id': i, 'kind': op, 'comments_before': []}


def example():
    # Same operand and different cleanup; same opcode and different
    # operands. All of them must be distinguished by the interner.
    head = [statement(0, {'StorageLive': 9})]
    body = [statement(3, {'Call': {'x': 1, 'unwind': ['panic']}}),
            statement(4, {'Assign': [7, 9]})]
    other = [statement(3, {'Call': {'x': 1, 'unwind': ['dead']}}),
             statement(4, {'Assign': [7, 8]})]
    data = dict(scrutinee={'Discriminant': {'place': 8}}, fallback=None,
                branches=[[{'Untagged': {'kind': {'Discriminant': ['result', i]}}}, i] for i in (0, 1)])
    arms = [{'statements': body}, {'statements': other}]
    switch = statement(2, {'Switch': {'data': data, 'branches': arms}})

    def reader(name, operand):
        tail = [statement(5, {'Call': {'x': operand, 'unwind': ['dead']}}), statement(6, 'Return')]
        return {'item_meta': {'name': deepcopy(name), 'is_local': True, 'has_errors': False},
                'body': {'Structured': {'body': {'statements': deepcopy(head + [switch]) + tail}}}}

    decls = [reader(name, i) for i, name in enumerate(hot.READERS.values(), 2)]
    return {'translated': {'fun_decls': [*decls, None], 'runtime_checks': {'overflow_checks': True}}}


class HotPaths(unittest.TestCase):
    def setUp(self):
        sandbox = tempfile.TemporaryDirectory()
        self.addCleanup(sandbox.cleanup)
        self.before, self.after, self.proof = [Path(sandbox.name) / name for name in
                                             ('charon.llbc', 'api.llbc', 'FlowCheck.lean')]
        self.source = example()
        self.before.write_text(json.dumps(self.source))

    def test_complete_statements_and_both_ordered_paths(self):
        hot.distribute(self.before, self.after)
        self.assertEqual(json.loads(self.before.read_bytes()), self.source)
        paths = hot.validate(self.before, self.after, self.proof)
        self.assertEqual(paths['plans'], {name: dict(prefix=1, arms=[2, 2], shared=2, paths=[4, 4])
                                          for name in ('Block', 'Chunk', 'Unrolled')})
        self.assertEqual(len(set(paths['atoms'])), 10)
        text = self.proof.read_text()
        for tag, tail in (('', 5), ('Chunk', 8), ('Unrolled', 9)):
            self.assertIn(f'original{tag} : Plan := ⟨[0], 7, [1, 2], [3, 4], [{tail}, 6]⟩', text)
            self.assertIn(f'separated{tag} : Plan := ⟨[0], 7, [1, 2, {tail}, 6], [3, 4, {tail}, 6], []⟩', text)
            self.assertIn(f'distribute e original{tag} separated{tag} rfl rfl rfl rfl s', text)
        with self.assertRaises(FileExistsError):
            hot.distribute(self.before, self.after)

    def test_other_edits_fail_even_if_both_copies_agree(self):
        hot.distribute(self.before, self.after)
        valid = json.loads(self.after.read_bytes())
        faults = ('prefix', 'operand', 'cleanup', 'order', 'both', 'tag', 'outside', 'lost', 'same-tail')
        for label, fault in product(hot.READERS, faults):
            with self.subTest(label=label, fault=fault):
                altered = deepcopy(valid)
                steps, i, a, b = hot._match(altered, hot.READERS[label])
                if fault == 'prefix':
                    steps[0]['id'] = 1
                elif fault == 'operand':
                    b[1]['kind']['Assign'][1] = 9
                elif fault == 'cleanup':
                    a[0]['kind']['Call']['unwind'] = ['dead']
                elif fault == 'order':
                    a[0], a[1] = a[1], a[0]
                elif fault == 'both':
                    for arm in (a, b):
                        arm[2]['kind']['Call']['x'] += 1
                elif fault == 'tag':
                    steps[i]['kind']['Switch']['data']['scrutinee']['Discriminant']['place'] = 9
                elif fault == 'outside':
                    altered['translated']['runtime_checks']['overflow_checks'] = False
                elif fault == 'lost':
                    b.pop()
                else:
                    # Even a path-equivalent but incomplete separation is rejected.
                    steps.append(a.pop())
                    b.pop()
                self.after.write_text(json.dumps(altered))
                with self.assertRaises(AssertionError):
                    hot.validate(self.before, self.after, self.proof)
                self.assertFalse(self.proof.exists())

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
        for name in ('hash_one_block_root', 'hash_one_chunk_root', 'neon_hybrid::hash_chunk',
                     'neon_hybrid::hash_chunk_unrolled', 'neon_hybrid::hash_chunk_slice_unrolled',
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
        for mod in ('FlowCheck', 'Hot', 'Entry', 'Short'):
            self.assertIn('import ' + mod, claims)
            self.assertIn(mod, check.MODULES)
        for mod in ('Flow', 'Chaining', 'ChunkInput', 'ChunkKernel', 'Backend', 'HashRoute', 'HashAll'):
            self.assertIn(mod, check.MODULES)
        self.assertEqual([s.removeprefix('#print axioms ') for s in claims if s.startswith('#print')], list(check.CLAIMS))
        for suffix in ('', 'Chunk', 'Unrolled'):
            self.assertEqual(check.CLAIMS['HotFlow.checked' + suffix], [])
            for kind in ('original', 'separated'):
                self.assertIn('HotFlow.' + kind + suffix, check.REQUIRED)
        for name in ('Hot.arguments', 'Hot.route', 'ChunkInput.arguments', 'ChunkInput.refused', 'HashRoute.medium',
                     'Backend.chunkArgs', 'HashAll.realized'):
            self.assertEqual(check.CLAIMS[name], [])
        self.assertEqual(check.CLAIMS['Hot.hash'], ['Ready', 'C1out'])
        self.assertEqual(check.CLAIMS['Hot.same'], ['Ready', 'C1out', 'C1'])
        self.assertEqual(check.CLAIMS['HashAll.one'], ['Ready', 'ChunkKernel.Calls true'])
        self.assertEqual(check.CLAIMS['HashAll.two'], ['Ready', 'HashAll.Pairs', 'C1u'])
        self.assertEqual(check.CLAIMS['HashAll.many'], ['Ready', 'HashAll.Available', 'C1', 'Walk.Batches'])
        self.assertEqual(check.CLAIMS['Backend.chunk'], ['ChunkKernel.Calls false'])
        for name in ('hash', 'plain', 'keyed', 'prepared'):
            self.assertEqual(check.CLAIMS['HashAll.' + name], ['HashAll.Inputs'])
        self.assertEqual(check.CLAIMS['HashAll.derive'], ['HashAll.Inputs', 'context_key'])

    def test_only_two_prefix_parameters_change_and_all_six_calls_remain(self):
        param = b'(input : ConstRawPtr Std.U8) (blocks : Std.Usize)'
        use = b'core.slice.Slice.as_ptr input'
        headers = [b'def neon_hybrid.' + name + b'\n  ' + param for name in (b'hash_chunk', b'hash_chunk_unrolled')]
        reads = [b'def ' + name + b'\n  ' + use + b'\n  ' + use for name in
                 (b'hash_one_block_root', b'hash_one_chunk_root', b'neon_hybrid.hash_chunk_slice_unrolled')]
        raw = b'\n\n'.join([*headers, *reads])
        transformed = block.bind_prefix(raw)
        self.assertEqual(transformed, raw.replace(b'ConstRawPtr', b'PrefixPtr'))
        self.assertEqual(transformed.replace(b'PrefixPtr', b'ConstRawPtr'), raw)
        for bad in (raw + param, raw + b'PrefixPtr', raw.replace(param, b'', 1) + param,
                    raw.replace(b'U8)', b'U32)', 1), raw.replace(headers[1], headers[0]),
                    raw.replace(use, b'', 1), raw + use, raw.replace(use, b'', 1) + b'\n\n' + use,
                    raw.replace(reads[2], reads[1])):
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                block.bind_prefix(bad)

    def test_startup_is_transparent_and_only_platform_tags_are_converted(self):
        self.assertIn('initialize', check.ROOTS)
        for name in ('platform::_::detect', 'platform::_::record', 'self_test::ensure',
                     'self_test::ensure_slow', 'self_test::run'):
            self.assertNotIn(name, block.CUTS)
        self.assertIn('self_test::run_checks', block.CUTS)
        self.assertEqual(check.CLAIMS['Launch.short'], ['ChunkKernel.Calls false'])
        for name in ('Launch.first', 'Launch.published', 'Launch.record_step', 'Launch.too_early'):
            self.assertEqual(check.CLAIMS[name], [])
        cast = 'core.intrinsics.transmute'
        call = (b'def platform.Platform.detect : Result platform.Platform := do\n'
                b'  core.intrinsics.transmute platform.Platform code1')
        template = 'axiom ' + cast + ' {Src : Type _} (Dst : Type _) : Src → Result Dst'
        def generate(code, declaration=template):
            return block.signatures(declaration, code, {cast}, cuts={})
        self.assertIn('U8 → Result platform.Platform', generate(call))
        for bad in (b'', call + b'\n' + call, call.replace(b'transmute platform.Platform', b'transmute Other'),
                    call.replace(b'Platform.detect', b'Platform.other'), call + b'\ncore.intrinsics.transmute Other code1'):
            with self.assertRaises(AssertionError):
                generate(bad)
        with self.assertRaises(AssertionError):
            generate(call, template.replace('Src →', 'U16 →'))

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
        src = self.before.parent / 'src'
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

    def test_refuse_a_different_control_flow_shape(self):
        faults = ('loop', 'fallback', 'swapped', 'not-final', 'ambiguous', 'renamed')
        for (index, name), fault in product(enumerate(hot.READERS.values()), faults):
            with self.subTest(index=index, fault=fault):
                altered = deepcopy(self.source)
                steps, i, a, _ = hot._match(altered, name)
                switch = steps[i]['kind']['Switch']
                if fault == 'loop':
                    a.append(statement(14, {'Loop': {}}))
                elif fault == 'fallback':
                    switch['data']['fallback'] = 0
                elif fault == 'swapped':
                    switch['data']['branches'][0][1] = 1
                elif fault == 'not-final':
                    steps[-1]['kind'] = {'StorageDead': 3}
                elif fault == 'ambiguous':
                    steps.insert(0, deepcopy(steps[i]))
                else:
                    altered['translated']['fun_decls'][index]['item_meta']['name'] = 'other'
                self.before.write_text(json.dumps(altered))
                with self.assertRaises((AssertionError, ValueError)):
                    hot.distribute(self.before, self.after)
                self.assertFalse(self.after.exists())


if __name__ == '__main__':
    unittest.main()
