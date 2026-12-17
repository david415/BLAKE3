"""Shared semantic faults in the ordinary and prepared hash entry points."""

import re

from control_result import equalities

# Change Rust, not Lean. For a release case the full dev proof must
# still succeed before the changed release operation reaches the goal.
SHARED = (
    ('context', 'throughput.rs', 'context.as_bytes(), IV, DERIVE_KEY_CONTEXT)',
     'context.as_bytes(), IV, DERIVE_KEY_CONTEXT | 1)', 'dev', 'Entry'),
    ('prepared', 'lib.rs', 'context_key.as_bytes()), flags: DERIVE_KEY_MATERIAL',
     'context_key.as_bytes()), flags: KEYED_HASH', 'dev', 'Initial'),
    ('scratch', 'lib.rs', '(room.write(key), flags)', '(room.write([key[0]; 8]), flags)', 'dev', 'Initial'),
    ('material', 'convenience.rs', 'crate::hash_serial_cold(input, key, flags)',
     'crate::hash_serial_cold(input, key, if cfg!(debug_assertions) { flags } else { 0 })', 'release', 'Entry'),
    ('plain', 'convenience.rs', 'crate::hash_serial_cold(input, IV, 0)',
     'crate::hash_serial_cold(input, IV, 1)', 'dev', 'Entry'),
)
_CLAIM = ('        match INIT_STATE.compare_exchange(expected, running_tag, Acquire, Acquire) {\n'
          '            Ok(_) => {\n'
          '                let failed = Failed;')
# Both families run this startup code and share its proofs.
STARTUP = (
    ('acquire', 'platform.rs', 'is_initialized_word(DETECTED.load(core::sync::atomic::Ordering::Acquire))',
     'is_initialized_word(DETECTED.load(core::sync::atomic::Ordering::Relaxed))', 'dev', 'Publication'),
    ('premature', 'platform.rs', '        match Self::from_code(code) {\n            Some(platform) => platform,\n            None => not_initialized(),\n        }',
     '        match Self::from_code(code) {\n            Some(platform) => platform,\n            None => if DETECTED.load(core::sync::atomic::Ordering::Relaxed) == 0 { not_initialized() } else { Platform::NEON },\n        }', 'dev', 'Publication'),
    ('mask', 'platform.rs', '(detected & 0xff00) + platform as u16',
     '(detected & if cfg!(debug_assertions) { 0xff00 } else { 0x7f00 }) + platform as u16', 'release', 'Publication'),
    ('owner', 'self_test.rs', '| u64::from(unsafe { getpid() }.cast_unsigned());',
     '| u64::from(unsafe { getpid() }.cast_unsigned()) | 1;', 'dev', 'Initialize'),
    ('claim', 'self_test.rs', _CLAIM + '\n                run();', '        run();\n' + _CLAIM, 'dev', 'Initialize'),
    ('publish', 'platform.rs', 'with_platform(detected, self as u8), Release, Relaxed)',
     'with_platform(detected, self as u8), Relaxed, Relaxed)', 'dev', 'Initialize'),
    ('finish', 'self_test.rs', 'INIT_STATE.store(2, Release);',
     'INIT_STATE.store(if cfg!(debug_assertions) { 2 } else { 1 }, Release);', 'release', 'Initialize'),
)
ARM = STARTUP + (
    ('turn', 'platform.rs', 'if sme2_sized && matches!(platform,',
     'if !sme2_sized && matches!(platform,', 'dev', 'Route'),
    ('prefetch', 'lib.rs', 'prefetch_cold(input.len(), turn.platform(), false);',
     'prefetch_cold(input.len(), turn.platform(), true);', 'dev', 'Route'),
    ('wide', 'lib.rs', 'platform, input.len() >= SME2_SIZED_LEN);',
     'platform, if cfg!(debug_assertions) { input.len() >= SME2_SIZED_LEN } else { input.len() > SME2_SIZED_LEN });',
     'release', 'Route'),
)
X86 = STARTUP + (
    ('worker', 'tree.rs', 'chunk_root::chunk_root(self.platform, input, self.key, self.flags)',
     'chunk_root::chunk_root(self.platform, input, self.key, 0)', 'dev', 'Backend'),
    ('tree', 'throughput.rs',
     '            crate::hash_serial_on(input, self.domain.key(), self.domain.flags(), turn.platform())',
     '            crate::hash_serial_on(input, self.domain.key(), '
     'if cfg!(debug_assertions) { self.domain.flags() } else { 0 }, turn.platform())', 'release', 'Route'),
)


def cases(arm):
    prefix = 'arm-entry-' if arm else 'x86-entry-'
    return [(prefix + tag, *(family(part, arm) for part in edit)) for tag, *edit in SHARED + (ARM if arm else X86)]


def family(text, arm):
    """The startup faults are written for Arm64. Where one names a platform, x86-64 plants its own first variant."""
    return text if arm else text.replace('Platform::NEON', 'Platform::SSE41').replace('Platform.NEON', 'Platform.SSE41')


# Mutant on the left and the original obligation on the right. If the
# required call has simplified away, require that exact local hypothesis.
GOALS = {
    'context': ('lift (32#u8 ||| 1#u8) let h ← hash_serial s IV i1', 'ok v', 'run : hash_serial s IV 32#u8 = ok v'),
    'prepared': ('let i ← KEYED_HASH', 'key := KeyLoad.cv p, flags := 64#u8', 'keyed : KEYED_HASH = ok 16#u8'),
    'scratch': ('some (Array.repeat 8#usize i)', 'ok ((d.key, d.flags), some d.key)'),
    'material': ('hash_serial_cold x k 0#u8', 'ok v', 'run : hash_serial_cold x k f = ok v'),
    'plain': ('hash_serial_cold x IV 1#u8', 'ok v', 'run : hash_serial_cold x IV 0#u8 = ok v'),
    'acquire': ('Runtime.startup.read { initial := 0#u16 } core.sync.atomic.Ordering.Relaxed',
                'ok (lo != 0#u8)',
                'read : Runtime.startup.read { initial := 0#u16 } core.sync.atomic.Ordering.Acquire = ok (slot hi lo)'),
    'premature': ('if slot hi 0#u8 = 0#u16 then fail Error.panic else ok platform.Platform.NEON', 'fail Error.panic',
                  'read : Runtime.startup.read { initial := 0#u16 } core.sync.atomic.Ordering.Relaxed = ok (slot hi 0#u8)'),
    'mask': ('U16.wrapping_add (slot hi old &&& 32512#u16)', 'ok (slot hi new)',
             'x : UScalar UScalarTy.U16 := slot hi old &&& 65280#u16'),
    'owner': ('self_test.ensure_slow_loop (owner pid ||| 1#u64) 0#u64', 'self_test.ensure_slow_loop (owner pid) 0#u64'),
    'claim': ('(do let _ ← self_test.run claim complete ok (done ()))', 'do claim let _ ← self_test.run complete ok (done ())'),
    'publish': ('(slot hi (tag p)) core.sync.atomic.Ordering.Relaxed core.sync.atomic.Ordering.Relaxed',
                '(slot hi (tag p)) core.sync.atomic.Ordering.Release core.sync.atomic.Ordering.Relaxed'),
    'finish': ('Runtime.startup.finish { initial := 0#u64 } 1#u64 core.sync.atomic.Ordering.Release', 'complete',
               'finish : Runtime.startup.finish { initial := 0#u64 } 2#u64 core.sync.atomic.Ordering.Release = complete'),
    'turn': ('let b2 ← core.sync.atomic.AtomicBoolAlign1U8.load b1 core.sync.atomic.Ordering.Relaxed',
             'ok { platform := p, held := false }'),
    'prefetch': ('Runtime.prefetch (Slice.len x) turn.platform true',
                 'Runtime.prefetch (Slice.len x) token.platform false'),
    'wide': ('platform.Sme2Turn.take p (decide (Slice.len x > 16384#usize))',
             'platform.Sme2Turn.take p (decide (16384 ≤ (↑x).length))'),
    'worker': ('chunk_root.chunk_root k.platform x k.key 0#u8', 'chunk_root.chunk_root k.platform x k.key k.flags'),
    'tree': ('hash_serial_on x s.domain.key 0#u8 p', 'hash_serial_on x s.domain.key s.domain.flags p'),
}


def require(name, profile, proof_error, errors):
    tag = name.rsplit('-', 1)[1]
    assert profile == ('release' if tag in ('material', 'wide', 'tree', 'mask', 'finish') else 'dev'), name
    left, right, *required = (family(term, name.startswith('arm-entry-')) for term in GOALS[tag])
    goals = equalities(name, proof_error, errors)
    # Only the three non-plain modes write scratch. Require all three.
    branches = ['keyed', 'prepared', 'context'] if tag == 'scratch' else [None]
    assert len(goals) == len(branches), (name, goals)
    for (context, lhs, rhs), branch in zip(goals, branches, strict=True):
        for term, side in ((left, lhs), (right, rhs)):
            assert re.search(r'(?<!\w)' + re.escape(term) + r'(?!\w)', side), (name, term, side)
        assert all(term in context.splitlines() for term in required), name
        if branch:
            assert 'case ' + branch in context.splitlines(), (name, branch)
