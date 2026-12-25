# Audit of `src/throughput.rs`, partition `cr-06-throughput`, v0.21.0

**Result:** one Low-severity defect, in SME2 turn handling. I found no defects in BLAKE3 conformance, key-independence or memory safety in this file.

The file has no `unsafe`, no atomics and no FFI declarations of its own. Everything below rests on this file's text alone; callee bodies (`hash_serial_on`, `many::*`, `ffi_*`, `platform::*`) are outside the partition and were not inspected.

---

## Finding 1: `hash_many_keyed_one` long-input path bypasses the process-wide SME2 turn

**Severity:** Low. Digests remain correct and there is no memory-safety impact; this is a contention and documented-contract violation.

**Location:** `src/throughput.rs:139-164`, `hash_many_keyed_one`. The raw platform is taken at line 141 and used at lines 159-161 (line numbers counted from the supplied text).

**Concrete failure scenario:**
- Target: AArch64 host where `Platform::detect()` returns `Platform::SME2` (Apple M4 or later, 512-bit SME2 Linux).
- Thread A legitimately holds the turn, for example inside `TreeHasher::hash` on a 1 MiB input.
- Thread B calls `hash_many_keyed_one(&keys, &input, &mut out)` with `input.len() > 64`, for example 64 KiB.
- B passes the undowngraded `Platform::SME2` to `hash_serial_on` once per key, without ever calling `Sme2Turn::take`.
- B therefore runs SME2 kernels alongside A, for `keys.len()` consecutive hashes. This is the shared-matrix contention the turn exists to prevent.
- The function also offers no `on_this_core` escape and applies no size gate, so mid-size inputs are handed `Platform::SME2` as well.

**Primary-source evidence:**

The offending path:
```rust
let platform = crate::platform::Platform::detect();
...
} else {
    for (key, dst) in keys.iter().zip(out.iter_mut()) {
        let cv = crate::platform::words_from_le_bytes_32(key);
        *dst = *crate::hash_serial_on(input, &cv, KEYED_HASH, platform).as_bytes();
    }
}
```

Every other call to `hash_serial_on` in this file first downgrades the platform through a turn (`TreeHasher::hash` and `hash_long`):
```rust
let turn = self.turn(input.len());
crate::hash_serial_on(input, self.domain.key(), self.domain.flags(), turn.platform())
```

`hash_serial_on` cannot be taking the turn itself, because the file's own test shows a nested acquire is refused:
```rust
let contended = crate::platform::Sme2Turn::acquire();
assert!(!contended.is_sme2());
```
If it re-acquired internally, the `TreeHasher::hash` pattern above could never reach SME2.

The contract being broken is stated in the `on_this_core` documentation: "calls hashing 16 KiB or more … take a process-local, best-effort turn on SME2". The tests enforce it for sibling APIs, for example `"parent_cvs bypassed a held SME2 turn"` and `"subtree_cv_under with contended turn must stay on NEON"`.

**Recommended fix:** take the turn once around the whole key loop and pass the granted platform:
```rust
} else {
    let turn = crate::platform::Sme2Turn::take(platform, input.len() >= crate::SME2_SIZED_LEN);
    let platform = turn.platform();
    for (key, dst) in keys.iter().zip(out.iter_mut()) { ... hash_serial_on(input, &cv, KEYED_HASH, platform) ... }
}
```
Add a held-turn regression test modelled on `compress_batch_methods_honor_a_held_sme2_turn`, asserting no SME2 entry appears in `RAN_ENTRIES`.

---

## Same pattern, not confirmable from this partition

These pass a raw `self.platform()` (possibly `Platform::SME2`) to a callee without a turn. I am not reporting them as defects because the callee may take the turn itself or never dispatch SME2.

- **`TreeHasher::try_hash_group`** calls `crate::many::try_whole_group(..., self.platform(), output)`. `hash_each_on` receives the same raw platform and the tests show it takes the turn internally; check that `try_whole_group` does too.
- **`Compressor::compress_at` and `compress_merkle_path_trunc16`** pass `self.platform()` directly. This is safe only if `compress_one_at` and `compress_merkle_path_on` never select SME2 kernels for single-lane work.
- **`Platform::own_core()` and `initialize()` enforcement.** `hash` and `hash_long` call `Platform::detect()` explicitly even when pinned, while `bare_parent_cv`, `bare_root_hash` and `hash_blocks_inner` rely on `self.platform()`. Confirm `own_core()` enforces initialization as `detect()` does; otherwise a pinned `TreeHasher` skips the check on the AArch64 fast paths.

---

## Invariants verified, no defect

**Place packing**
- `place()` accepts exactly the indices where `(index+1) << (level+10) <= 2^64-1`; index stays below 2^54, so it never carries into the level bits at shift 56.
- `UNSET == 0` is unreachable for a set value because the stored level is `level+1 >= 1`.
- `half_places` and `parent_place` are exact inverses.
- `parent_place` cannot produce level 54, since level 53 admits only index 0 and so has no sibling.

**Tree shape**
- `last_max` cannot overflow: `first_chunk <= 2^54-1`, and `CHUNK << tz <= 2^63`.
- A right child starts at `(index+1) << level` with `index` even, so its trailing-zero count is exactly `level` and its length is at most that of the left sibling.
- `last_parent_cv` and `root_children` length sums cannot overflow, and results satisfy `last_max` recursively.
- A `LastCv` with `first_chunk == 0` can never be a right child.
- `left_len` matches the specification up to `u64::MAX`.

**Domain flags**
- `context_key` uses `IV` with `DERIVE_KEY_CONTEXT`.
- Non-root subtree CVs use `CHUNK_END` only.
- Parents use `flags | PARENT` with counter 0 and block length 64.
- Roots add `ROOT` (`CHUNK_END | ROOT` for a single chunk, `PARENT | ROOT` otherwise).
- `hash_many_keyed_one` uses `KEYED_HASH` with counter 0 and the true block length, including 0.
- Chunk counters are passed as full `u64` (`index << level`).

**`Compressor`**
- The documented XOF equivalence is bounded at `counter < 2^58`, so `64 * counter` fits in `u64`.
- `TreeHasher::compressor()` preserves both the domain and `on_this_core`.

**Timing and secrecy**
- `Cv` and `LastCv` equality uses non-short-circuit `&` with `ct::eq_32`.
- `Debug` output and all panic messages print places only, never chaining bytes.
- Control flow in this file depends only on lengths, counts and mode kind; `hash_many_keyed_one` never compares or groups key bytes here.

**Panic and unwind**
- Turns are RAII locals, so assertion panics while a turn is held release it.
- Slice arithmetic in `parent_cvs` and `bare_parent_cvs_on` is bounds-safe: at most 32 values and 16 parents per round, and the even child count is asserted first.