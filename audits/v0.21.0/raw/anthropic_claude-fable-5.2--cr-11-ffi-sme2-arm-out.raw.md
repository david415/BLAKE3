# Audit of partition `cr-11-ffi-sme2-arm-out` (`src/ffi_sme2.rs`, `src/ffi_output_aarch64.rs`)

**Result: no Critical or High defects confirmed; one Medium and two Low findings, plus one conditional observation that needs the assembly to settle.**

The audit covers only the two Rust wrapper files. The assembly kernels (`c/blake3_sme2*.S`, `neon_output8`) and `neon_hybrid`, `each`, `output_common`, `platform` and `os` are outside this partition. Counter carry inside the kernels, `d8–d15` preservation across `smstart`/`smstop`, and guard-page behaviour of the kernels are therefore not verified here.

Line numbers are approximate (counted by hand from the listing); symbol names are exact.

---

## Finding 1 — `thread_scratch_ptr` has no body on any OS other than macOS, Linux, Windows or bare metal

- **Severity:** Medium (build failure on the affected targets; no runtime impact where it compiles)
- **Location:** `src/ffi_sme2.rs` ≈ 844–854, `thread_scratch_ptr`

**Failure scenario:** Build for any AArch64 target whose `target_os` is not `macos`, `linux`, `none` or `windows`. Examples: `aarch64-apple-ios` (iPadOS on M4, which the module header names as the target hardware), `aarch64-linux-android` (`target_os = "android"`), FreeBSD, tvOS, visionOS. Both `cfg` blocks are stripped, the function body is empty, and the function evaluates to `()` against a declared `Option<*mut u8>`. That is a hard `E0308` error.

This assumes the module itself is compiled on those targets. The `mod ffi_sme2` gating is not in this partition; if it is restricted to the four listed OSes, this finding is moot.

**Evidence:**
```rust
fn thread_scratch_ptr() -> Option<*mut u8> {
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        tls_scratch::get_or_init()
    }
    #[cfg(any(target_os = "none", target_os = "windows"))]
    {
        None
    }
}
```

**Fix:** Make the second arm the exact complement: `#[cfg(not(any(target_os = "macos", target_os = "linux")))] { None }`. Optionally extend `tls_scratch` to other POSIX targets, with the correct `MAP_ANON` value for each.

---

## Finding 2 — The per-thread flat-walk scratch has no re-entrancy guard

- **Severity:** Low (Medium if hashing is documented as async-signal-safe)
- **Location:** `src/ffi_sme2.rs` ≈ 631–637 `flat_walk`; `walk_in`; `tls_scratch::get_or_init`

**Wrong-digest trigger:**
1. Thread T is inside `walk_in` on its mapped scratch, for any subtree of 32 to 1024 chunks.
2. A signal is delivered on T between two kernel calls, or during one.
3. The handler hashes an input that also takes the flat walk (32 KiB or more, power-of-two subtree).
4. `pthread_getspecific` returns the same block. The handler's walk overwrites the pointer table at offset 0 and both chaining-value buffers.
5. The handler returns. The interrupted walk continues reducing the handler's chaining values and returns a wrong CV or digest, with no error.

The stack-backed path does not have this problem. The safety comment only considers synchronous re-entry.

**Evidence:**
```rust
if let Some(base) = thread_scratch_ptr() {
    // Sound: this thread's mapped block is 4 KiB-aligned (`SCRATCH` bytes),
    // outlives the call, and the walk calls nothing that re-enters it.
    return unsafe { walk_in(input, key, chunk_counter, flags, keep, out, n, base, SCRATCH) };
}
```
```rust
let existing = unsafe { pthread_getspecific(key) };
if !existing.is_null() {
    return Some(existing.cast::<u8>());
}
```

**Fix:** Keep a per-thread busy flag. The layout uses at most 60 416 of the 65 536 bytes, so the block's last byte is free for it. Set it before `walk_in`, clear it after, and take `walk_on_stack` if it is already set.

---

## Finding 3 — `fork()` can leave the scratch key stuck in "creating", forcing 64 KiB stack frames permanently

- **Severity:** Low (no wrong digest; permanent degradation and a stack-overflow hazard on small stacks)
- **Location:** `src/ffi_sme2.rs` ≈ 783–803 `tls_scratch::init_key`; ≈ 695–707 `walk_on_stack_large`

**Failure scenario:**
1. Thread A wins `compare_exchange(0, 1)` and is inside `pthread_key_create`.
2. Thread B calls `fork()`. The child has only B, with `KEY_STATE == 1`.
3. Nothing ever moves the child's state out of 1. `scratch_key` falls to `init_key`, which hits `Err(_) => None` on every call.
4. Every flat walk in the child therefore runs `walk_on_stack`. For more than 64 chunks that is a 64 KiB frame aligned to 4 KiB, plus about 49 KiB of zeroing per call.

The same stack path is taken, transiently or permanently, in these cases:
- another thread is mid-creation (transient);
- `pthread_key_create` fails, e.g. key exhaustion (state 3, permanent);
- `mmap` or `pthread_setspecific` fails;
- always on Windows and bare metal.

The sibling file documents and tests worker stacks of 24 KiB (`stack_size(24 * 1024)`; "worker threads with small stacks (e.g. 24 KiB on AArch64) never overflow"). A walk of 128 chunks or more on such a thread in any of these states overruns the stack. With a guard page that is a crash; without one it is memory corruption.

**Evidence:**
```rust
match KEY_STATE.compare_exchange(0, 1, Ordering::Acquire, Ordering::Acquire) {
    Ok(_) => { ... }
    Err(2) => Some(KEY_VAL.load(Ordering::Relaxed)),
    Err(_) => None,
}
```
```rust
let mut block = Scratch([core::mem::MaybeUninit::<u8>::uninit(); SCRATCH]);
```

**Fix:**
- Remove the "creating" state. Call `pthread_key_create` optimistically, publish the key with a single CAS, and `pthread_key_delete` the loser's key. Nothing can then be stuck across `fork`.
- When no mapped scratch is available and the subtree exceeds 64 chunks, return to the caller's ordinary tree walk instead of reserving 64 KiB of stack.

---

## Conditional observation — `held_groups_in` is the only SME2 call site with no zero-group guard

- **Severity:** Low, unconfirmed. Impact depends on the assembly and on whether any caller passes an empty `held`; neither is in this partition.
- **Location:** `src/ffi_output_aarch64.rs` ≈ 147–149 `held_groups`, ≈ 188–197 `held_groups_in`

**Scenario:** `held_groups(hashers, &[], platform)` routes to `held_groups_in::<4, 32>` with `n == 0`. On SME2 this takes the `Sme2Turn` and calls the kernel with `groups == 0` and dangling pointers from empty `StackVec`s. Every other wrapper guards this case explicitly, which suggests the kernels are not written to accept zero:
- `if full_groups > 0` in `hash_many` and `hash_block_run`;
- `if count == 0 { return; }` in `hash_messages_raw`;
- `if counters.is_empty() { return; }` in `hash_groups_at`;
- `if groups == 0 { return 0; }` in `xof_many`;
- `if lane_groups > 0` in `walk_in`.

If the keyed kernel's loop is count-then-test, zero groups means an unbounded out-of-bounds read and write.

**Evidence:**
```rust
if held.len() <= 4 {
    held_groups_in::<4, 32>(hashers, held, platform);
```
```rust
blake3_servil_sme2_chunks_keyed(
    chunks.as_slice().as_flattened().as_ptr(),
    ...
    n as u64,
)
```

**Fix:** Add `if held.is_empty() { return; }` at the top of `held_groups`, or of `held_groups_in` before the turn is taken.

---

## Invariants checked and found to hold

**Flags and counters**
- `hash_many`: chunk packing is `flags | start<<8 | end<<16`. One-block inputs use `flags | flags_start | flags_end` with the counter unchanged. The NEON remainder counter is `counter + done` only under `IncrementCounter::Yes`.
- `hash_chunked_messages`: chunk k runs at counter k (step bit 32, then the last chunk at `chunks-1`). `last_len % 64` encodes 64 as 0. Parents use counter 0 with `flags | PARENT`. `ROOT` is applied only to the final pair.
- `walk_in` and `walk_in_neon`: chunk counters are `chunk_counter + index`. `ROOT` is never set. The 18/16 partition is exact for 256, 512 and 1024 chunks (8+7, 24+5, 56+1 groups) and uses groups of 16 only for 32, 64 and 128.
- `hash_independent_one_block` and `hash_many_keyed_one_block`: flags are `CHUNK_START | CHUNK_END | ROOT` (plus `KEYED_HASH`) at counter 0. Empty input is a zero block with length 0.

**Tree shape**
- Pair-adjacent-with-odd-carry in `hash_chunked_messages` reproduces BLAKE3's left-full tree for every count from 2 to 15.
- The carried row `cv(nodes-1)` to `cv(parents)` never overlaps and is not overwritten by the level's output.

**Bounds**
- `scratch_layout` gives non-overlapping table, CV and half-level regions for n = 32 to 1024. Padded 32-CV reads and 16-CV writes fit, including the exact-fit 8 KiB small tier.
- `ChunkedScratch` capacities (15 CV rows, 7 pair rows, 240 pointers) cover the maxima.
- The overlap tail copies exactly `rest` values in both `hash_many` and `hash_block_run`, and the recursion terminates.
- The gather buffer is 8192 bytes, matching 8 groups.

**Provenance and uninitialised memory**
- Table inputs are copied before the single-pointer parent kernel reads them; `hash_block_run` uses the run's own pointer.
- `MaybeUninit` scratch is only touched through raw pointers. `walk_in_neon` zeroes before forming slices. Stack scratch is zeroed before padded reads.

**Decline paths**
- Every kernel return goes through `svl_ok`, and every decline recomputes on NEON from the original inputs.

**Atomics and TLS**
- The `KEY_VAL` relaxed store is published by the `Release` store of state 2 and read after an `Acquire` load.
- POSIX nulls the slot before running `destroy_scratch`, so there is no use-after-unmap at thread teardown.

**Key independence**
- Classification in `finalize_each`, tiling in `hash_independent_one_block`, and grouping in `held_groups_in` depend only on counts, lengths and mode, never on key bytes or key equality.