# Audit of `src/each.rs` (partition `cr-08-each`, v0.21.0)

**No Critical or High defects confirmed in this partition.** I found one confirmed Low defect in panic handling and one conditional contract gap. Three further behaviours depend on code outside this file and are listed separately rather than as findings.

I cite locations by symbol and quoted anchor line; I could not count exact line numbers reliably from the pasted text.

## Finding 1: a panic in `hash_held` strands held stages, and the `Held` guard then aborts the process

- **Severity:** Low. The trigger is an internal panic; I found no caller input that reaches it after the index preflight.
- **Location:** `update_turn` → `impl Drop for Held`, `flush_held`, and the progress assertion in `drain`.
- **Failure scenario:**
  1. A turn has hashers in `held` and their later bytes in `waiting`.
  2. `drain` calls `flush_held`, which detaches the list and calls `hash_held`.
  3. `hash_held` panics before committing some stages (any internal `expect`/`assert`, a `StackVec` overflow, or a panic inside `ffi_output::held_groups`).
  4. Unwinding runs `Held::drop`, which calls `drain` again. `held` is now empty, so `flush_held` does nothing.
  5. Every waiting piece belongs to a hasher that still reports `held_group().is_some()`, so each is re-queued and nothing is gathered.
  6. The assertion `waiting.len() < batch.len() || !held.is_empty()` fails inside a destructor during unwinding, which aborts the process.
- **Second path:** if `waiting` was empty at the first panic, the unwind completes but the hasher stays held with no list naming it. The next `update_each` naming it queues the piece, hits "drain made no progress", and aborts the same way in `Held::drop`. This holds unless `held_group()` itself panics on a poisoned hasher, which I cannot see.
- **Consequence:** the detach was meant to stop `Drop` retrying the failing call. It instead recreates the stranded stage the guard exists to prevent, and a caller's `catch_unwind` cannot contain the failure.
- **Evidence:**
  ```rust
  impl Drop for Held<'_, '_> {
      fn drop(&mut self) {
          drain(self.hashers, &mut self.held, &mut self.waiting);
  ```
  ```rust
  let list = core::mem::take(held);
  hash_held(hashers, &list);
  ```
  ```rust
  if hashers[i].held_group().is_some() {
      waiting.push((i, bytes));
  ...
  assert!(waiting.len() < batch.len() || !held.is_empty(), "drain made no progress");
  ```
  The guard's own comment describes the stranded state: "a full stage that no list named any more would have no room for its hasher's next update, and its next turn would wait for ever".
- **Recommended fix:**
  - Wrap the detached list in its own drop guard inside `flush_held`. On unwind it should flush each still-held stage serially (`flush_stage_serial` already exists for `arm`) or poison those hashers so `held_group()` is `None`.
  - Give `Held::drop` a non-asserting drain that stops on no progress instead of panicking.

## Finding 2: `finalize_each` does not visibly check for poisoned hashers before it starts writing

- **Severity:** Low, conditional. It is void if `Hasher::mark_finishing` (not in this partition) panics on a poisoned hasher.
- **Location:** `finalize_each`, the preflight loop and the non-x86-64/AArch64 fallback loop.
- **Failure scenario:** on RISC-V, Cortex-M or wasm, call with `which = [0, 1]` where hasher 1 is poisoned. Hasher 0 is finalized, `out[0]` is written and hasher 0 is reset. Then `take_root_hash` on hasher 1 panics. Message 0's state is gone and `out` is half-written.
- **Contract broken:** the doc says a poisoned hasher is a refused call, and "A refused call hashes nothing, leaves `out` untouched, and leaves every hasher as it was."
- **Evidence:** the preflight has only two checks:
  ```rust
  assert!(i < marked.hashers.len(), ...);
  assert!(!marked.hashers[i].mark_finishing(), "each finalized index is distinct");
  ```
  The fallback then interleaves output and reset:
  ```rust
  out[k] = *hashers[i].take_root_hash().as_bytes();
  hashers[i].reset();
  ```
- **Recommended fix:** add an explicit poison check to the preflight loop, inside the `Marked` guard so earlier marks roll back. Confirm that `ffi_output::finalize_each` has the same all-or-nothing behaviour on x86-64 and AArch64.

## Not confirmed: depends on other partitions

These are not findings. Each is a place where this file relies on an unseen contract.

- **`gather` can drop bytes silently if `gather_part` misbehaves.** `rest` is re-queued only when the hasher is held. If `gather_part(bytes, None, true)` ever returns a non-empty `rest` without holding a stage, those bytes vanish and the digest is wrong with no panic. The existing assertion checks only that something was consumed. Adding `assert!(rest.is_empty())` on the not-held branch would close this cheaply.
- **Production and test use different predicates for the independent-lane route.** Production `independent_lanes` gates on `matches!(platform, Platform::AVX2 | Platform::AVX512)` for any x86-64 OS, and has no gate at all on AArch64. The test helper uses `ffi_output::lanes(platform) != 0`. The doc says "On x86-64 Linux and AArch64". If `lanes()` is 0 for AVX2 on Windows or macOS, production still calls `ffi_output::held_groups`. Whether that has a portable fallback and correct Win64 ABI must be checked in `ffi_output`.
- **SME2 parent kernel read extent.** `hash_block_run` is given as few as one block (a single keyed stage, last level), yet its comment says the kernel "reads a group of sixteen blocks through one pointer". Tail handling must be confirmed in `sme2`.

## Invariants verified in this file

**BLAKE3 conformance**
- Full chunks at index k are hashed with counter k, `CHUNK_START`/`CHUNK_END`, and no increment across lanes.
- Held 16-chunk stages use the stage's counter with `IncrementCounter::Yes`.
- Partial last chunks use counter `c` and `CHUNK_END` only; `ROOT` is added only for single-chunk messages via `hash_by_blocks`.
- The last-block split is correct at 0, 1, 64, 65 and 1024 bytes. An empty message compresses a zero block of length 0 with `CHUNK_START|CHUNK_END|ROOT`.
- The in-place pair-and-carry reduction in `hash_each_middle_wave` produces BLAKE3's tree shape for 2 to 15 chunks. I checked this by induction on the largest power of two below n.
- The live-count formula `((chunks-1)>>round)+1`, the `parent_rounds` count, and the odd-leaf carry are right. Batched reads never overlap earlier writes, including across mid-message flushes.
- Root uses `PARENT|ROOT` with counter 0.
- The `HeldWorkspace` ping-pong ends with the subtree CV in `level[k]` and the two root children in `next[2k..2k+2]`, as `commit_held_groups` expects.

**Key independence**
- Cohorting, tiling, `INDEPENDENT_MIN`, kernel choice and buffer sizes depend only on mode, count, platform and lengths. No key bytes are compared.

**Bounds and memory safety**
- `held` and `waiting` cannot overflow: each piece adds at most one entry to each, and both are checked before every piece.
- The counting sort's `u8` arithmetic is bounded by the `BY_BLOCKS_AT_ONCE <= 255` const assertion.
- Parent `rows` never exceed `N`, including the padded tail row.
- Raw input pointers always cover `k*64` readable bytes; empty items have k = 0 and are never read through.
- Wave storage flushes before `WAVE_MESSAGES` or `WAVE_CVS` is exceeded.

**Guards and concurrency**
- `Marked` clears exactly the marks it set on every refused path.
- The file has no shared mutable state outside test-only thread-locals.
- The plain cohort's SME2 turn is dropped before the keyed hashers take their own.