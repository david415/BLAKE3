# Audit of `src/many.rs` — partition `cr-07-many`, v0.21.0 @ `db6038ea`

**No confirmed Critical, High or Medium defects in this partition.** I found one Low issue, and it is conditional on code outside this file. The audit is by reading only: nothing was compiled or run, and the kernels this file calls (`sme2::*`, `neon_hybrid::*`, `pair::*`, `ffi_packed::*`, `ffi_output::*`) are not in the partition.

## Finding 1 — zero-padding precondition is checked only in debug builds

- **Severity:** Low. This is a wrong-digest hazard, not a memory-safety one, and it is conditional on a raw-slice caller reaching `hash_many_on` without going through `Batch`.
- **Location:** `src/many.rs:59-62` (`assert_slots`, the `debug_assert!`), reached from `src/many.rs:81` (`pub fn hash_many_on`). Line numbers are counted from the supplied text.
- **Concrete trigger:** release build, `len = 1`, `slot = 64`, 16 slots each holding `0x61` followed by 63 bytes of `0xFF`, any mode.
  - `assert_slots` passes, because only shape and length are checked in release.
  - The batch goes to the short-run kernels (`one_block_groups`, `hash_many_one_block_raw` or `sme2::hash_messages_raw`) with `last_len = 1`.
  - Per the module doc those kernels compress the whole 64-byte block in place, so the `0xFF` bytes enter the compression. If so, the output is not `BLAKE3("a")` (the kernels are outside this partition, so I could not confirm they do not mask).
  - The same slot with `outputs.len() == 1` takes the serial path on `&input[..len]` and returns the correct digest. Results then depend on batch count and ISA, and a debug build panics instead.
- **Primary-source evidence:**
  - Module doc: `zero past its end, so every kernel reads whole blocks in place and records the last block's true length`
  - `assert_slots`: `debug_assert!( len % BLOCK_LEN == 0 || slot == len || input.chunks_exact(slot).all(|s| s[len..].iter().all(|&b| b == 0)), "every slot's bytes past its message are zero" );`
  - Its justification: `// Debug-only: O(count * padding) scan ... too expensive per batch call in release, where Batch/Part types guarantee zero padding for safe callers.`
  - Entry point taking a raw slice: `pub fn hash_many_on(input: &[u8], len: usize, slot: usize, key: &CVWords, flags: u8, outputs: &mut [[u8; OUT_LEN]], platform: Platform)`
  - Exact-length single path: `*first = *crate::hash_serial_on(&input[..len], key, flags, platform).as_bytes();`
- **Recommended fix:** either make `hash_many_on` and `assert_slots` `pub(crate)` so that `Batch`/`Part` are the only way in, or keep them public and enforce the padding check in release (or mark the raw-slice entry `unsafe` or `_unchecked`). If the module is already crate-private and every caller builds its slots from `Batch`, this finding is void.

## Invariants verified

**Specification conformance**
- **Single-block messages:** `whole_messages` and `hash_run` use `CHUNK_START | CHUNK_END | ROOT`, counter 0, no increment.
- **Multi-block single-chunk messages:** `CHUNK_START` on the first block and `CHUNK_END | ROOT` on the last, counter 0 (`hash_blocks_x86`, `hash_blocks`, `hash_run_padded`, `hash_run_short`).
- **Two-chunk path (`hash_two_chunks`):** first chunk at counter 0 and second at counter 1, neither with `ROOT`; the parent uses `flags | PARENT` with `ROOT`, counter 0, keyed with `key`.
- **Across path (`hash_group_across_with_cvs`):**
  - Chunk `k` uses counter `k`.
  - The partial chunk uses counter `full`, with `CHUNK_START` only on its first block and `CHUNK_END` only on its last.
  - `before_last = (partial - 1) / BLOCK_LEN` is correct at 1, 64, 65 and 1023 bytes.
- **Parents (`subtree_across`):** pairing follows `left_chunks`; `ROOT` is set only on the top parent; counter 0.
- **Boundaries:**
  - Empty messages are filled from one serial digest.
  - `last_len = len - (slot - BLOCK_LEN)` lies in 1..=64 for every reachable `len`.
  - The exact-64-byte and exact-1024-byte cases route correctly.
  - A count of 0 or 1 short-circuits.
- **Mode flags:** `flags` passes through unchanged on every path.
- **Not applicable:** no 64-bit counter arithmetic or XOF seeking occurs in this file.

**Key independence**
- Every branch, grouping decision and lane assignment depends only on `len`, `slot`, `count` and `platform`. `key` is only forwarded.

**Memory safety**
- **Slot shape:** `slot` and `input.len() == slot * count` are asserted in release before any kernel call; the multiplication is checked.
- **Pointer bounds:** every raw pointer comes from `chunks_exact(slot)` or a bounds-checked index, and reaches the full `blocks * BLOCK_LEN` the kernel is told to read.
- **Padded lanes:** spare lanes repeat a valid last pointer (`fill_ptrs`, `hash_chunked`, `hash_blocks_rounded_x86`, the `count == 3` case).
- **Scratch outputs:** rounded-up kernels write into stack scratch of the full `target` width; only the real digests are copied out.
- **Stack tables:** `fill_ptrs` asserts `count <= lanes <= TABLE`, and callers chunk by `TABLE`, 16 or `ACROSS_GROUP`.
- **CV table tiers:** the 4/8/16 tiers always cover `chunks`, and `cvs[full]` is in range.
- **`SME2_CHUNKED_MIN`:** indexing is guarded by `chunked(len)`, and `min - 2` cannot underflow with the current table (smallest entry is 7).

**Concurrency and unwinding**
- This file's only synchronisation is the SME2 turn in `try_whole_group`. It is taken after the user `input` callbacks, held only across the kernel call, and dropped before the `output` callbacks. A panicking callback cannot hold it.

## Dependencies this file cannot establish

These are obligations on other partitions, not findings here.

- **`Platform` forgeability:** `hash_many_on` is a safe `pub fn` whose `unsafe` blocks rely on `platform` being a detected ISA. This is sound only if `Platform` values cannot be constructed outside detection by external code.
- **`hash_packed_groups` remainder:** `hash_run_packed64` passes the remainder to `hash_run`, whose table holds `TABLE` entries. This requires the remainder to be smaller than one SIMD group.
- **`StackVec` overflow:** the 16-block path of `hash_blocks_x86` has no `lanes.len() == count` assertion, unlike its siblings. It relies on callers chunking by `TABLE` and on `StackVec::extend` not truncating silently.
- **SME2 turn and platform downgrade:** consistency between `sme2_sized` and the dispatch here assumes callers pass a non-SME2 platform when no turn is held. With an SME2 platform, the kernels engage at exactly the thresholds `sme2_sized` encodes, provided `hash_packed_groups` and `hash_block_run` run no SME2 group for fewer than 16 messages.
- **Padded-lane kernels:** `sme2::hash_messages_raw` must store only the real digests when given more lanes than outputs.