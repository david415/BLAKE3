**No confirmed defects in this delta partition.**

This verdict rests on reading the diff only; nothing was compiled or run. Several changes depend on code outside this partition (`src/block.rs`, `src/ffi_output.rs`, `src/ffi_tweak.rs`, `src/neon_hybrid.rs`, `src/chunk_root.rs`, `src/platform.rs`), so they are verified only as far as the call sites shown. Line numbers below are post-image and derived from the hunk headers.

## What I checked and found sound

- **`src/incremental.rs:551-563` (finishing mark and rollback).** `mark_finishing` now ORs in `FINISHING_BIT` (`0x0100`) and `clear_finishing` ANDs it out, so the hint in the low byte survives a refused `finalize_each`.
  - `Poisoned` (`0x0200`) is disjoint from the finishing bit, and `mark_finishing` still calls `assert_not_poisoned()` first, so `0x0300` is unreachable.
  - A duplicate index such as `[0, 1, 0]` still returns `true` on the second mark, because the bit is tested before it is set.
  - `hint_buffer_cap` returns `None` for `Finishing(_)` and `Poisoned`, matching the old `254 | 255 => None`.
  - `HintCode::from_hint` cannot produce a code above 253, so `buffer_cap`'s catch-all arm never sees 254 or 255.

- **`src/each.rs:701-733` and `:823-830` (in-place final block).** The `ZERO_PADDED` branches pass the same `k + 1`, `counter`, `flags`, `CHUNK_START`, `flags_end` and `lengths` as the copying branch. The serial tail still sets `CHUNK_START` only when `k == 0` and passes the true tail length, not 64. An empty item gives `k = 0`, `last = 0`.

- **`src/each.rs:1064-1072` (partial-chunk tails).** The guard `full == c && len > c * CHUNK_LEN` is unchanged, so `chunk_tail(c)` is only called for a 1 to 1023 byte tail. The counter `c as u64` and `CHUNK_END` without `ROOT` are unchanged.

- **`src/each.rs` (`alone: impl Fn(I) -> Hash`).** The routing in `hash_each_middle` is unchanged (`chunks <= 1 && by_blocks` skips; `chunks <= 1 || chunks >= ALONE_CHUNKS` goes to `alone`). Only the argument type changed.

- **`src/many.rs`.** `Platform::AVX512 { .. }` to `Platform::AVX512` (and the NEON, AVX2, SME2 equivalents) match the same variants; no dispatch change.

- **`src/throughput.rs:139-164` (`hash_many_keyed_one`).**
  - The length assert precedes any write.
  - `input.len() as u8` is guarded by `<= BLOCK_LEN`.
  - The scalar remainder uses counter 0 and `KEYED_HASH`, which equals `keyed_hash` for one block, including empty input.
  - If `done` exceeds `out.len()` the remainder range is simply empty.
  - There is no key comparison or key-dependent branching in this function.

- **`src/throughput.rs` (`Compressor`).** Every batch method binds the turn to a named `turn` that lives across the kernel call, and passes `turn.platform()`. `TreeHasher::compressor()` copies both `domain` and `on_this_core`.

- **`src/throughput.rs:990-1005` (`hash_blocks_inner`).** Counter 0 and `CHUNK_END | ROOT` are correct for a root chunk of at most 1024 bytes. Longer inputs go to `self.hash(input.as_bytes())` as before.

## Not verifiable from this partition

These are not findings. Each is an assumption the delta makes about code I was not given.

1. **Zero-padding invariant of `Blocks`.** `each.rs:706` and `:824` now feed `last_block_padded()` straight to the compressor. If any safe constructor (`from_mut`, `From<&[Block]>`, `Batch::message_blocks`, `chunk_tail`) can yield non-zero bytes past `len` in the final block, the result is a silently wrong digest. `last_block_padded()` must also index block `(len-1)/64`, not the last block of the backing slice. The one `message_blocks` test in this delta uses whole-block messages (`2 * CHUNK_LEN`), so it does not exercise a padded tail from a `Batch`.

2. **Over-read in `neon_hybrid::hash_last_lanes`.** The final-block pointers used to point into one contiguous 16×64 stack array; they now point at separate 64-byte blocks or the shared `Block::ZERO`. This is sound only if the kernel reads exactly 64 bytes per pointer.

3. **Hasher layout.** The comment at `incremental.rs` claims the `u16` state fits in existing trailing padding so `size_of::<Hasher>()` is unchanged. That needs a compile-time size assertion; none is in this diff.

4. **SME2 turn in `hash_many_keyed_one`.** `throughput.rs:141` passes `Platform::detect()` directly to `hash_many_keyed_one_block` and `hash_serial_on` without a `Sme2Turn`. Every `Compressor` batch method in the same file was moved to turn-gated dispatch. If either callee can enter SME2 streaming mode on the platform it is handed, this is a turn-discipline gap.

5. **Empty input and non-AVX2 platforms in `hash_blocks_inner`.** `chunk_root_blocks` and `hash_chunk_blocks::<true>` are new call targets for a lone item of at most one chunk. They must handle length 0 and, on x86-64, SSE-only platforms.

## Non-defect observations

- **`throughput.rs:1713-1717`.** The doc comment "All six multi-lane `TreeHasher::compress_*` batch methods must honor a held process-wide `Sme2Turn`…" sits on `tree_hasher_compressor_preserves_domain_and_on_this_core`. It belongs on `compress_batch_methods_honor_a_held_sme2_turn` and names methods that no longer exist on `TreeHasher`.
- **Removed lint allows.** `#[allow(clippy::too_many_arguments)]` and `#[allow(clippy::len_without_is_empty)]` were dropped in `each.rs`, `many.rs` and `throughput.rs`. If no crate-level or `clippy.toml` allowance replaced them, a `-D warnings` clippy gate will fail; there is no runtime effect.
- **API break.** The `TreeHasher::compress_*` methods are removed, and `hash_blocks`/`hash_each` change signature. This looks intentional for 0.21.0 and should be in the release notes.