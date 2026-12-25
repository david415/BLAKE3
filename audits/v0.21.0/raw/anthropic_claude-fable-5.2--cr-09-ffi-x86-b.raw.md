# Audit of partition `cr-09-ffi-x86-b` (BLAKE3-Servil v0.21.0, `db6038ea`)

**No confirmed Critical, High or Medium defects in this partition.** I found four Low items where soundness or digest correctness rests on a precondition the file itself does not enforce. Each is conditional on code outside this partition, and I say so per item.

This is a source review only: nothing was compiled or run. Line numbers are counted from the listing as supplied and may be off by a line or two.

## Findings

### L-1: SSE4.1 kernel is the catch-all for every non-AVX `Platform`

- **Severity:** Low (would be High if a sub-SSE4.1 `Platform` value can reach it; not confirmable from here).
- **Location:** `src/ffi_chunk_root.rs:140-143` and `:158-161`, `call`. Reachable from the safe functions `chunk_root`, `chunk_root_blocks` and `block_root`.
- **Failure scenario:** if `Platform` has any variant below SSE4.1 (upstream BLAKE3 has `Portable` and `SSE2`), a safe call such as `chunk_root(Platform::Portable, …)` executes the SSE4.1 kernel on a CPU without it and raises #UD. The partition's own code implies such variants exist: `lanes` has `_ => 0`, tests treat `Platform::sse41()` as an `Option`, and tests gate on `sse41_detected()`.
- **Evidence:**
  ```rust
  } else {
      crate::ran_kernel(ffi::blake3_servil_sse41_chunk_root as *const ());
      ffi::blake3_servil_sse41_chunk_root(prefix.as_ptr().cast(), key.as_ptr(), last.as_ptr(), packed, out.as_mut_ptr().cast());
  }
  ```
  The safety comment claims "`platform` verified SSE4.1 / AVX2 / AVX-512F+VL", but nothing in `call` checks it. By contrast, `try_hash_chunks_with_partial` names every variant and ends in `unreachable!`.
- **Fix:** match exhaustively (`Platform::SSE41 => …, Platform::AVX2 => …, Platform::AVX512 => …, _ => unreachable!()`), or take a proof type that only SSE4.1-or-better detection can construct.

### L-2: `slot` is never validated before the unsafe prefix-kernel call

- **Severity:** Low (hardening; reachability depends on `many::hash_many_on` and on whether `pair::hash_many_blocks` rejects bad block counts).
- **Location:** `src/ffi_output.rs:307`, `multi_block_short_last`; `:267-281`, `multi_block_short_last_tile`.
- **Failure scenario:** the documented precondition "`slot` = 2..=16 blocks" exists only in a doc comment. Three cases break it:
  - **`slot < 64`:** in a release build without overflow checks, `slot - BLOCK_LEN` wraps. For `slot == 0`, `prefix_blocks` becomes 2^58 − 1 and is passed with pointers into an empty slice to the unsafe call. The slice indexing that would panic (`last_block`) runs only after that call.
  - **`slot == 64` or `slot % 64 != 0`:** a zero or misaligned prefix reaches the kernel.
  - **`slot > 1024`:** more than 15 prefix blocks are compressed as one chunk. The SIMD digests are then not BLAKE3, while the 1–3 serial tail items (`hash_serial_on`) are, so results differ within one batch.
- **Evidence:**
  ```rust
  let prefix_len = slot - BLOCK_LEN;
  let prefix_blocks = prefix_len / BLOCK_LEN;
  …
  // Sound: every pointer in `ptrs` reaches `prefix_blocks` whole blocks inside its slot in `messages`, …
  unsafe { crate::pair::hash_many_blocks(platform, &ptrs, prefix_blocks, key, 0, false, flags, CHUNK_START, 0, …) }
  ```
  The only assert in the entry function is `assert!(last_len > 0 && last_len < BLOCK_LEN, "short final block")`.
- **Fix:** add `assert!(slot % BLOCK_LEN == 0 && (2 * BLOCK_LEN..=crate::CHUNK_LEN).contains(&slot));` at the top of `multi_block_short_last` and repeat it in the tile, which owns the `unsafe` block.

### L-3: `hash_many_keyed_one_block` forwards an unchecked `len: u8` as the block length

- **Severity:** Low (wrong digest only; the kernel still reads exactly 64 bytes).
- **Location:** `src/ffi_output.rs:185-206`, `hash_many_keyed_one_block`.
- **Failure scenario:** a call with `len` in 65..=255 compresses with a block length above 64, producing digests that correspond to no BLAKE3 message. This holds unless `Input::new` (not in this partition) rejects it. The caller's serial path for the 0–3 leftover keys may disagree with the grouped ones.
- **Evidence:** `let make = |j: usize| packed(block, &cvs[j], len, crate::KEYED_HASH);` has no bound check. `packed`'s doc says "The caller checks `len <= BLOCK_LEN` for the batch". The sibling `one_block_groups` does check: `assert!(len <= BLOCK_LEN, …)`.
- **Fix:** `assert!(usize::from(len) <= BLOCK_LEN);`, and in debug builds also assert `block[len..]` is zero, as `block_root` does.

### L-4: `finalize_each` resets per 128-entry window and trusts `which.len() == out.len()`

- **Severity:** Low (conditional on the public `each::finalize_each` contract, which is outside this partition).
- **Location:** `src/ffi_output.rs:566` and `:635-637`, `finalize_each`.
- **Failure scenario (duplicates):** with `which = [0, 1, …, 127, 0]`, window 0 finalizes hasher 0 and resets it. Window 1 then writes the empty-message digest for the second occurrence into `out[128]`. A duplicate inside one window gets the real digest twice, so the result depends on where the duplicate falls relative to the 128 boundary.
- **Failure scenario (lengths):** `zip` truncates silently. With `which.len() == 200` and `out.len() == 128`, hashers 128..200 are neither finalized nor reset, and nothing panics.
- **Evidence:**
  ```rust
  for (w_chunk, o_chunk) in which.chunks(FINALIZE_BATCH).zip(out.chunks_mut(FINALIZE_BATCH)) {
      …
      for &i in w_chunk { hashers[i].reset(); }
  }
  ```
- **Fix:** `assert_eq!(which.len(), out.len())` on entry. Either reset after all windows are done or document and debug-assert that indices are distinct.

## Invariants verified (no defect)

**`ffi_avx512_32.rs`**
- Const assertion pins `N` to 64..=1024 in whole blocks.
- Exactly 32 (or 16) inputs and at least `32*OUT_LEN` (or `16*OUT_LEN`) output bytes are asserted before the call.
- `&[&[u8; N]]` to `*const *const u8` is layout-correct (thin pointers).
- The packed word `flags | start<<8 | end<<16 | 64<<24` matches the raw-ABI tests.
- Tests cover the 32-bit low-word carry (`u32::MAX-15`), `1<<32`, u64 wrap (`u64::MAX-15`), all 16 block counts, canaries and overlapping output.

**`ffi_chunk_root.rs`**
- Empty, partial, exact-64 and 1024-byte inputs route correctly: empty goes to the padded path with `last_len == 0`, and whole blocks keep at most 15 prefix blocks, which `call` asserts.
- `pad_block` never reads outside `src`. Even with `n > 64` in release it only reads the first 64 bytes.
- `load_under_16` is correct for every `n` in 1..=15, including the `n == 8` guard against a 64-bit shift. `_mm_set_epi64x(high, low)` has the right operand order.
- `packed` cannot carry between fields, because `last_len <= 64` is asserted and `prefix.len() < 16`.
- The `root32` fast path is chosen on length only. No branch depends on key bytes.
- `out.assume_init()` follows a full 32-byte kernel write.

**`ffi_partial.rs`**
- `Params<W>` offsets and alignment match the compile-time assertions for W = 4, 8 and 16.
- `rotation(2)` and `rotation(1)` are the correct pshufb masks for rotate-right by 16 and 8 bits.
- Lane counters are `counter + j`, split into low and high words, so the 2^32 carry is handled; wrap occurs only in discarded lanes.
- `CHUNK_START` is on block 0 and `CHUNK_END` on block 15 for whole lanes. The partial lane gets `CHUNK_END` and `last_len` at index `div_ceil(64) - 1`, which is correct for 1-byte, exact-64 and 961..1023-byte partials.
- Whole-lane CVs come from `h` and the partial lane from `snap`.
- The assert `1 <= n < W`, `1 <= partial < 1024`, `out >= (n+1)*32` precedes the call. Every `spare_lane_for` arm yields `whole < W`.
- Dispatch is by platform and length only.

**`ffi_output.rs`**
- `Params8` layout is asserted (384 bytes; offsets 64, 320, 352).
- `packed`, `final_block` and `item_last` set the correct domain flags.
- `for_each_output_group` yields only (width, width), (4..=8, 8) and (9..=15, 16) groups; an 8-lane group on AVX-512 is valid.
- Padded lanes repeat the last real descriptor. Scratch buffers prevent writes past `out[..count]`.
- `hash_group` asserts `out.len() == W`.
- `prefix_padded_count` never exceeds `TILE` for the counts the tiles accept.
- Plain 1024-byte roots use IV, flags 0, counter 0 without increment, `CHUNK_START` first and `CHUNK_END|ROOT` last.
- Per-lane keys are loaded without comparing or grouping by key value in `hash_independent_one_block`, `hash_many_keyed_one_block`, `held_groups_in` and `finalize_each`.
- No shared mutable state, atomics or TLS in non-test code paths visible here.

## Not verifiable from this partition

These files' soundness comments depend on the following, which another partition must check:

- **Generated assembly:** `blake3_servil_avx512_{k32,p32,p16}`, `*_chunk_root`, `*_root32`, `partial_*`, `output8` and `output16`. This covers the read-before-write ordering that the overlapping-output tests rely on, and whether `root32` reads only 32 bytes.
- **`output_common::Input`:** it must be `repr(C)` with the field layout `output16` expects, and `Input::new` should validate `len`.
- **`Platform`:** construction must be possible only via detection, and the variant set matters for L-1.
- **`Blocks::split_last_block` and `Item::last_block_padded`:** for zero-length inputs they must return a readable, zeroed 64-byte block, not a dangling one.
- **Hasher stage zero-padding:** `block_root` checks it only with `debug_assert!`, so a violation in release yields a silent wrong digest.
- **`pair::hash_many_blocks` and `hash_many_rounded`:** argument validation (relevant to L-2) and output sizing.
- **`ffi_avx512_32_guard_tests.rs`:** it is `include!`d but was not supplied.
- **Module gating:** the `cfg` that restricts these `sysv64` modules to x86-64 ELF targets (Windows MSVC/GNU exclusion) lives in `lib.rs`.