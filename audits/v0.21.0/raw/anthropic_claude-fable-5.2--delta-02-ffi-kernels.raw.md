# Delta audit: `delta-02-ffi-kernels` (v0.20.0 → `db6038ea`)

**No confirmed defects in this delta partition.**

This verdict covers only the Rust shown in the diff. The assembly kernels and several helpers this delta newly depends on are outside the partition, so their correctness is not established here (see "Not verifiable from this partition"). Nothing was compiled or run.

## What I checked and found consistent

**`src/ffi_avx512.rs` — `xof_many` 32-block fast path**
- `groups`, `done` and the pointer handed to the kernel cover exactly `out[..groups*2048]`.
- The remaining slice is under 32 blocks, so the existing loop's "1 to 32 blocks" assert still holds.
- The counter advances with `wrapping_add(groups*32)`, matching the test reference at `u64::MAX - 5`.

**`src/ffi_chunk_root.rs`**
- `pad_block` now returns a shared view tied to the `&'a mut` destination borrow; the destination stays mutably loaned for `'a`, so there is no aliasing hazard.
- The `root32` path (`prefix.is_empty() && last_len == 32`) is reached only with a zero-padded or 32-byte-only block. The declared signature matches the call (`input, key, null, flags, out`).
- The new `Platform::AVX2` arm calls AVX2 kernels only when that platform was selected.

**`src/ffi_cortex_m.rs`**
- `mve_quad_indices`, `load_mve_lanes` and `store_mve_lanes` reproduce the removed loops exactly: same indices, same 3-lane duplicate of lane 2, same word counts.
- The new `assert!(in_words * 4 <= len)` now enforces what the old safety comment only claimed.

**`src/ffi_neon_hybrid.rs`**
- Every `kentry!`/`qentry!` pairs a kernel with its own `_end` label; I checked all six tables entry by entry.
- All plan indices stay in bounds, including `OTHER_CHUNK_KERNELS` (length 6, plans ≤ 5) and `PARTIAL_KERNELS[whole - lead]` (2..=9).
- `partial_pays_for` is the same predicate as the old `partial_pays`.
- The hand-traced `PLAIN` expectation for 6 chunks / 12 values (`kn6, pn6, pn2, k1, k1, k1`) matches the code.
- The `b1`/`b1_32` fast path triggers only for `UNROLLED`, one block, counter 0, and exactly `CHUNK_START` / `CHUNK_END|ROOT`. Key and output cannot alias (`&CVWords` vs `&mut [u8; 32]`).
- The `sha3_detected` cache sets "asked" and "yes" in one `set_high_bits` call; a race only causes a repeat of an idempotent probe.

**`src/ffi_output.rs` and `src/ffi_output_aarch64.rs`**
- The new independent-key batch functions keep per-lane keys, lengths and flags aligned.
- Spare lanes repeat the last live lane and their outputs are discarded.
- Messages over 64 bytes hit a release-mode `assert!`.
- The two branches of `finish_last_blocks_simd` compute identical `lens` and `item_flags`.

**`src/ffi_partial.rs`**
- `wrapping_add` on dummy-lane counters removes a spurious debug-build overflow panic for valid inputs near `u64::MAX`.
- Live lanes are guarded by a `debug_assert!`; release behaviour is unchanged.

**`src/ffi_sme2.rs`**
- Only relocation of extern declarations to `crate::os` and lint-attribute removal.

## Not verifiable from this partition

These are the places where a real defect could still exist; each needs the other partition's source.

1. **New assembly symbols.** Their flag handling, callee-saved registers, read bounds and the `len_flags` packing are unseen: `blake3_servil_xof_many32_avx512`, `*_root32` (SSE4.1/AVX2/AVX-512), `blake3_servil_avx2_chunk_root`, `blake3_servil_hybrid_b1`, `blake3_servil_hybrid_b1_32`.
   - In particular, `b1`, `b1_32` and `root32` receive only the base `flags`. They must OR in `CHUNK_START|CHUNK_END|ROOT` themselves.
   - The seven new end labels (`kn2`, `kn6`, `kn8`, `pn2`, `pn4`, `pn5`, `pn6`) must be emitted by the generator or the link fails.
2. **`platform::high_bits` / `set_high_bits`.** `SHA3_YES = 1<<10` and `SHA3_ASKED = 1<<11` must not overlap bits used by `ask_cores` or the platform cache, and `set_high_bits` must be an atomic OR.
3. **`throughput::Blocks::split_last_block` and `Item::last_block_padded`.** For an empty input these must still return a readable, zeroed 64-byte block. `chunk_root_blocks`, `hash_chunk_blocks` and the `ZERO_PADDED` branch pass that pointer straight to kernels.
4. **`output_common::reduce_held_parents`.** It must finish the serial tail from the closure's returned count, swap levels and commit, as the removed inline loops did.
5. **`packed()` in `ffi_output.rs`.** The x86 batch functions rely on it adding `CHUNK_START|CHUNK_END|ROOT`; the AArch64 versions add those flags explicitly.
6. **`crate::os` link attributes.** The musl static and glibc `pthread` attributes must have been carried over intact.

## Non-defect notes

- **`ffi_partial.rs`, doc on `hash_chunks_with_partial`:** it still says "Kept safe (using a non-generic function pointer `run` …)", but the function is now `unsafe` and takes `kernel`. Documentation only.
- **`hash_many_keyed_one_block` (both architectures):** the doc does not state that `block` must be zero past `len`, although the kernels consume the full 64-byte block. Worth documenting or adding a `debug_assert!`.
- **`ffi_avx512.rs`:** the new path and its dispatch assertion are `#[cfg(unix)]`, so on non-unix x86-64 the new test exercises only the old loop.