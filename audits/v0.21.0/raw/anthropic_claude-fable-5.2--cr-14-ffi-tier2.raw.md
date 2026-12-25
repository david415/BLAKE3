# Audit of partition `cr-14-ffi-tier2` (BLAKE3-Servil v0.21.0, commit `db6038ea`)

I found no digest-breaking, memory-unsafe, or key-dependent-timing defect in these three files. I am reporting two lower-severity findings, both conditional on things outside this partition (build flags and assembly sources). Nothing was compiled or run; this is a read of the provided sources only.

## Finding 1: Scalar Tier 2 body breaks the module's own `CCR.UNALIGN_TRP = 1` guarantee

- **Severity:** Medium (availability, fault on hardened Cortex-M targets), conditional on the build not using `+strict-align`.
- **Location:** `src/ffi_scalar_tier2.rs:71-74` (`hash_many`, output store) and `src/ffi_scalar_tier2.rs:13-15` (`compress_xof`), both included at `src/ffi_cortex_m.rs:564`.
- **Failure scenario:** The target is `thumbv8m.main-none-eabi[hf]` with `CCR.UNALIGN_TRP = 1`. `hash_many` is called with an `out: &mut [u8]` whose base address is not 4-byte aligned. On non-MVE builds this affects every input; on MVE builds it affects the 1–3 inputs left after the `hash4_mve` quads. The compiler may lower the 4-byte little-endian store into the byte slice to a single unaligned `str`, which raises a UsageFault (UNALIGNED). `compress_xof` has the same pattern writing into its `[u8; 64]` return slot (align 1, placement chosen by the caller).
- **Evidence:** The Cortex-M file states that this coalescing happens and guards against it everywhere else:
  - `ffi_cortex_m.rs:141-143`: "volatile byte stores prevent LLVM from coalescing into an unaligned `str` that faults under `CCR.UNALIGN_TRP = 1`."
  - `ffi_cortex_m.rs:510-512` (`xof_many` doc): "while preserving `CCR.UNALIGN_TRP = 1` safety on arbitrarily aligned `block` and `out`."

  The shared body it includes does the unguarded form:
  ```rust
  let dest = &mut out[idx * OUT_LEN..(idx + 1) * OUT_LEN];
  for (i, word) in cv.iter().enumerate() {
      dest[i * 4..i * 4 + 4].copy_from_slice(&word.to_le_bytes());
  }
  ```
  ```rust
  for (i, word) in out.iter().enumerate() {
      bytes[i * 4..i * 4 + 4].copy_from_slice(&word.to_le_bytes());
  }
  ```
  The MVE sibling `hash4_mve` writes the same `out` through `write_le_u32_unalign`, so the two paths of one `hash_many` call are inconsistent.
- **Not verified:** I could not see the build configuration or the callers. If the build forces `+strict-align`, or every caller passes a 4-byte-aligned `out`, this cannot fire.
- **Recommended fix:** On the Cortex-M include, route these stores through an alignment-safe writer (hoist `write_le_u32_unalign` out of the MVE cfg, or add a byte-store assembly helper mirroring `unpack16`). Alternatively, build this backend with `-C target-feature=+strict-align` and document that as the mechanism.

## Finding 2: `compress_merkle_paths_mve` calls the pruned `w4` kernel with stale non-zero words 4..7

- **Severity:** Low (documented precondition violated; I expect no wrong digest, but could not confirm it from this partition).
- **Location:** `src/ffi_cortex_m.rs:335` (`msg4` declared outside the quad loop), `:352-354` (leaf compress), `:371-375` (level writes), `:173-174` and `:182-184` (`compress4_short_mve_at` dispatch and its stated precondition).
- **Trigger:** `leaf_counters = Some(..)`, `height >= 1`, `out.len() >= 7`. The first quad's last Merkle level leaves sibling or current words in `msg4[4..8]`. The second quad's leaf step overwrites only `msg4[..4]`, then dispatches with `block_len = 16` to `blake3_servil_compress4_w4_mve`.
- **Evidence:**
  ```rust
  let mut msg4 = [[0u32; 4]; 16];          // once, outside `while`
  ...
  if let Some(lc) = leaf_counters {
      msg4[..4].copy_from_slice(&cur4);     // words 4..7 not cleared
      ...
      let cv4 = compress4_short_mve_at(&msg4, 16, c4, key, root_flags);
  ```
  ```rust
  msg4[4 + w][lane] = sib_w;   /* or */   msg4[4 + w][lane] = cur4[w][lane];
  ```
  against the callee's safety comment: "`msg4` is 64 readable 4-byte-aligned u32 words (256 B) with words past `block_len` zeroed by caller".
- **Impact:** This depends on `c/blake3_mve_thumbv8m.S`, which is not in this partition. If `w4` simply never loads words 4..15, the stale data is ignored and the result is the correct 16-byte-leaf compression. If the kernel or its proof relies on those words being zero in memory, every quad after the first produces wrong leaf hashes. The scalar path does not trust the caller here; it checks the trailing words at `:98-104`.
- **Recommended fix:** Clear `msg4[4..8]` before the leaf compress (or use a separate zeroed leaf buffer). Alternatively, weaken the documented precondition to "words past `block_len` are ignored" and make sure the proof covers that.

## Invariants verified (no defects found)

**Specification conformance**
- Every counter is split into low and high words from a full 64-bit value after a `wrapping_add`, so the 32-bit carry and the 2^64 wrap are correct per lane. This holds in `hash4_mve`, `xof_many`, `hash_many_rvv`, the scalar tail in `hash_many`, and the tweak, chain and Merkle helpers.
- `hash_many`, `hash4_mve` and `hash_many_rvv` apply `flags_start` only on block 0 and `flags_end` only on the last block, both when `N == 64`. The CV chains across blocks and the counter stays fixed per input.
- The one-block paths use `CHUNK_START | CHUNK_END | ROOT`, counter 0, and the true `block_len`. The partial last word is masked and higher words stay zero.
- `xof_many` only accepts whole blocks, re-seeds the CV rows on each iteration, advances the counter by `take`, and leaves at most one block for the scalar path.
- Padded-tail quads duplicate lane 2 and store only `take` lanes. The scalar hand-off in `hash_many_rvv` passes `counter + start`.
- The pruned-kernel thresholds match the words actually loaded: scalar 16/36/48 bytes map to 4/9/12 words, and MVE 16/32/48 bytes map to 4/8/12 words. The exception is Finding 2.

**Timing**
- No branch, index or lane choice depends on `key` or `cv`. Kernel-tier selection depends on the public `block_len`.
- The scalar trailing-zero check at `:98-104` is data-independent only for zero-padded callers. If any public API (for example `Compressor`) can pass an unpadded block with a short `block_len`, that check becomes a message-dependent branch. I could not check the callers.

**Memory safety**
- Every raw read and write sits inside a slice or array that was bounds-checked just before it.
- `aligned_block_words` only reinterprets the block when it is 4-byte aligned, on a target forced little-endian at compile time. The `MaybeUninit` scratch is only assumed initialised after `unpack16` runs, and its lifetime is tied to the returned reference.
- The buffers passed to the kernels have the sizes the comments claim: 128, 256 and 64 bytes for MVE, and 64-byte rows for RVV.
- The empty-input case (`len == 0`) in `hash_packed_tweak_mve` skips the load entirely.
- No panic can unwind across the FFI boundary; all asserts are on the Rust side.

**Concurrency and dispatch**
- `RVV_LANES` is a single atomic that defaults to 4, which is safe for any VLEN of at least 128. It is range- and power-of-two-checked on set and read once per call. An over-wide `vl` is rejected by the kernel and caught by `assert_eq!(ran, vl)`.
- There is no TLS, lock or fork-sensitive state in this partition.

**Trusted, not audited here**
- The assembly kernels and their proofs.
- `crate::ran_kernel`.
- Platform detection and `set_rvv_lanes` call sites.
- The `blake3_cortex_m_mve` cfg wiring.
- Bare-metal CPACR/MVE enablement.