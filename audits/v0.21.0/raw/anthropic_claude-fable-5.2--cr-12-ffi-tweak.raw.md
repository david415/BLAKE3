# Audit: `cr-12-ffi-tweak` — `src/ffi_tweak.rs` @ `db6038ea`

## Verdict

**No confirmed Critical, High or Medium defects in this partition.** I found no wrong-digest trigger, no memory-safety violation, no key-dependent control flow and no concurrency defect in the Rust dispatch logic.

Two Low-severity target-boundary issues are listed below. Both are conditional on targets I cannot confirm are supported from this partition alone.

The assembly kernels and `crate::ffi_packed` are not in this partition. Several soundness arguments here depend on them; those dependencies are listed after the findings as obligations, not as findings.

Line numbers are my own count of the pasted text and may be off by a few lines. Use the symbol name and quoted line as the authoritative anchor.

---

## Finding 1

- **Severity:** Low (build fails rather than miscompiles)
- **Location:** `src/ffi_tweak.rs` ≈ L883–911 (`MerkleBatchArgs` and its `const _` layout block); ≈ L913–940 (`MerklePathArgs`, same pattern)
- **Concrete failure scenario:** On an ILP32 flavour of a 64-bit ISA (`x86_64-unknown-linux-gnux32`, `arm64_32-apple-watchos`, `aarch64-unknown-linux-gnu_ilp32`), pointers are 4 bytes. `MerkleBatchArgs` becomes 6×4 + 4×8 = 56 bytes and the crate fails const-evaluation. The gate is `target_arch` only, so nothing routes these targets to the portable path. This assumes the module is compiled on those targets; a crate-level gate elsewhere could already exclude them.
- **Primary-source evidence:**
  ```rust
  #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
  #[repr(C)]
  struct MerkleBatchArgs {
      records: *const u8,
  ```
  ```rust
  assert!(core::mem::size_of::<MerkleBatchArgs>() == 80);
  assert!(core::mem::offset_of!(MerkleBatchArgs, indices) == 8);
  ```
- **Recommended fix:** Add `target_pointer_width = "64"` to every SIMD/FFI `cfg` in this file (struct definitions, `ffi_x86`/`ffi_sme2`/`ffi_neon`, and the dispatch blocks) so ILP32 targets use the portable fallback. Alternatively, reject those targets explicitly in `build.rs` with a clear message. Keep the layout assertions.

## Finding 2

- **Severity:** Low (conditional on a small-stack non-ARM target)
- **Location:** `src/ffi_tweak.rs` ≈ L130–150 (`compress_tiled_range`), ≈ L167–174 (`CHUNK32`/`CHUNK64` in `compress_counter_range_on`)
- **Concrete failure scenario:** The reduced tile size is selected only for `target_arch = "arm"`. Every other target, including bare-metal RISC-V and wasm, gets `CHUNK32 = 256` and `CHUNK64 = 128`. A call to `compress_counter_range` with a 32-byte input then puts `[[u8; 32]; 256]` (8192 B) plus `[u64; 256]` (2048 B), about 10 KiB, in one frame before entering `compress_many_at_on`. The 64-byte case is about 9 KiB. On an MCU or RTOS task with a few-KiB stack and no guard page, this silently overwrites adjacent memory.
- **Primary-source evidence:**
  ```rust
  #[cfg(target_arch = "arm")]
  const CHUNK32: usize = 16;
  #[cfg(not(target_arch = "arm"))]
  const CHUNK32: usize = 256;
  ```
  ```rust
  let tile = [block; CHUNK];
  let mut ctrs = [0u64; CHUNK];
  ```
- **Recommended fix:** Choose the tile size by capability rather than by `arm`. For example, use 16 unless `target_arch` is `x86_64` or `aarch64` (or key it on `target_os = "none"` / pointer width). Document the worst-case frame size.

---

## Cross-partition obligations (not findings)

These must hold in `ffi_packed` or the assembly for this file to be sound. Wherever I could determine the failure mode, it is a panic or a test-visible wrong digest, not memory corruption.

1. **Tail closures must receive the whole slice.** `chain16_tail` and `x86_tweak_chain16_strided_tail` are handed the full `init`/`base_counters`/`seg_in` and the segment-start counter. `run_packed_x86` and `run_packed_aarch64` must therefore call a tail closure only with the entire output slice, i.e. when nothing has been processed yet. If violated, `pad_in[..rem].write_copy_of_slice(init)` panics on length mismatch before the kernel runs.
2. **Group closures must receive the full slice and an absolute start.** `call_c16`, `call_strided` and the NEON closure index `init[start..]` and `base_counters[start..]` with the same `start` as `out[start..]`. The SME2 closure in `compress_chains_16_on` (`|out, g|`) assumes offset 0.
3. **`non_wrap_u32_len` must return a value in `1..=remaining`.** Otherwise `for_non_wrap_u32_segments` loops forever or slices out of bounds (panic).
4. **`X86_PACKED_PAD_MIN` must be at least 1.** `X86_PACKED_OVERLAP_MIN` should be at least 1 too; zero would only cause a redundant recompute. `avx2_p9_groups(n) * 9` must not exceed `n`.
5. **Kernel behaviour the Rust side relies on:**
   - Unaligned loads and stores for all byte buffers.
   - Only the low 32 bits of `u32` arguments are read.
   - `chain16` kernels carry the full 64-bit counter per step. Unlike the strided path, the Rust side does no pre-check here.
   - The Merkle kernels tolerate `leaf_counters == NULL`.
   - SME2 kernels write nothing and return a value other than 16 when they decline.
   - One group writes exactly `W × OUT` bytes, with 16-byte output selected by `PACKED_TRUNC16_BIT`.

## Invariants verified

**Spec and counter semantics**
- Every kernel path sets `flags | CHUNK_START | CHUNK_END | ROOT`. The scalar path's output fold `s[i] ^ s[i+8]` with `block_len = 32` matches the first 16 bytes of root output.
- Sequential kernels (`range0`, `range16`, `seq32`) only run inside segments from `for_non_wrap_u32_segments`. Overlap tails stay inside the same segment (`seg_len ≥ 8` on x86, `≥ 11` on AArch64 whenever `done > 0`) and rewrite identical values.
- Strided chains: the test `lo + (steps-1) ≤ u32::MAX` plus `max_lanes = budget/stride + 1` is exact, so no real lane carries into the high word on any step. Any two-group call implies `W × stride < 2^32`. `steps ≥ 2^24` and wrapping lanes go to the scalar path. Padded lanes may wrap, but their output is discarded.
- `flags_steps_stride` fields (bits 0–7, 8–31, 32–63) do not overlap. `steps == 0` returns before any kernel call.
- `merkle_batch_no_u32_wrap` is a sufficient bound: `base_lo + (h-1)·stride + (idx>>1)` dominates every per-level counter. It rejects `level_stride > u32::MAX` and checked-mul overflow.
- Left/right pairing (`idx & 1`), shift-then-add counter order and `level_base` stepping are identical in the generic, x86-scalar and test-reference walkers.

**Key independence**
- All grouping, segmentation and lane-selection decisions depend only on lengths, counters, stride, steps, height, indices and platform. Nothing branches on `key` or on message bytes.

**Memory safety**
- Every pointer passed to FFI comes from a non-empty, bounds-checked sub-slice covering `W × g` lanes.
- In `compress_merkle_paths_on`, `needed = (n-1)·record_stride + height + 1` is computed with checked arithmetic and covers both the SIMD reads and the scalar loop. `stride_bytes` cannot overflow when `n ≥ 8`.
- `&`/`&mut` separation of `init` and `out` makes overlap recomputation idempotent.
- `MaybeUninit` pads are fully initialised before the call. `assume_init_ref` is reached only after a one-group call that, per the kernel contract, writes all `W` lanes.
- No parent `&mut` is used between `as_mut_ptr()` and the FFI call.
- x86 kernels are declared `extern "sysv64"`, which is correct for Windows MSVC and GNU.

**Concurrency**
- The file has no shared mutable state, atomics, TLS or blocking of its own.
- `run_merkle_groups` and the segment loops make strict progress and terminate.