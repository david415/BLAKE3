# Audit result for `cr-13-ffi-packed` (`src/ffi_packed.rs` @ `db6038ea`)

**No confirmed defects in this partition.**

This covers only the Rust dispatch and FFI glue in `src/ffi_packed.rs`. The assembly kernels it calls (`blake3_servil_*`) are not in the partition, so memory safety and digest correctness hold only if those kernels meet the contracts listed at the end. I did not compile or run anything; the conclusions come from tracing every dispatch path by hand.

## Invariants verified

**1. Bounds of every kernel call**

- **Entry checks.** `hash_packed_groups` and `hash_packed_tweak_groups` assert `len ∈ {16,32,64}`, `input.len() == len.checked_mul(outputs.len())`, and (tweak) `counters.len() == outputs.len()` before any `unsafe`.
- **Full groups.** Every full-group call passes `groups = rem / W > 0` and pointers obtained by bounds-checked slicing (`input[start * len..]`, `outputs[start..]`, `counters[start..]`). No pointer is passed for an empty batch; `total == 0` reaches no kernel.
- **Overlapping tails.** `run_neon(outputs, total - 11, 1)`, `run16(.., total - 16, 1)`, `run32(.., total - 32, 1)` and `run8(.., total - 8, 1)` are all guarded by `done > 0`. I checked that `done > 0` implies `total ≥ W` in each ladder:
  - SME2 contributes at least 16, NEON at least 11, x32 at least 32, x16 at least 16, x8 at least 8.
  - The one path that sets `done > 0` with a small `total` is `pad16` (`done == total` in `3..=15`). It leaves `rem == 0` for the AVX2 stage, so no overlap call follows.
  - The post-`p9` overlap has `pre_done ≥ 9`, so `outputs.len() - 8` cannot underflow.
- **`avx2_p9_groups`.** I enumerated residues: the remainder after `p9` is always `0`, `2..=7` (overlap-8), or a multiple of 8. A remainder of 1 is never stranded behind `p9`, and `9 * g9 ≤ n` always holds.
- **Padded tails.** `packed_tail` and `packed_tweak_tail` are reached only with `done == 0`, and assert `0 < rem < W` and an exact chunk count. `pad_in` and `pad_ctrs` are fully initialised (`[..rem]` copied, `[rem..]` zero-filled) before the call. `pad_out` is read only after a one-group call. Const asserts cover every instantiated `(N, OUT, W)`.
- **Unreachable arm.** `avx2_packed_kernel(64)` is `unreachable!`, but it is never evaluated because `allow_avx2 = len != BLOCK_LEN`.
- **h19 pre-pass.** After the SME2 `h19` pre-pass, `rem_in`, `rem_ctrs` and `rem_out` are re-based consistently, and every closure indexes the re-based slices.

**2. BLAKE3 conformance**

- **Flags.** Single-block messages use `flags | CHUNK_START | CHUNK_END | ROOT`, which is correct for one-block root chunks of 64 bytes or fewer in plain, keyed and derive modes.
- **Truncation.** `PACKED_TRUNC16_BIT` (0x100) is set exactly when `OUT == 16`, and never on the plain 32-byte path.
- **Scalar fallback.** `compress_one_at` zero-pads the block, passes the true `block_len` and counter, and `cv_prefix` emits the little-endian `h[0..8]` prefix. That equals the first 16 or 32 bytes of root output block `t`.
- **Counter segmentation.** `non_wrap_u32_len` returns `2^32 − low32(ctr)`, so each segment ends at a low word of `0xFFFF_FFFF` inclusive and no kernel call crosses the low-to-high carry.
- **XOF zero-block loop.** `xof_many_zero_on` recomputes `cur_ctr = start.wrapping_add(offset)` per segment, which handles 2^64 wrap. It finishes non-final segments with scalar `compress_xof` and returns only bytes actually written for the final segment.
- **Overlap determinism.** Overlapping tails recompute lanes with the same message, counter, key and flags, so the rewritten bytes are identical.

**3. Key independence**

All grouping, padding and lane selection depends only on `outputs.len()`, `len`, `platform`, `wide`, the SVL probe result and public counters. Nothing branches on key or message bytes. Padded lanes (zero message, counter 0) are discarded.

**4. FFI and runtime**

- The x86 imports use explicit `extern "sysv64"`, so Windows MSVC/GNU get the same ABI as the assembly.
- AArch64 uses `extern "C"`.
- SME2 results are accepted only when the kernel returns `svl == 16`; otherwise `done` is not advanced and NEON or scalar covers the same lanes.
- The file has no statics, atomics or TLS outside `#[cfg(test)]`, so there is no fork, teardown or ordering surface here.
- `std::thread_local!` is test-only, so there is no `no_std` leak.

## Kernel contracts to check in the assembly partitions

These cannot be confirmed from this file. Violating any of them would be High or Critical.

- **Truncation bit.** Kernels must strip bit 8 from `flags` before it reaches state word `v15`, and write exactly 16 bytes per lane when it is set. Otherwise `pad_out: [[u8; 16]; W]` and the caller's `[[u8; 16]]` overflow.
- **SME2 refusal.** SME2 kernels must write nothing when they return a value other than 16. The plain-kernel comment mentions only the `rdsvl` check, while the `h19` and `xof0` comments also mention `TPIDR2_EL0`. Confirm the plain and tweak kernels honour the ZA lazy-save rule too.
- **`xof0` counters.** `xof0` kernels must keep the high counter word fixed and add lane indices to the low word only.
- **Read/write extent.** Kernels must not read or write past `W * groups * len` and `W * groups * OUT` bytes. The guard-page test covers only the plain path, not the tweak or `xof0` kernels.
- **Endianness.** `target_arch = "aarch64"` also matches `aarch64_be`. The build must gate these kernels to little-endian, or the kernels must load bytes endian-neutrally.

## Considered and not reported

`pad_in` and `pad_out` stack scratch is not zeroised after use. It can hold message and digest bytes, but nothing in this file shows a wiping contract, so this is not a defect by the stated criteria.