**No confirmed defects in this delta partition.**

I reviewed the diff statically; nothing was compiled or run. Line numbers below are new-side positions computed from the hunk headers and may be off by a line or two.

## What changed and why each change holds

**1. Unified padded tails — `src/ffi_packed.rs:≈197–265` (`packed_tweak_tail`, `packed_tail`)**
- **Initialisation:** both scratch arrays are fully written before the FFI call. `pad_in[..rem].write_copy_of_slice(chunks)` plus `pad_in[rem..].fill(MaybeUninit::new([0; N]))` covers all `W` lanes, and `pad_ctrs` is handled the same way.
- **Lengths:** `assert!(tail.is_empty() && chunks.len() == rem)` is equivalent to the old `input.len() == rem * N`. The `counters.len() == rem` assert is kept, so `write_copy_of_slice` and `copy_from_slice` cannot hit a length mismatch.
- **Output read:** `pad_out.assume_init_ref()[..rem]` is read only after a one-group kernel call that writes `W * OUT` bytes. This is the same contract as the removed `copy_nonoverlapping` version.
- **Kernel/width pairing:** every call site in the file matches.
  - `neon_packed_kernel` and `neon_packed_tweak_kernel` pair with `W = 11`.
  - `avx512_packed_kernel` and `k16` pair with `W = 16`.
  - `avx2_packed_kernel` and `k8` pair with `W = 8`.
  - `k32` pairs with `W = 32`.
  - `N` is always bound by `match len`.
- **Closure order:** the arguments to `run_packed_x86` keep the old order (run32, pad32, run16, pad16, run8, pad8).
- **Relaxed bound:** the count assert changed from `PAD_MIN..W` to `rem > 0 && rem < W`. The old lower bound was a performance threshold, not a safety condition.

**2. New AVX2 p9 → overlapping 8-lane finish — `src/ffi_packed.rs:≈692–710`**
- Quote: `if rem >= X86_PACKED_OVERLAP_MIN && rem < 8 { let tail = outputs.len() - 8; … k8(input[tail * len..].as_ptr(), 1, …, outputs[tail..].as_mut_ptr().cast(), counters[tail..].as_ptr()); return outputs.len(); }`
- `pre_done = g9 * 9` with `g9 > 0` gives `outputs.len() >= 9`, so `tail` cannot underflow.
- The three slices index the un-resliced `input`, `counters` and `outputs` consistently, and each covers exactly 8 lanes.
- Recomputed lanes `[len-8, pre_done)` use the same key, flags, counter and message, so they produce identical bytes.
- The returned count is correct.
- I enumerated `avx2_p9_groups` for `n = 11, 12–15, 20, 21`: the remainder is always in `2..=7` or a multiple of 8, never 1.

**3. `xof_many_zero_on` — `≈805–826`, `≈851–855`**
- `non_wrap_u32_len` is a verbatim extraction of the old inline expression, including the 32-bit `usize` saturation.
- The `(32, x32)`, `(16, xof0)` loop keeps the order, the counter derivation (`cur_ctr.wrapping_add(done)`) and the output offset.
- Moving `ran_kernel` after `svl == 16` for SME2 changes only instrumentation.

**4. `compress_one_at` / `cv_prefix` — `≈515–535`**
- This is a pure extraction. The `OUT ∈ {16, 32}` const assert is still evaluated for every `compress_one_at::<OUT>` instantiation.

**5. Mechanical changes**
- The `PackedFn` / `PackedTweakFn` aliases have the same ABI strings and signatures as before.
- `Platform::X { .. }` → `Platform::X` is equivalent.
- The `pub(crate)` visibility bumps have no behavioural effect.

## Items to check outside this diff (not defects)

- **Eager kernel lookup — `≈716–718`.** `k32`, `k16` and `k8` are now resolved unconditionally, so the `unreachable!` arms fire for `len ∉ {16, 32, 64}` on every x86-64 call. Previously they fired only when a SIMD group was actually dispatched. This is safe only if `hash_packed_tweak_groups` asserts `len` before reaching here; the message text implies it does, but the assert is not in the hunk. Confirm that `compress_many_at_on::<N, _>` cannot arrive with another `N`.
- **Guard on the overlap block — `≈700`.** The reasoning in item 2 assumes the block sits inside `if g9 > 0` on a platform arm that guarantees AVX2. The brace structure and the comment suggest so, but the guard lines are not shown.
- **Relocated code and tests.** About 2,000 lines moved to `crate::ffi_tweak`: counter-range, seq32, chain16 and strided, Merkle walkers, their FFI declarations and five tests. Whether the wrap-boundary and scalar-fallback tests survived the move must be checked in that partition.
- **Test coverage of the new path.** I saw no test in this file that targets the p9 overlap finish. A forced-`Platform::avx2()` case with `n ∈ {11, 20, 29}` for `N ∈ {16, 32, 64}` and `OUT ∈ {16, 32}` would cover it.
- **Hardening.** `packed_tail` and `packed_tweak_tail` are safe functions that take an arbitrary kernel pointer and an independent `W`. The NEON versions used to pick the kernel internally. Making them `unsafe fn`, or deriving the kernel from `(N, W)` inside, would stop a future mismatched call from becoming an out-of-bounds access in safe code.