# Audit result: partition `cr-09-ffi-x86-a` (`ffi_sse41.rs`, `ffi_avx2.rs`, `ffi_avx512.rs`)

**No confirmed defects in this partition.**

I traced every `unsafe` call, slice split, counter computation and dispatch branch in the three files and found nothing concretely exploitable or digest-breaking. This verdict covers the Rust wrappers only: the assembly kernels and the helpers they call are not in the partition, and I list those limits at the end.

## Invariants verified

### Memory safety and FFI

- **Output bounds in all three `hash_many` wrappers.** `assert!(inputs.len() <= out.len() / OUT_LEN);` runs before any kernel call or bookkeeping. Dividing instead of multiplying avoids overflow in `inputs.len() * OUT_LEN`. It is a real `assert!`, not a `debug_assert!`.
- **The wide paths cannot write past `out` or stop early.**
  - `inputs.chunks_exact(32).zip(out.chunks_exact_mut(32 * OUT_LEN))` cannot silently truncate. The assert gives `out.len() >= 32 * inputs.len()`, so `out.len() / 1024 >= inputs.len() / 32`.
  - The same argument holds for the 16-input parent path with 512-byte output groups.
  - The tail slices `&inputs[done..]` and `&mut out[done * OUT_LEN..]` are in bounds and still satisfy the capacity relation.
- **Pointer casts.** `inputs.as_ptr() as *const *const u8` is layout-correct, since `&[u8; N]` is a thin pointer. The const assertion `N > 0 && N % BLOCK_LEN == 0` guarantees each pointer covers exactly `N / BLOCK_LEN` whole blocks.
- **Empty inputs.**
  - Empty `inputs` or `out` gives dangling but non-null pointers with `num_inputs == 0`.
  - On the wide AVX-512 paths, `if done == inputs.len() { return; }` skips the legacy kernel entirely when nothing remains.
  - Both `xof_many` functions make no kernel call for a zero-length `out`.
- **AVX2 `xof_many` tails.** The 8-lane kernel always writes 512 bytes, so the wrapper never points it at a shorter destination:
  - Full groups write `out[..groups * 512]`.
  - Tails of 2 to 7 blocks go to `let mut buf = [0u8; 8 * BLOCK_LEN];`, then `out.copy_from_slice(&buf[..out.len()])` with `out.len()` between 128 and 448.
  - A single block goes through `compress_xof` into a `[u8; 64]`.
- **AVX-512 `xof_many`.** `assert_eq!(0, out.len() % BLOCK_LEN)` is a hard assert. The 32-block kernel receives exactly `groups * 2048` bytes. The legacy kernel receives `part.len() / BLOCK_LEN` blocks, which `chunks_mut` bounds to 1..=32.
- **Aliasing and panics.** `cv`/`key` (shared), `block` (shared) and `out` (exclusive) are distinct Rust borrows, so they cannot overlap. All asserts fire before any FFI call, and no Rust panic can unwind through a foreign frame from these wrappers.
- **Signatures.** The `compress_in_place`, `compress_xof`, `hash_many` and `xof_many_avx512` declarations match the upstream BLAKE3 C prototypes in argument order and width. The seventh argument, `outblocks`, is correctly a stack argument under `sysv64`.

### Specification conformance (wrapper level)

- **Flags.** `flags`, `flags_start` and `flags_end` are forwarded unmodified on every path. `len_flags = u64::from(block_len) | (u64::from(flags) << 8)` has no overlap or truncation.
- **Counters.** All counter arithmetic uses `wrapping_add`.
  - The AVX-512 `hash_many` wide path uses `counter + group*32` only when `increment_counter.yes()`, and the tail uses `counter + done` under the same condition.
  - The parent path passes `counter` unchanged and is reachable only when `!increment_counter.yes()`.
  - AVX2 XOF advances by `groups * 8`; AVX-512 XOF by `groups * 32`, then `i * XOF_PROVED_BLOCKS`.
- **Dispatch predicate.** `flags & crate::PARENT != 0` parses as `(flags & PARENT) != 0` in Rust, unlike C. Non-parent single-block batches such as short roots correctly stay on the legacy kernel.

### Key independence

Every branch depends only on `N`, `inputs.len()`, `out.len()`, `increment_counter`, the public `flags` byte and CPU capability. `key`, `cv` and `block` are never read, compared or indexed in Rust.

### Concurrency

There is no shared mutable state, atomics or locking in these files.

## Not verifiable from this partition

A wrong digest or out-of-bounds access could still originate in the following, and they need their own partitions:

- **Assembly kernels.** I could not check the low-word carry inside a SIMD batch, flag application per block, whether the kernels zero-extend the `u8`/`bool` arguments, or their stack and red-zone behaviour under `extern "sysv64"` on Windows. The same goes for whether `blake3_servil_xof_many_avx2` writes exactly `groups * 512` bytes.
- **`crate::avx512_32::{hash32, hash16}`.** Their safety contract and ISA requirements beyond AVX-512F+VL are unseen.
- **`crate::platform::wide_avx512()`.** Its caching and atomics are unseen.
- **`crate::ran_kernel` / `ran_kernel_width`.** These are called unconditionally in production paths. If they are not compiled to no-ops outside `cfg(test)`, they would touch `RAN_ENTRIES` thread-local storage on every hash call, which matters for TLS teardown and `no_std`. Their definition should be checked.

## Observations that are not defects

- **Gating asymmetry.** `hash_many` gates its wide kernels on the runtime check `wide_avx512()`, but `xof_many` gates `blake3_servil_xof_many32_avx512` only on `#[cfg(unix)]`. This is sound only if that kernel needs nothing beyond AVX-512F+VL. The test asserts this dispatch unconditionally, so it appears intentional.
- **Stale doc comment.** `XOF_PROVED_BLOCKS` says "a longer output takes one call per 32 blocks and every call stays within what is proved". On unix, long outputs instead go through one `xof_many32` call with unbounded `groups`. Unlike the AVX2 call site, this one cites no proof.
- **Unrequested keystream on the stack.** The AVX2 tail path leaves up to six unrequested XOF blocks in `buf` without zeroizing. This is hardening only, and consistent with the rest of BLAKE3.
- **Test independence.** The `hash_many` tests use the project's own `Platform::SSE41.hash_many` as the oracle, so a flag or counter bug shared by both kernels would pass. Only the XOF test uses the independent `test_support::official` reference.
- **Vacuous passes.** All AVX-512 tests return early on hosts without AVX-512, so they prove nothing on such CI runners.