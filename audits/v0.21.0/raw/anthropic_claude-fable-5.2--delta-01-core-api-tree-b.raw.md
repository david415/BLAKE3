# Delta audit: `delta-01-core-api-tree-b` (v0.20.0 → `db6038ea`)

**Result: one confirmed defect (target-conditional build break) and one test-only defect.** I found no memory-safety, domain-flag, counter, or key-dependence defect in the code visible in this partition. This is from reading the diff only; nothing was compiled or run, and line numbers are counted from the hunk headers.

## Finding 1 — `sysctlbyname` is gated more narrowly than its only caller (Medium)

**Location:** `src/os.rs:34` (block gate) and `src/os.rs:46-47` (item gate); caller at `src/platform.rs:1131-1140`.

**Quotes:**

```rust
// src/os.rs:34
#[cfg(any(target_os = "linux", target_os = "macos"))]
...
unsafe extern "C" {
    ...
    // src/os.rs:46
    #[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
    pub(crate) fn sysctlbyname(
```

```rust
// src/platform.rs:1131
#[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
fn sme2_reported() -> bool {
    ...
    unsafe { crate::os::sysctlbyname(c"hw.optional.arm.FEAT_SME2".as_ptr(), ...
```

**Trigger:** build for any AArch64 Apple target whose `target_os` is not `macos`, for example `aarch64-apple-ios`, `-ios-sim`, `-tvos`, `-watchos`, `-visionos`. The caller is compiled (vendor is Apple) but the enclosing extern block is not (OS is neither Linux nor macOS). The result is `E0425: cannot find function sysctlbyname in module crate::os`.

**Why it is a regression:** in v0.20.0 the declaration was a function-local `#[link(name = "c")] unsafe extern "C"` block under the same vendor-based gate as the function, so the two could not diverge.

**Related:** the same delta widens `high_bits`/`set_high_bits` to `target_vendor = "apple"` (`platform.rs:186`, `:194`), so vendor-based gating is clearly intended elsewhere. The `mmap`, `munmap`, `pthread_*`, `PthreadKey` and `AtomicPthreadKey` items in `os.rs` (lines 25-32, 55-65, 68-76) are also gated on macOS only. Any out-of-partition consumer gated on `target_vendor = "apple"` would break the same way.

**Severity rationale:** the failure is at compile time and fail-closed; there is no runtime or cryptographic impact. I could not see `lib.rs`, so I cannot confirm these targets are in the support matrix. If they are rejected earlier, downgrade to Low.

**Fix:** gate the `os.rs` extern blocks and pthread types on `any(target_os = "linux", target_vendor = "apple")`. Alternatively, narrow `sme2_reported` and the other Apple consumers to `target_os = "macos"` and add an explicit `compile_error!` for other Apple targets. Add a `cargo check --target aarch64-apple-ios` CI job.

## Finding 2 — new x86 feature-cache test depends on test order and mutates the shared dispatch word (Low, test-only)

**Location:** `src/platform.rs:1347-1361`, specifically `:1352`, `:1354`, `:1355`.

**Quotes:**

```rust
super::seed_high_bits_for_test(0x0200);
assert_eq!(super::x86_features(), fresh);
assert_eq!((super::high_bits_for_test() >> 8) as u8, fresh);
assert!(!super::is_initialized(), "feature query must not set low platform byte");
```

**Trigger:** run the unit tests in one process (plain `cargo test`).

- **Order dependence (`:1355`):** `DETECTED` is process-global. The sibling test `test_a_recorded_platform_keeps_the_words_other_bits` calls `crate::initialize()`, and `not_initialized()` auto-initializes under `cfg(test)`. If any other test runs first, `!is_initialized()` fails.
- **Host dependence (`:1354`):** `x86_features()` uses `fetch_or`, so the seeded `0x02` bit stays in the high byte. The equality with `fresh` holds only if the host's feature mask already has that bit set.
- **Shared-state mutation (`:1352`):** the seed writes into the same byte that concurrently running tests now read for kernel dispatch. If `0x02` is a kernel-licensing bit, it becomes visible to other threads once `READ` is set.

The second and third points depend on `x86_bits` values and the seed helper's body, which are outside this partition. The first does not.

**Fix:** run this test in an isolated process, or test the logic on a pure helper that takes and returns the word (as `with_platform` does). Assert `high & fresh == fresh` rather than equality, and restore the word afterwards.

## Reviewed with no defect found

- **`Platform::from_code` / `detect` (`platform.rs:272-311`):** replaces the `transmute` with a total match. Invalid or zero codes now reach `not_initialized()` instead of undefined behaviour.
- **x86 feature cache in the `DETECTED` high byte (`platform.rs:854-863`):** `fetch_or` cannot clear the low platform byte. The `READ`-bit check is equivalent to the old `!= 0` test in production, where nothing else writes the high byte on x86-64. If the out-of-partition `record` does a non-atomic load/store, a concurrent `fetch_or` can be lost, but that only causes a CPUID re-read.
- **`xof_many` SME2 turn hoist (`platform.rs:678-708`):** dispatch decisions match the old code, and the added `out.len() >= 16 * BLOCK_LEN` guard preserves the old second-take condition. The turn is now held across the NEON tail rather than released; this is only a throughput matter unless `xof_many_zero_on` or the tail takes the turn again, which I could not see.
- **`reduce_held_parents` / `HeldParents::get` (`output_common.rs:79-122`):** parent indexing, per-hasher key, `flags | PARENT`, counter 0 and length 64 are correct. After four swaps the final CVs are in the original `level` buffer, which is what is passed to `commit_held_groups`.
- **`finalize_staged_plain_by_blocks` (`output_common.rs:127-143`):** bounds are fine. It hard-codes `crate::IV` and flags `0` (`:138`) with no check that the hasher is unkeyed, so correctness rests on callers outside this partition. An assertion on the hasher's domain would turn that into a checked invariant.
- **`compress_x86_scalar_le32_state` refactor (`platform.rs:437-526`):** same state initialisation, seven rounds and feed-forward as before.
- **`tree::wide` assertion `2..=degree` (`tree.rs:71`):** sound for `degree >= 2`. It would reject every `Some(n)` from a degree-1 `Kernels` implementation, so confirm none exists (the scalar RISC-V and Cortex-M tiers are the ones to check).
- **Remaining `os.rs` ABI:** `PollFd`, `POLLOUT`, `nfds_t`, `pthread_key_t` and `off_t` widths match Linux and macOS.
- **Other changes:** removal of `#[non_exhaustive]` on a `pub(crate)` enum, the `pair.rs` `pad_block` return, the `as u8` truncations and the typed shift literals are all behaviour-neutral.