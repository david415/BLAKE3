# Audit: partition `cr-04-platform-trace-pair` (`platform.rs`, `trace.rs`, `pair.rs`, `output_common.rs`)

**Result:** no Critical or High defects confirmed in this partition. I found one Medium latent correctness hazard, one Medium startup crash on RISC-V Linux, and three Low issues.

Line numbers were counted by hand from the pasted text and may be off by a few lines (marked ≈); the symbol names are authoritative. Nothing was compiled or run. Finding 2 rests on Linux kernel behaviour recalled from memory, not on anything in the supplied files.

---

## Finding 1 — AVX-512 "wide" scalar route drops message words 8..15 without checking they are zero

- **Severity:** Medium (latent: no violating caller exists in this partition)
- **Location:** `src/platform.rs:≈540-546`, `Platform::compress_in_place_raw` (AVX512 arm); `src/platform.rs:≈491`, `compress_x86_scalar_le32_state`
- **Failure scenario:** On AMD family ≥ 0x1A (Zen 5, where `wide_avx512()` is true), any call to `compress_in_place` with `block_len <= 32` and a non-zero byte in `block[32..64]` returns a different CV than every other platform. It also differs from `compress_xof` on the same machine, which always goes to `avx512::compress_xof`. The only guard on the safe entry point is `block_len <= BLOCK_LEN`.
- **Reachability:** The in-partition callers are safe. `pair::parent` zero-pads via `pad_block`, and `reduce_held_parents` and `compress_blocks` pass `block_len = 64`. A caller elsewhere that treats `block_len` as a free tweak over a full 64-byte block (the `Compressor` single-block path and `ffi_tweak` are the ones to check) would produce a Zen-5-only wrong digest. I cannot confirm that from these files.
- **Evidence:**
  ```rust
  Platform::AVX512 => {
      if wide_avx512() && block_len <= 32 {
          Self::compress_in_place_x86_scalar_le32(cv, block, block_len, counter, flags);
  ```
  ```rust
  let m = [m8[0], m8[1], m8[2], m8[3], m8[4], m8[5], m8[6], m8[7], 0, 0, 0, 0, 0, 0, 0, 0];
  ```
  ```rust
  assert!(usize::from(block_len) <= BLOCK_LEN, "block_len <= BLOCK_LEN");
  ```
- **Recommended fix:** Make the precondition part of the routing: `wide_avx512() && block_len <= 32 && block[32..] == [0u8; 32]`. The tail is padding whose zero-ness follows from the public length, so this adds no secret-dependent branch. Alternatively, accept a "zero-padded block" newtype that only `pad_block` and the chunk state can construct. Add a differential test with a non-zero tail against `compress_xof`.

## Finding 2 — RISC-V Linux probe can SIGILL at `initialize()` when V is disabled for the process

- **Severity:** Medium (Tier-2 target; process is killed at startup instead of falling back)
- **Location:** `src/platform.rs:≈1192-1205`, `riscv_rvv_probe_uncached`; `≈1237-1246`, `riscv_rvv_reported` (Linux)
- **Failure scenario:** The host has V or Zve32x, but vector use is off for this process (`sysctl abi.riscv_v_default_allow=0`, or an inherited `prctl(PR_RISCV_V_SET_CONTROL, PR_RISCV_V_VSTATE_CTRL_OFF | …INHERIT)`). As I recall the kernel, `riscv_hwprobe` reports hardware capability and is not masked by that per-process control; only `AT_HWCAP`'s `V` bit is. The code trusts hwprobe and executes `csrr vlenb`. With `sstatus.VS = Off` and vector disallowed, the kernel's first-use handler refuses and delivers SIGILL. The comment's "fall back cleanly to the pure RV64I scalar backend" does not hold.
- **Evidence:**
  ```rust
  if ret == 0 && pair.key == RISCV_HWPROBE_KEY_IMA_EXT_0 {
      ...
      let has_zve32x = (pair.value & (RISCV_HWPROBE_IMA_V | RISCV_HWPROBE_EXT_ZVE32X)) != 0;
  ```
  ```rust
  // Sound: `riscv_rvv_reported()` confirmed `Zve32x` (or `V`), so `csrr vlenb` is legal.
  let vlenb = unsafe { crate::riscv::rvv_vlenb() };
  ```
- **Recommended fix:** Before `rvv_vlenb()`, require `prctl(PR_RISCV_V_GET_CONTROL) & PR_RISCV_V_VSTATE_CTRL_CUR_MASK == PR_RISCV_V_VSTATE_CTRL_ON`. Treat an error return (pre-6.5 kernels) as "no vector" unless `AT_HWCAP` has `V`. Confirm the hwprobe masking behaviour against the kernel versions you support before shipping the fix.

## Finding 3 — `pair::parent` uses non-wrapping `chunk_counter + 1`

- **Severity:** Low
- **Location:** `src/pair.rs:≈63`, `parent`
- **Failure scenario:** With `chunk_counter == u64::MAX`, a debug build (or any build with `overflow-checks = on`) panics; a release build wraps to 0. Every other counter step in the partition uses `wrapping_add`, and lane 1 of the paired assembly call derives its counter independently, so the first `paired` blocks and the last block of the partial chunk can be handled inconsistently across build profiles. This is only reachable if a caller can supply an arbitrary starting counter (a hazmat/subtree-style entry); ordinary hashing never gets there.
- **Evidence:**
  ```rust
  platform.compress_in_place(&mut cv, block, u8::try_from(last.len()).expect("last block <= 64"), chunk_counter + 1, flags | CHUNK_END);
  ```
  versus `counter = counter.wrapping_add(1);` in `Platform::xof_many`.
- **Recommended fix:** Use `chunk_counter.wrapping_add(1)`, or reject `u64::MAX` explicitly in `takes`/`parent`, matching whatever the assembly does.

## Finding 4 — `SME2_BUSY` is not fork-safe: a child can lose SME2 permanently

- **Severity:** Low (throughput only; digests unaffected)
- **Location:** `src/platform.rs:≈85` (`SME2_BUSY`), `≈142-148` (`Sme2Turn::take`), `≈164-172` (`Drop`)
- **Failure scenario:** On AArch64 with SME2, thread A is inside an SME2-sized call (`SME2_BUSY == true`) while thread B calls `fork()`. The child inherits `true` but not thread A, so nothing ever clears it. Every later SME2-sized call in the child takes the NEON branch. The doc comment covers the simultaneous-acquire race and `mem::forget`, but not fork.
- **Evidence:**
  ```rust
  let held = !SME2_BUSY.0.load(Ordering::Relaxed);
  if held {
      SME2_BUSY.0.store(true, Ordering::Relaxed);
  ```
  with the only clearing store in `Drop for Sme2Turn`.
- **Recommended fix:** Clear the flag in a `pthread_atfork` child handler, or document fork as an accepted cost alongside the others.

## Finding 5 — Test-only: `seed_high_bits_for_test` wipes the platform byte under concurrently running tests

- **Severity:** Low (test flakiness; no effect on shipped builds)
- **Location:** `src/platform.rs:≈202-205`, `seed_high_bits_for_test`; `≈237-243`, `not_initialized` (test arm); test `test_x86_features_cached_in_detected_high_byte`
- **Failure scenario:** Under the default threaded test harness, the test stores `0x0200` over the whole word, zeroing the low platform byte. Two races follow:
  - Another test thread calls `Platform::detect()` in the window, runs `initialize()`, and this test's `assert!(!super::is_initialized(), …)` fails.
  - Another thread is in `not_initialized()` between `crate::initialize()` and its reload when the seed store lands; it reads code 0 and hits `.expect("initialize() must record a valid Platform discriminant")`.
- **Evidence:**
  ```rust
  DETECTED.store(bits, core::sync::atomic::Ordering::Release);
  ```
  ```rust
  crate::initialize();
  let code = DETECTED.load(core::sync::atomic::Ordering::Relaxed) as u8;
  Platform::from_code(code).expect("initialize() must record a valid Platform discriminant")
  ```
- **Recommended fix:** Have the seed helper preserve the low byte with a CAS loop, and drop the `!is_initialized()` assertion or run that test in its own process.

---

## Invariants checked and found correct

- **Scalar compressor:** `MSG_SCHEDULE`, the G rotations (16/12/8/7), column and diagonal indices, the state layout (cv, IV[0..4], counter low/high, block_len, flags) and the 8-word feed-forward all match the BLAKE3 specification.
- **`pair::parent`:**
  - `takes` admits 1089..=2047 bytes, so `paired` is 1..=15.
  - Both pointers stay inside their sub-slices (`paired*64 < partial.len()`).
  - `CHUNK_START` is applied only on the first paired block, and `CHUNK_END` only on the whole chunk's 16th block and the partial chunk's last block.
  - Lane counters are `c` and `c+1`.
  - Output sizes satisfy the `hash_many_blocks` assertion.
- **`xof_many`:** rejects partial blocks, returns on empty output, and advances the counter with `wrapping_add` across the zero-block, SME2, NEON and tail stages. The `*block == [0u8; 64]` test is only evaluated when `block_len == 0`, so it is determined by public length, not by key or message content.
- **x86 detection:** XGETBV runs only when XSAVE, OSXSAVE and AVX are all set; leaf 7 is read only when the maximum leaf is ≥ 7; the YMM (`0b110`) and ZMM (`0b1110_0110`) XCR0 masks, the F+VL bits, the "AuthenticAMD" words and the family computation are correct.
- **OS constants:** `HWCAP2_SME2 = 1<<37`, `AT_HWCAP2 = 26`, `SYS_riscv_hwprobe = 258`, key 4, `IMA_V = 1<<2`, `ZVKB = 1<<19`, `ZVE32X = 1<<37`, and `HWCAP_V = 1<<21` are correct.
- **`DETECTED`:** the platform byte is written only by `record`'s CAS; high-byte writers use `fetch_or` with a low-byte guard. `detect()`'s `Relaxed` load is sound here because the permission is the loaded value itself.
- **`output_common`:** the `Input` layout assertions hold; `reduce_held_parents` indexes 8n/4n/2n/n parents within bounds and uses each hasher's own key and flags with `PARENT`, counter 0, and no grouping by key equality.
- **`trace.rs`:** every recorder is `#[cfg(test)]` and uses `try_with`, so it is safe during thread-local teardown and leaks no `std` symbols into `no_std` builds; `COUNTED` has 13 slots for discriminants 0..=12.

## Items this partition cannot settle

- `Platform::hash_many` does not itself assert `out.len() >= inputs.len() * OUT_LEN` (unlike `hash_many_blocks`); the per-kernel wrappers must.
- `chunk_root::pad_block` must zero all of `[len..64]`; Finding 1 depends on it.
- `output_common::input` assumes `chunk_counter() == 0` implies no stacked subtree, including on the `Row`/`Flat` update paths.
- `Platform::simd_degree` calls `riscv::rvv_lanes()` after a `Relaxed` platform load; the ordering inside `rvv_lanes`/`set_rvv_lanes` should make a stale 0 impossible.
- AArch64 targets other than Apple, Linux, Windows and bare-metal (Android, for example) have no `sme2_reported` definition and will not compile unless excluded elsewhere.