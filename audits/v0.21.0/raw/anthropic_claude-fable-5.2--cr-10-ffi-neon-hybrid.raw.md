# Audit of `cr-10-ffi-neon-hybrid` — `src/ffi_neon_hybrid.rs` @ `db6038ea`

I found three confirmed defects (two Medium, one Low) in the Rust wrapper; none is a wrong-digest, key-dependence or memory-safety bug in the wrapper logic itself. This is from reading the source only: nothing was compiled or run, and the assembly and callers are not in this partition.

Line numbers are hand-counted and may be off by a few lines; the symbol name and quoted text are the authoritative anchors.

---

## Finding 1 — `apple_cores()` and `sha3_detected()` have no body on AArch64 targets other than Apple, Linux, Windows and bare-metal

- **Severity:** Medium (build break in cross-platform ISA dispatch)
- **Location:** `src/ffi_neon_hybrid.rs` ≈644–663 `apple_cores`; ≈718–731 `sha3_detected`
- **Concrete failure scenario:** Build for `aarch64-linux-android` (its `target_os` is `"android"`, not `"linux"`), `aarch64-unknown-freebsd`, `-openbsd`, `-netbsd`, `aarch64-unknown-fuchsia` or `aarch64-unknown-uefi`. Every `#[cfg]` block in both functions is removed, leaving an empty body of type `()` in a function returning `bool`, which is error E0308. If `lib.rs` (not in this partition) gates the module to the four covered OS families, the consequence is instead that Android and the BSDs silently lose the backend.
- **Primary-source evidence:**
  ```rust
  pub fn apple_cores() -> bool {
      #[cfg(target_vendor = "apple")]
      { true }
      #[cfg(any(target_os = "none", target_os = "windows"))]
      { false }
      #[cfg(target_os = "linux")]
      { ... }
  }
  ```
  ```rust
  pub fn sha3_detected() -> bool {
      #[cfg(any(target_os = "none", target_os = "windows"))]
      { cfg!(target_feature = "sha3") }
      #[cfg(any(target_vendor = "apple", target_os = "linux"))]
      { ... }
  }
  ```
- **Recommended fix:** Make the cfg set exhaustive.
  - Treat `target_os = "android"` like Linux; it has the same `getauxval` and HWCAP bits.
  - Add a catch-all `#[cfg(not(any(target_vendor = "apple", target_os = "linux", target_os = "android")))]` arm returning `false` and `cfg!(target_feature = "sha3")` respectively.
  - Add a `cargo check` CI job for `aarch64-linux-android` and one BSD.

---

## Finding 2 — `partial_pays()` can return `true` on CPUs without SHA-3, and the SHA-3-only entry points do not check

- **Severity:** Medium (latent SIGILL; it fires only if a caller outside this partition gates on `partial_pays` alone, which I could not check)
- **Location:** ≈1069–1071 `partial_pays_for`; ≈1084–1086 `partial_pays`; ≈1098 `hash_chunks_with_partial`; `hash_last_lanes`
- **Concrete failure scenario:**
  - On Linux AArch64 without FEAT_SHA3 (Cortex-A53/A72/A76, Neoverse-N1, i.e. Raspberry Pi 4/5 and Graviton2), `apple_cores()` is `false`, yet `partial_pays(1, 65..=1023)` and `partial_pays(2, 1..=1023)` return `true`.
  - On Apple-vendor targets, `apple_cores()` is hard-coded `true`, so on any Apple core where the `hw.optional.arm.FEAT_SHA3` sysctl fails or reads 0, `partial_pays` is `true` for every covered `n` (1..=15 except 10).
  - A caller that then enters `hash_chunks_with_partial` executes `k2` or `q2..q9`, which use `xar`, and takes an illegal-instruction fault. Input length alone selects this path (for example any 1089..=2047-byte input), so it would be a remotely triggerable crash.
- **Primary-source evidence:**
  ```rust
  fn partial_pays_for(n: usize, len: usize, apple: bool) -> bool {
      partial_covers(n) && (n > 1 || len > BLOCK_LEN) && (n <= 2 || apple)
  }
  pub fn partial_pays(n: usize, len: usize) -> bool {
      partial_pays_for(n, len, apple_cores())
  }
  ```
  The file's own prefetch path shows the predicate is not sufficient by itself, because it adds the SHA-3 term:
  ```rust
  if partial > 0 && fam.has_sha3 && partial_pays_for(whole, partial, fam.apple) {
  ```
  `hash_chunks_with_partial` asserts everything except the ISA ("Requires … and the SHA-3 extension" is documentation only):
  ```rust
  assert!(partial_covers(chunks.len()), "1 to 15 whole chunks but 10");
  ...
  crate::ran_kernel(asm::blake3_servil_hybrid_k2 as *const ());
  ```
- **Recommended fix:**
  - Fold the requirement into the predicate: `pub fn partial_pays(n, len) -> bool { sha3_detected() && partial_pays_for(n, len, apple_cores()) }`.
  - Add `assert!(sha3_detected())` at the top of `hash_chunks_with_partial` and `hash_last_lanes`; it is one cached load next to a kernel call.
  - Audit every call site of `partial_pays` in the tree-walk partition.

---

## Finding 3 — Public prefetch helpers panic on out-of-range counts

- **Severity:** Low (panic in a pure performance hint; no memory unsafety)
- **Location:** ≈611–619 `prefetch_parent_code_for`; ≈633 `prefetch_parent_code`; ≈591–608 `prefetch_tree_code_for`; ≈626 `prefetch_tree_code`
- **Concrete failure scenario:**
  - `prefetch_parent_code(34)` (or any `values >= 34`) indexes `fam.parent_plans[17]` in a 17-element array and panics.
  - `prefetch_tree_code(17, 0, _)` panics the same way on `fam.chunk_plans[whole]`.
  - `prefetch_tree_code` clamps `parent_values` but not `whole`; `prefetch_parent_code` clamps nothing. The doc says "clamped to `2..=32`" but the code applies only the upper bound.
- **Primary-source evidence:**
  ```rust
  while values > 2 {
      for &n in fam.parent_plans[values / 2] {
  ```
  ```rust
  pub fn prefetch_parent_code(values: usize) {
      prefetch_parent_code_for(family(), values, crate::platform::prefetch_code);
  }
  ```
  ```rust
  for &n in fam.chunk_plans[whole] {
  ...
  prefetch_parent_code_for(fam, parent_values.min(32), sink);
  ```
- **Recommended fix:** Clamp inside the `_for` helpers (`let values = values.min(32); let whole = whole.min(GROUP);`) so a hint can never panic, and correct the doc.

---

## Invariants verified, with no defect found

**Plan and kernel tables**
- Every row of all six plan tables sums to its index, and every step maps to a `Some` kernel. This is also enforced at compile time by `check_neon_plans!`.
- `LAST_PLANS` rows of two or more never name size 1, 6 or 10.
- `PARENT_KERNELS[6] == None` is never referenced; row 6 is `[3, 3]`.
- `OTHER_CHUNK_KERNELS` has 6 entries and `OTHER_PLANS` never exceeds step 5.

**Domain flags and counters in the Rust packing**
- The packing `flags | start << 8 | end << 16 | last_len << 24` is consistent at every call site.
- In the `k2` + `c1` split (in both `hash_two_chunks_unrolled` and `hash_chunks_with_partial` for `n == 1`), `CHUNK_START` goes only into the paired prefix, and `CHUNK_END` only into the two tail calls, which carry `flags_start = 0`.
- In that split the counter is `counter` for lane 0 and `counter + 1` for the partial lane.
- `paired` is in 1..=15 and `rest_blocks = 16 - paired` is in 1..=15.
- The `b1` / `b1_32` shortcut requires `blocks == 1 && counter == 0 && flags_start == CHUNK_START && flags_end == CHUNK_END | ROOT`. No non-root or non-zero-counter caller in this file can reach it.
- XOF block counters use `wrapping_add`.
- Lead chunks advance the counter by `lead`; `run_plan` advances it by `done * counter_step`.

**Block boundaries**
- Empty input gives one zero block with `last_len = 0`, and the dangling `input.as_ptr()` is never read when `blocks == 1`.
- Exact multiples of 64 take the zero-copy arm.
- In the `q` path, `blocks` is in 1..=16 and `last_len` in 1..=64. The `MaybeUninit` buffer has exactly `blocks * 64` bytes initialised (copy plus zero-fill), which is the range the kernel is documented to read.
- `table[n]` with `n <= 9` fits the 10-slot table.

**Memory and aliasing**
- `cv` used as both key and output derives both pointers from one `as_mut_ptr()`.
- Casting `&[&[u8; N]]` to `*const *const u8` is layout-sound because the references are thin.
- All `out` writes are preceded by length asserts.
- `KernelEntry: Sync` is sound because the pointers are immutable `.text` addresses.

**Key independence**
- Every branch and plan choice depends only on counts, lengths, CPU family and public flags. Nothing depends on `key` contents.

**Detection cache**
- The four cache bits (bits 8–11) are disjoint.
- A racing first call recomputes the same deterministic answer. A wrong Apple-versus-other choice would be performance-only, since both SHA-3 families need the same ISA.
- This assumes `platform::set_high_bits` is an atomic OR, which is outside this partition.

---

## Items that must be closed in other partitions

1. **`c/blake3_neon_hybrid_aarch64.S`:** `k9`, `k10`, `p8`, `p9`, `pn10`, `kn*`, `x1`, `x4`, `x8` must contain no `xar` or `eor3`, because the `PLAIN` family and the unconditional XOF path run them on CPUs without SHA-3. The file also carries everything this wrapper delegates: the 32-bit low-word counter carry, the hard-wired flags in `b1` / `b1_32`, the claim that `c1` never reads `input` when `blocks == 1`, preservation of d8–d15 and x18, and the `q`-kernel read bounds.
2. **`throughput::Blocks::split_last_block`:** `hash_chunk_blocks` passes `prefix.len() + 1` as the block count. That is correct only if `prefix` is a slice of 64-byte blocks. If it is a byte slice, the count becomes `bytes + 1` and the kernel over-reads; in release only a `debug_assert` stands in the way.
3. **Endianness:** the comment "in the little-endian layout CVWords has on this target" is not enforced here, so the module must be excluded on `aarch64_be`.
4. **NEON on bare-metal:** `xof_many`, `xof_tail` and `hash_two_chunks_unrolled` are safe functions that run NEON unconditionally, while `hash_many` is `unsafe` "because the CPU must have NEON". Confirm the module is not built for `aarch64-unknown-none-softfloat`.