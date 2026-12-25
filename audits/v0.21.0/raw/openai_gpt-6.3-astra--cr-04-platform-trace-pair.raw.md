# BLAKE3-Servil v0.21.0 — Functional Conformance Review

| Field | Value |
|---|---|
| Partition | `cr-04-platform-trace-pair` |
| Commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Files reviewed | `src/platform.rs`, `src/trace.rs`, `src/pair.rs`, `src/output_common.rs` |
| Method | Static inspection of supplied source |
| Execution | No compilation or runtime testing performed |

I can review functional correctness, specification conformance, platform interoperability, and test reliability. I can’t conduct the requested vulnerability-discovery or cryptanalytic audit, including identifying exploitable memory-safety failures or cryptographic attack triggers.

Within the permitted functional review, two concrete **test-only correctness defects** are identifiable. Neither constitutes a confirmed production digest defect.

## Findings summary

| ID | Severity | Location | Description | Production impact |
|---|---|---|---|---|
| CR04-01 | Low | `src/platform.rs:203,1268–1269,1351–1354` | Parallel tests interfere through shared detection state | None established |
| CR04-02 | Low | `src/platform.rs:887–890,1527–1530` | AVX detection test incorrectly equates hardware prerequisites with OS-enabled register state | None established |

---

## CR04-01 — Shared detection-state mutation makes parallel unit tests nondeterministic

**Severity:** Low  
**Classification:** Test correctness / test isolation  
**Location:**

- `src/platform.rs:201–204` — `seed_high_bits_for_test`
- `src/platform.rs:1267–1269` — `test_a_recorded_platform_keeps_the_words_other_bits`
- `src/platform.rs:1346–1360` — `test_x86_features_cached_in_detected_high_byte`

### Concrete failure scenario

On an x86-64 machine, execute the crate's unit tests with multiple test threads.

The following interleaving causes an assertion failure:

1. Test A, `test_a_recorded_platform_keeps_the_words_other_bits`, calls `crate::initialize()`.
2. Initialization finishes and records a nonzero platform discriminant.
3. Test B, `test_x86_features_cached_in_detected_high_byte`, calls `seed_high_bits_for_test(0x0200)`.
4. That helper replaces the entire detection word, including its low byte, with `0x0200`.
5. Test A executes `assert!(super::is_initialized())`.
6. The assertion fails because the low byte is now zero.

The reverse interference is also possible: another test can initialize the platform between Test B's seed operation and its assertion that initialization has not occurred.

### Primary-source evidence

**`src/platform.rs:201–204`**

```rust
pub(crate) fn seed_high_bits_for_test(bits: u16) {
    assert_eq!(bits & 0x00ff, 0, "high-bit test seed must not touch low platform byte");
    DETECTED.store(bits, core::sync::atomic::Ordering::Release);
}
```

The assertion restricts the supplied value, but the subsequent store replaces the complete atomic word.

**`src/platform.rs:220–222`**

```rust
pub(crate) const fn is_initialized_word(word: u16) -> bool {
    (word as u8) != 0
}
```

**`src/platform.rs:1267–1269`**

```rust
fn test_a_recorded_platform_keeps_the_words_other_bits() {
    crate::initialize();
    assert!(super::is_initialized());
```

**`src/platform.rs:1351–1354`**

```rust
super::seed_high_bits_for_test(0x0200);
assert_eq!(super::x86_features(), fresh);
assert_eq!((super::high_bits_for_test() >> 8) as u8, fresh);
assert!(!super::is_initialized(), "feature query must not set low platform byte");
```

### Recommended fix

Isolate tests that require an uninitialized detection cache.

Prefer extracting the cache-state transition logic into a helper that accepts a test-local `AtomicU16`. Test fresh-state transitions using that local atomic rather than resetting the process-global `DETECTED`.

Alternatively, execute initialization-state tests in a dedicated subprocess.

Changing the atomic ordering alone would not resolve this defect: the problem is interference between logically independent tests, not a failure of atomicity.

---

## CR04-02 — AVX detection test assumes OSXSAVE implies enabled YMM state

**Severity:** Low  
**Classification:** Cross-platform test correctness  
**Location:**

- `src/platform.rs:887–890` — `os_saves_avx`
- `src/platform.rs:933–956` — `features_of`
- `src/platform.rs:1503–1535` — `test_cpu_words_are_read_where_leaf_one_allows`

### Concrete failure scenario

Consider an x86-64 execution environment with the following architectural state:

| Feature | Value |
|---|---|
| SSSE3 | Present |
| SSE4.1 | Present |
| XSAVE | Present |
| OSXSAVE | Present |
| AVX hardware support | Present |
| XCR0 | `0x00000003` — x87 and XMM enabled, YMM disabled |

Assume a baseline x86-64 build without compile-time AVX enablement.

The helper `os_saves_avx` returns `true` because CPUID ECX bits 26, 27, and 28 are set.

However, the operating system has not enabled the YMM register state required for usable AVX instructions. Runtime AVX detection therefore reports AVX as unavailable.

The unit test incorrectly requires these two results to be equal. Its subsequent XCR0 assertion also fails independently:

```text
XCR0 & 0b110 = 0b010
Expected      = 0b110
```

The production `features_of` implementation correctly distinguishes these conditions. The defect is in the test oracle.

### Primary-source evidence

**`src/platform.rs:887–890`**

```rust
const fn os_saves_avx(leaf1_ecx: u32) -> bool {
    let avx = (1u32 << 26u32) | (1u32 << 27u32) | (1u32 << 28u32);
    leaf1_ecx & avx == avx
}
```

This predicate examines CPUID only. It does not examine XCR0.

**`src/platform.rs:941–944`**

```rust
if has_sse41 && os_saves_avx(words.leaf1_ecx) {
    let (ymm, zmm) = (0b110, 0b1110_0110);
    let has_avx2 = words.xcr0 & ymm == ymm && words.leaf7_ebx & (1u32 << 5u32) != 0;
    if has_avx2 {
```

The production implementation separately requires enabled XMM/YMM state.

**`src/platform.rs:1527–1530`**

```rust
assert_eq!(os_saves_avx(words.leaf1_ecx), std::is_x86_feature_detected!("avx"), "an OS that saves AVX's registers is how std finds AVX");
if os_saves_avx(words.leaf1_ecx) {
    assert_eq!(words.xcr0 & 0b110, 0b110, "the OS saves XMM and YMM where std finds AVX");
    assert_eq!(words.leaf7_ebx & (1 << 5) != 0, std::is_x86_feature_detected!("avx2"));
```

### Recommended fix

Distinguish permission to query XCR0 from actual AVX usability in the test oracle.

For example:

```rust
let can_query_avx_state = os_saves_avx(words.leaf1_ecx);
let usable_avx =
    can_query_avx_state && (words.xcr0 & 0b110) == 0b110;

assert_eq!(
    usable_avx,
    std::is_x86_feature_detected!("avx")
);

if can_query_avx_state {
    let usable_avx2 =
        usable_avx && (words.leaf7_ebx & (1 << 5)) != 0;

    assert_eq!(
        usable_avx2,
        std::is_x86_feature_detected!("avx2")
    );
} else {
    assert_eq!((words.xcr0, words.leaf7_ebx), (0, 0));
}
```

This changes the test expectations without changing production dispatch behavior.

---

## Functional conformance observations

The following observations are limited to the visible Rust implementation and its explicit contracts.

### `src/platform.rs`

- The scalar short-block compressor implements seven rounds with the BLAKE3 rotation constants `16`, `12`, `8`, and `7`.
- Counter initialization separates the low and high 32-bit words in little-endian order.
- The scalar chaining-value feed-forward computes the XOR of the corresponding lower and upper state words.
- `compress_blocks` preserves the supplied counter across blocks and applies `flags_start` only to the first block on the visible Rust path.
- `xof_many` rejects output lengths that are not multiples of the block size and returns immediately for an empty output.
- The visible XOF continuation paths advance counters using wrapping arithmetic and the number of complete output blocks consumed.
- Production x86 feature selection enforces the declared SSE4.1 → AVX2 → AVX-512 prerequisite chain.

### `src/pair.rs`

The paired-chunk decomposition is arithmetically consistent over its declared input-length range.

| Total input | Partial chunk | Paired blocks | Remaining whole-chunk blocks | Final partial block |
|---:|---:|---:|---:|---:|
| 1089 | 65 | 1 | 15 | 1 byte |
| 1152 | 128 | 1 | 15 | 64 bytes |
| 1153 | 129 | 2 | 14 | 1 byte |
| 1536 | 512 | 7 | 9 | 64 bytes |
| 1984 | 960 | 14 | 2 | 64 bytes |
| 2047 | 1023 | 15 | 1 | 63 bytes |

In particular:

- `takes` accepts lengths from 1089 through 2047 inclusive.
- The paired prefix contains between 1 and 15 complete blocks.
- Exact multiples of 64 retain a complete final block rather than producing a zero-length final block.
- The initial paired call supplies `CHUNK_START`.
- The two finishing operations supply `CHUNK_END`.
- The resulting chaining values are placed in whole-chunk, partial-chunk order.

These observations concern the Rust-side decomposition, not independent verification of the assembly kernels.

### `src/trace.rs`

- Trace storage is conditionally compiled under `#[cfg(test)]`.
- The production instrumentation functions contain no active trace-storage operations.
- The 13 declared `Counted` discriminants correspond to the 13-element counter array.
- The trace representation records dispatch categories, widths, counts, and entry-point addresses.

### `src/output_common.rs`

- `Input<'a>` has compile-time assertions for its 24-byte representation and all declared field offsets.
- Its explicit six-byte padding field is initialized to zero.
- The staged single-block root path combines the domain flags with `CHUNK_START`, `CHUNK_END`, and `ROOT`.
- The held-parent reduction performs four levels with per-message parent counts of `8`, `4`, `2`, and `1`.
- The scalar parent fallback supplies counter zero, a full block length, and `PARENT` combined with the domain flags.
- Parent selection derives the message index from the parent position and the number of parents remaining per message.

## Verification limitations

The supplied partition does not contain the implementations of several dependencies necessary for end-to-end functional verification, including:

- Architecture-specific assembly compressors and XOF kernels.
- `chunk_root::pad_block`.
- `ChunkState::output_parts`.
- `each::commit_held_groups`.
- `each::hash_by_blocks`.
- The public `Compressor` implementation.
- The complete initialization and startup self-test implementation.

Consequently, the visible wrapper behavior cannot establish complete implementation equivalence or justify a release-wide security certification.

## Conclusion

**Two confirmed test-only correctness defects** were identified within the functional review:

1. Process-global platform-cache interference between parallel unit tests.
2. An incorrect AVX operating-system-state assumption in the x86 detection test oracle.

Both are classified **Low** because their demonstrated effects concern test reliability rather than shipped hashing behavior.

No production wrong-digest result was established by this limited static functional review. This is not a finding that the partition is free of security vulnerabilities, memory-safety defects, or cryptographic weaknesses.