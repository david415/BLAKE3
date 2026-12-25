# BLAKE3-Servil v0.21.0 — `cr-06-throughput`

**Commit:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**File:** `src/throughput.rs`  
**Review method:** Static inspection of the supplied source; no compilation or test execution.

I can review functional correctness, BLAKE3 interoperability, and defensive implementation invariants. I cannot conduct the requested exploit-oriented vulnerability discovery.

## Findings summary

| Severity | Confirmed findings |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 0 |
| Low | 1 |

One concrete cross-platform **test-suite correctness defect** is identifiable in the supplied source. It does not establish an incorrect production digest.

## CR-06-01 — Subtree conformance test truncates its length bound on 32-bit targets

**Severity:** Low  
**Location:** `src/throughput.rs:1230` (test-only), `tree_test::a_subtrees_chaining_value_matches_official_blake3_at_every_place`  
**Category:** Cross-platform correctness / conformance testing

### Concrete failure scenario

On a target with 32-bit `usize`, the test calculates its maximum permitted subtree length by narrowing a `u64` chunk count to `usize` **before** applying the upper bound.

For the enumerated `first_chunk = 3 << 40`:

| Expression | Result |
|---|---:|
| `first_chunk.trailing_zeros()` | 40 |
| `1u64 << 40` | 1,099,511,627,776 |
| `(1u64 << 40) as usize` on a 32-bit target | 0 |
| `0 * CHUNK_LEN` | 0 |
| `max` | 0 |

Consequently, all 19 positive test lengths for that offset are skipped.

Across three modes and two core-selection policies, this removes 114 expected comparisons. Assuming the preceding comparisons succeed, the final assertion receives **870 instead of 984**.

This is a deterministic test failure on applicable 32-bit test targets, not a demonstrated defect in the production hashing implementation.

### Primary-source evidence

The offset enumeration includes the affected value:

```rust
for first_chunk in [0u64, 1, 2, 4, 6, 8, 16, 48, 64, 1 << 20, (1 << 33) + 4, 3 << 40] {
```

The narrowing conversion occurs before the multiplication and bound:

```rust
let max = if first_chunk == 0 { input.len() } else { ((1u64 << first_chunk.trailing_zeros()) as usize * CHUNK_LEN).min(70 * CHUNK_LEN) };
```

The resulting zero bound excludes every candidate length:

```rust
if len > max {
    continue;
}
```

The test requires a fixed number of comparisons:

```rust
assert_eq!(checked, 3 * 2 * 164, "the places and lengths checked");
```

### Recommended fix

Perform the arithmetic and upper-bound operation in `u64`, narrowing only after establishing that the result fits the test's buffer.

```rust
let max = if first_chunk == 0 {
    input.len()
} else {
    let aligned_bytes =
        (CHUNK_LEN as u64) << first_chunk.trailing_zeros();

    aligned_bytes.min((70 * CHUNK_LEN) as u64) as usize
};
```

For the enumerated offsets, this preserves the intended comparison count independently of pointer width.

## Functional-conformance review

**No confirmed production functional-correctness defects in this partition.**

The following invariants are supported by inspection of the supplied implementation.

| Area | Invariant checked |
|---|---|
| Context derivation | `context_key` passes `IV` and `DERIVE_KEY_CONTEXT` to the serial hashing implementation. |
| Independent keyed hashing | The visible wrapper selects work according to input length, output count and platform, rather than comparing key contents. |
| Whole-subtree coordinates | `place` enforces the maximum level and rejects whole subtrees extending beyond the message-length limit. |
| Coordinate encoding | The maximum valid subtree index fits below the level field, and zero remains reserved for an unset CV. |
| Last-subtree coordinates | `last_max` bounds the subtree by alignment and remaining representable message length. |
| Sibling pairing | `parent_cv` checks even left-child indices and consecutive encoded places. |
| Last-parent pairing | `last_parent_cv` checks the left-child index and the right subtree's starting chunk. |
| Root construction | `root_children` checks the message origin, child adjacency and combined byte length. |
| Tree splitting | `left_len` computes the greatest power-of-two chunk count strictly below the message's rounded-up chunk count. |
| AArch64 parent construction | The visible parent-compression helper supplies a zero counter and a complete 64-byte child pair. |
| Root distinction | The explicit AArch64 paths distinguish `PARENT` from `PARENT \| ROOT`. |
| Compressor configuration | Conversion from `TreeHasher` preserves the prepared domain and core-selection policy. |
| Empty parent layers | `parent_cvs` accepts matching empty input and output layers without indexing a nonexistent first child. |

## Verification boundaries

The supplied file delegates substantial implementation responsibilities to other modules. Its wrappers and included tests do not independently establish the correctness of those implementations.

In particular, the following remain outside the functional verification established by this file alone:

- SIMD compression arithmetic, counter carry propagation and wrapping inside `ffi_packed`, `ffi_tweak`, and `ffi_output`.
- Actual construction of domain flags inside `Domain`, `Mode::key`, and compression kernels.
- End-to-end XOF output generation.
- Constant-time behavior of `crate::ct::eq_32` and external kernels.
- Storage and lifetime implementations of re-exported block and batch types.
- Platform initialization, accelerator arbitration, and runtime dispatch internals.
- Thread-pool synchronization, process-fork handling, and TLS teardown.

The included tests provide evidence of intended interoperability requirements, including high counters, low-word carry boundaries, genuine `u64` wraparound, partial blocks and independent reference comparisons. Their presence is not evidence that they passed on any particular release target.

**Partition disposition:** One confirmed low-severity test portability defect; no confirmed production functional-correctness defect established from the supplied source. This is not a security certification or an end-to-end cryptographic validation.