# BLAKE3-Servil v0.21.0 — Partition `cr-09-ffi-x86-a`

**Commit:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**Review method:** Static inspection of the three supplied Rust source files.  
**Scope:** Functional correctness, BLAKE3 specification conformance, and FFI argument construction.

I can review functional correctness and specification conformance, but I can’t conduct the requested exploitable-vulnerability discovery or provide exploit triggers.

## Findings

**No confirmed defects in this partition within the reviewed Rust wrappers’ functional logic.**

The supplied code does not establish a concrete wrong-digest condition, incorrect counter progression, incorrect output partitioning, or incorrect domain-flag forwarding.

This conclusion is limited to the visible Rust implementations. It is not a security certification of the external assembly kernels.

## Verified functional invariants

### 1. Whole-block input requirements

**Locations:**
- `src/ffi_sse41.rs:30` — `hash_many`
- `src/ffi_avx2.rs:17` — `hash_many`
- `src/ffi_avx512.rs:30` — `hash_many`

All three implementations enforce the same compile-time invariant:

```rust
const { assert!(N > 0 && N % BLOCK_LEN == 0, "hash_many inputs are whole blocks") };
```

Consequently, the block-count argument:

```rust
N / BLOCK_LEN,
```

represents a positive, integral number of compression blocks without truncating partial input blocks.

### 2. Output-capacity arithmetic

**Locations:**
- `src/ffi_sse41.rs:35` — `hash_many`
- `src/ffi_avx2.rs:22` — `hash_many`
- `src/ffi_avx512.rs:35` — `hash_many`

All three wrappers use:

```rust
assert!(inputs.len() <= out.len() / OUT_LEN);
```

This establishes sufficient logical output capacity without first calculating the potentially overflowing product `inputs.len() * OUT_LEN`.

The AVX-512 wrapper performs this check before either wide-kernel dispatch or legacy-kernel dispatch. Its subsequent output-offset arithmetic is bounded by the checked capacity.

### 3. AVX-512 chunk-counter progression

**Location:** `src/ffi_avx512.rs:42–65,79` — `hash_many`

The wide 32-input path computes each group's starting counter using:

```rust
let first = group * 32;
```

```rust
counter.wrapping_add(if increment_counter.yes() { first as u64 } else { 0 }),
```

After processing complete groups, the remaining inputs receive:

```rust
(&inputs[done..], counter.wrapping_add(if increment_counter.yes() { done as u64 } else { 0 }), &mut out[done * OUT_LEN..])
```

For an initial counter \(C\), the wrapper establishes:

| Path | Increment enabled | Increment disabled |
|---|---|---|
| Group 0 | \(C\) | \(C\) |
| Group 1 | \(C+32\) | \(C\) |
| Group \(g\) | \(C+32g\) | \(C\) |
| Legacy remainder | \(C+\text{done}\) | \(C\) |

All additions are modulo \(2^{64}\).

The wrapper preserves full-width counter arithmetic across both the 32-bit carry boundary and the 64-bit wraparound boundary. Internal SIMD lane-counter generation remains outside the supplied implementation.

### 4. AVX-512 parent-node dispatch

**Location:** `src/ffi_avx512.rs:66–75` — `hash_many`

The specialized parent path requires:

```rust
} else if wide && N == BLOCK_LEN && !increment_counter.yes() && flags & crate::PARENT != 0 {
```

It forwards the original counter and flag arguments:

```rust
crate::avx512_32::hash16(batch, key, counter, flags, flags_start, flags_end, outputs);
```

This dispatch condition distinguishes parent-node compression from ordinary one-block inputs without changing the supplied domain flags.

Incrementing batches do not enter the specialized parent route.

### 5. AVX2 XOF output partitioning

**Location:** `src/ffi_avx2.rs:46–74` — `xof_many`

The implementation requires whole-block output:

```rust
assert_eq!(0, out.len() % BLOCK_LEN, "whole blocks only");
```

Complete groups are calculated using:

```rust
let groups = out.len() / (8 * BLOCK_LEN);
```

Following complete groups, the counter and remaining output advance together:

```rust
counter = counter.wrapping_add((groups * 8) as u64);
out = &mut out[done..];
```

The remaining output is handled as follows:

| Remaining blocks | Wrapper behavior |
|---:|---|
| 0 | No additional compression call |
| 1 | SSE4.1 `compress_xof` |
| 2–7 | One eight-block AVX2 call followed by prefix copying |

The multi-block remainder uses:

```rust
let mut buf = [0u8; 8 * BLOCK_LEN];
```

```rust
out.copy_from_slice(&buf[..out.len()]);
```

The logical output partition is complete and non-overlapping. No requested output block is skipped or duplicated by the visible wrapper arithmetic.

### 6. AVX-512 XOF output partitioning

**Location:** `src/ffi_avx512.rs:101–128` — `xof_many`

The generic kernel's per-call block limit is explicitly defined:

```rust
pub const XOF_PROVED_BLOCKS: usize = 32;
```

On Unix, complete groups of 32 blocks are processed separately:

```rust
let groups = out.len() / (32 * BLOCK_LEN);
```

The remaining slice and starting counter advance consistently:

```rust
(counter.wrapping_add((groups * 32) as u64), &mut out[done..])
```

The generic path partitions its output through:

```rust
for (i, part) in out.chunks_mut(XOF_PROVED_BLOCKS * BLOCK_LEN).enumerate() {
```

Each call checks its block count:

```rust
assert!((1..=XOF_PROVED_BLOCKS).contains(&blocks), "a call within the proof's 1 to 32 blocks");
```

The associated counter is:

```rust
let at = counter.wrapping_add((i * XOF_PROVED_BLOCKS) as u64);
```

The visible arithmetic correctly handles zero-length output, exact multiples of 32 blocks, and partial final groups. The non-Unix route also maintains the stated 1–32-block generic-call limit.

### 7. Packed block-length and domain-flag representation

**Locations:**
- `src/ffi_avx2.rs:48` — `xof_many`
- `src/ffi_avx512.rs:111` — `xof_many`

Both implementations construct the packed argument identically:

```rust
let len_flags = u64::from(block_len) | (u64::from(flags) << 8);
```

Because both source arguments are `u8`, the resulting representation is:

| Bit range | Contents |
|---|---|
| 0–7 | `block_len` |
| 8–15 | `flags` |
| 16–63 | Zero |

The fields do not overlap, and conversion to `u64` occurs before shifting.

The single-block compression wrappers likewise forward their supplied counter, block length, and flags without modification.

## Verification limitations

The following properties cannot be established from these three files alone:

| Property | Missing implementation or evidence |
|---|---|
| Compression-round correctness | External assembly kernel bodies |
| SIMD lane-counter carry propagation | External assembly kernel bodies |
| Finalization and domain-flag construction | Higher-level BLAKE3 implementation |
| Merkle-tree CV pairing | Tree-processing implementation |
| Arbitrary-byte XOF seeking | Higher-level output-reader implementation |
| `Compressor` counter-tweak semantics | `Compressor` implementation |
| Cross-platform ABI interoperability | Assembly definitions and build configuration |
| Runtime ISA-selection correctness | `crate::platform` implementation |
| Wide-kernel functional equivalence | `crate::avx512_32` implementation |
| Referenced formal-verification coverage | Proof scripts and corresponding artifacts |

The AVX-512 source contains regression tests covering counter wraparound, dispatch boundaries, output canaries, and reference comparisons. These are relevant supporting test definitions, but their presence is not evidence that they passed at the specified commit. No tests or formal-verification scripts were executed during this review.

## Disposition

**Functional-conformance result: No confirmed defects in the supplied Rust wrapper logic.**

No source changes are recommended on the basis of the functional evidence available in this partition. The result should not be extended to the unprovided assembly implementations, runtime dispatch machinery, concurrency infrastructure, or the complete library.