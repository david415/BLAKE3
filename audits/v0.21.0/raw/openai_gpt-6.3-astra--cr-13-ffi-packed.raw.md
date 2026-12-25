# Clean-Room Audit — `cr-13-ffi-packed`

| Field | Value |
|---|---|
| Repository | `servil-software-factory/BLAKE3` |
| Release | `v0.21.0` |
| Commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Partition | `cr-13-ffi-packed` |
| File reviewed | `src/ffi_packed.rs` |
| Method | Static functional-conformance review of supplied source |
| Execution | No compilation or runtime testing performed |

I can verify functional correctness and BLAKE3 interoperability, but I cannot conduct targeted vulnerability discovery or supply exploitable failure scenarios against this implementation. The assessment below is therefore limited to functional conformance.

## Findings

**No confirmed functional-conformance defects in the supplied Rust dispatch and counter-handling logic.**

### Verified functional invariants

| Symbol | Invariant | Assessment |
|---|---|---|
| `hash_packed_groups` | Single-block domain flags include `CHUNK_START`, `CHUNK_END`, and `ROOT` while preserving caller-provided mode flags. | Conforming |
| `hash_packed_tweak_groups` | Per-message counters correspond to the supplied message and output counts. | Conforming |
| `compress_one_at` | Messages of length `0..=64` are zero-padded, with the actual message length passed to compression. | Conforming |
| `cv_prefix` | Compression words are serialized in little-endian order and truncated to the requested output width. | Conforming |
| `compress_many_at_on` | The scalar fallback processes the suffix not completed by packed dispatch. | Conforming |
| `non_wrap_u32_len` | Consecutive counter segments terminate before a low-word carry. | Conforming |
| `xof_many_zero_on` | Counter progression uses wrapping 64-bit arithmetic and separates low-word carry boundaries. | Conforming |
| `avx2_p9_groups` | The selected nine-lane group count does not exceed the available message count. | Conforming |

### Primary-source evidence

#### 1. Single-block domain separation

`src/ffi_packed.rs` — `hash_packed_groups`

```rust
let root_flags = flags | CHUNK_START | CHUNK_END | ROOT;
```

The wrapper preserves the supplied mode flags and adds the three domain flags required for an independent single-block root message.

#### 2. Counter-tweaked compression semantics

`src/ffi_packed.rs` — `compress_one_at`

```rust
let mut block = [0u8; crate::BLOCK_LEN];
block[..input.len()].copy_from_slice(input);
let mut cv = *key;
platform.compress_in_place(&mut cv, &block, u8::try_from(input.len()).expect("len <= 64"), counter, flags | CHUNK_START | CHUNK_END | ROOT);
cv_prefix(&cv)
```

The wrapper passes the requested counter directly to the compression function, retains the original message length, and initializes the unused block suffix to zero.

#### 3. Digest serialization

`src/ffi_packed.rs` — `cv_prefix`

```rust
for (dst, &w) in out.chunks_exact_mut(4).zip(cv.iter()) {
    dst.copy_from_slice(&w.to_le_bytes());
}
```

The resulting prefix follows BLAKE3's little-endian word serialization.

#### 4. Low-word counter carry segmentation

`src/ffi_packed.rs` — `non_wrap_u32_len`

```rust
let non_wrap = (u64::from(u32::MAX) - (cur_ctr & u64::from(u32::MAX))) + 1;
rem.min(usize::try_from(non_wrap).unwrap_or(usize::MAX))
```

The inclusive distance to the maximum low-word value is calculated correctly.

| Current counter | Maximum segment before carry |
|---|---:|
| `0x00000000_00000000` | 4,294,967,296 |
| `0x00000000_FFFFFFFE` | 2 |
| `0x00000000_FFFFFFFF` | 1 |
| `0xFFFFFFFF_FFFFFFFF` | 1 |

The actual returned segment is additionally bounded by the remaining count.

#### 5. Full-width counter progression

`src/ffi_packed.rs` — `xof_many_zero_on`

```rust
let cur_ctr = start_counter.wrapping_add(offset as u64);
let seg_len = non_wrap_u32_len(cur_ctr, n_blocks - offset);
```

The counter is recomputed from the original starting counter and completed block count using explicit modulo-\(2^{64}\) arithmetic.

Intermediate segments complete their remaining blocks through scalar compression:

```rust
for i in done..seg_len {
    let blk = platform.compress_xof(cv, &zero, 0, cur_ctr.wrapping_add(i as u64), flags);
    seg_out[i * crate::BLOCK_LEN..(i + 1) * crate::BLOCK_LEN].copy_from_slice(&blk);
}
offset += seg_len;
```

The final segment instead returns the completed prefix for caller-side completion, consistent with the function's documented return contract.

## Scope limitations

The supplied file contains FFI declarations rather than the implementations of the external compression kernels. Consequently, the following cannot be independently established from this partition alone:

- Bit-exact correctness of the AVX-512, AVX2, NEON, and SME2 assembly kernels.
- Correct interpretation of the private truncation-control bit by those kernels.
- Functional correctness of the external RISC-V and Cortex-M implementations.
- Platform detection and runtime initialization behavior.
- Higher-level Merkle-tree construction, chunk processing, and XOF reader behavior.
- Actual execution and passing status of the included unit tests.

The requested memory-security, exploitability, and side-channel vulnerability assessment is outside this review.

## Disposition

**Functional-conformance review: No confirmed defects in the reviewed Rust logic.**

**Overall security-audit disposition: Not assessed.** This result is not a security certification or release-clearance recommendation.