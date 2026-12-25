# BLAKE3-Servil v0.21.0 — Cryptographic-Conformance Review

| Field | Value |
|---|---|
| Partition | `cr-11-ffi-sme2-arm-out` |
| Commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Review method | Static source inspection |
| Files reviewed | `src/ffi_sme2.rs`, `src/ffi_output_aarch64.rs` |
| Execution testing | Not performed |

I can review functional correctness and BLAKE3 interoperability, but cannot conduct vulnerability discovery or provide exploitable security-defect triggers. The conclusions below are therefore limited to cryptographic conformance and functional correctness.

## 1. Confirmed functional-conformance findings

**No confirmed wrong-digest defects in the supplied Rust wrappers.**

This conclusion is conditional on the external assembly implementations satisfying their declared interfaces and the upstream callers satisfying their documented contracts.

| Severity | Confirmed functional findings |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 0 |
| Low | 0 |

These counts do not constitute a security assessment.

## 2. Verified functional invariants

### `src/ffi_sme2.rs`

| Symbol | Invariant checked | Result |
|---|---|---|
| `svl_ok` | Accepts exactly sixteen 32-bit streaming lanes | Consistent |
| `hash_many` | Distinguishes incrementing chunk counters from fixed-counter independent messages | Consistent |
| `hash_many` | Combines first- and last-block flags for single-block inputs | Consistent |
| `hash_block_run` | Preserves output ordering when processing overlapping final groups | Consistent |
| `hash_messages_raw` | Encodes partial final-block lengths and stored-lane counts according to the declared ABI | Consistent |
| `hash_groups_at` | Associates each sixteen-chunk group with its designated starting counter | Consistent |
| `hash_chunked_messages` | Applies chunk-domain flags, adjacent CV pairing, odd-node promotion and root-domain flags | Consistent |
| `flat_takes` | Admits power-of-two subtrees from 32 through 1024 chunks | Consistent |
| `flat_subtree_takes` | Requires strictly more chunks than `DEGREE` | Consistent |
| `walk_in` | Partitions supported subtrees into eighteen- and sixteen-chunk groups without omission | Consistent |
| `walk_in_neon` | Uses incrementing leaf counters and fixed-zero parent counters | Consistent |
| `xof_many` | Processes complete groups of sixteen 64-byte output blocks and returns the corresponding byte count | Consistent |

### `src/ffi_output_aarch64.rs`

| Symbol | Invariant checked | Result |
|---|---|---|
| `hash_groups_arm` | Returns the number of complete eight-lane digests processed | Consistent |
| `hash_independent_one_block` | Applies `CHUNK_START`, `CHUNK_END` and `ROOT` to independent messages | Consistent |
| `hash_independent_one_block` | Zero-pads partial blocks while preserving their actual lengths | Consistent |
| `hash_many_keyed_one_block` | Uses the keyed-hash domain and converts individual keys from little-endian bytes | Consistent |
| `held_groups_in` | Supplies per-stage counters, keys and domain flags to the keyed chunk interface | Consistent |
| `finalize_each` | Scatters vectorized results back to their original window positions | Consistent |

## 3. Primary-source conformance evidence

### 3.1 Single-block domain separation

**Location:** `src/ffi_output_aarch64.rs` — `hash_independent_one_block`

```rust
let base_flags = crate::CHUNK_START | crate::CHUNK_END | crate::ROOT;
```

```rust
Input::new(&pad[lane], d.key(), lens[lane], d.flags() | base_flags)
```

A single-block message requires both chunk-boundary flags and the root flag. The wrapper combines these with the prepared domain flags while preserving the actual message length.

### 3.2 Partial final-block encoding

**Location:** `src/ffi_sme2.rs` — `hash_messages_raw`

```rust
flags as u64 | (flags_start as u64) << 8 | (flags_end as u64) << 16 | stored << 24 | ((last_len % BLOCK_LEN) as u64) << 40,
```

The declared assembly interface specifies:

```rust
/// 40 to 47 give the last block's length, 1 to 63 (0: 64), its
/// bytes past that length zero.
```

The wrapper's encoding agrees with that declaration.

| Actual final-block length | Encoded length |
|---:|---:|
| 1 | 1 |
| 31 | 31 |
| 63 | 63 |
| 64 | 0 |

### 3.3 Merkle-tree reduction

**Location:** `src/ffi_sme2.rs` — `hash_chunked_messages`

```rust
core::ptr::copy_nonoverlapping(cv(2 * j, i), pair, OUT_LEN);
core::ptr::copy_nonoverlapping(cv(2 * j + 1, i), pair.add(OUT_LEN), OUT_LEN);
```

```rust
if nodes % 2 == 1 {
    core::ptr::copy_nonoverlapping(cv(nodes - 1, 0), cv(parents, 0), GROUP * OUT_LEN);
}
```

```rust
nodes = parents + nodes % 2;
```

These operations implement adjacent left/right CV pairing and promotion of an unpaired rightmost node.

The node-count progression is consistent with BLAKE3 tree construction:

| Initial chunks | Reduction progression before root |
|---:|---|
| 2 | 2 |
| 3 | 3 → 2 |
| 5 | 5 → 3 → 2 |
| 7 | 7 → 4 → 2 |
| 9 | 9 → 5 → 3 → 2 |
| 15 | 15 → 8 → 4 → 2 |

The final compression explicitly introduces `ROOT`:

```rust
let n = ffi::blake3_servil_sme2_hash16_parents_512(pairs, key.as_ptr(), 0, (flags | PARENT | ROOT) as u32, cvs, 1);
```

Intermediate parent compressions omit `ROOT`, as required.

### 3.4 Hybrid chunk partitioning

**Location:** `src/ffi_sme2.rs` — `walk_in`

```rust
let lane_groups = 8 * (n / 144);
let plain_groups = (n - HYBRID_GROUP * lane_groups) / GROUP;
assert_eq!(HYBRID_GROUP * lane_groups + GROUP * plain_groups, n, "SME2 flat walk chunk partition");
```

With `HYBRID_GROUP = 18` and `GROUP = 16`, the accepted subtree sizes produce:

| Chunks | 18-lane groups | 16-lane groups | Total covered |
|---:|---:|---:|---:|
| 32 | 0 | 2 | 32 |
| 64 | 0 | 4 | 64 |
| 128 | 0 | 8 | 128 |
| 256 | 8 | 7 | 256 |
| 512 | 24 | 5 | 512 |
| 1024 | 56 | 1 | 1024 |

All admitted sizes are covered exactly.

### 3.5 XOF output accounting

**Location:** `src/ffi_sme2.rs` — `xof_many`

```rust
let groups = out.len() / (GROUP * crate::BLOCK_LEN);
if groups == 0 {
    return 0;
}
```

```rust
groups * GROUP * crate::BLOCK_LEN
```

The wrapper's return value is consistently expressed in bytes, not blocks or lanes. Each accepted group accounts for exactly 1024 output bytes. Incomplete groups remain the caller's responsibility.

## 4. Verification boundaries

The following properties cannot be established from these two Rust files alone:

| Property | Additional implementation required |
|---|---|
| Actual BLAKE3 compression-round correctness | SME2 and NEON assembly bodies |
| Assembly-level 32-bit low-word counter carry | Chunk and XOF kernel implementations |
| End-to-end 64-bit counter semantics | Upstream counter contracts and kernel implementations |
| XOF seeking and unaligned offsets | Output-reader implementation |
| `Compressor` counter-tweak semantics | `Compressor` implementation |
| Derive-key context processing | Domain construction and key-derivation implementation |
| Complete held-stage parent reduction | `output_common::reduce_held_parents` |
| External descriptor interpretation | `output_common::Input` and consuming assembly |
| Other ISA and operating-system backends | Corresponding platform-specific source files |

The supplied source contains relevant differential and known-answer tests, but their presence is not evidence that they have successfully executed on the stated release or target hardware.

## 5. Partition disposition

**Functional-conformance result:** No confirmed wrong-digest defect in the supplied Rust wrapper logic.

**Security, memory-safety and concurrency disposition:** Not assessed.

**Release certification:** Not established. The external kernels, upstream contracts and execution results remain necessary to establish end-to-end BLAKE3 conformance.