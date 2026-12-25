# Clean-Room Audit — `cr-14-ffi-tier2`

| Attribute | Value |
|---|---|
| Repository | BLAKE3-Servil |
| Release | `v0.21.0` |
| Commit | `db6038ea73c1f6182558020337d558ac26c8bc08` (as supplied) |
| Partition | `cr-14-ffi-tier2` |
| Files reviewed | 3 |
| Review method | Static source inspection |
| Execution testing | Not performed |

I can assess functional correctness, BLAKE3 specification conformance, and interoperability. I cannot conduct vulnerability discovery or provide exploitable failure scenarios. The conclusions below are therefore limited to functional conformance.

## 1. Confirmed functional defects

**No confirmed functional-conformance defects in this partition** within the supplied Rust wrappers and their documented calling contracts.

No severity-rated functional findings are warranted by the supplied source.

## 2. Verified functional invariants

### 2.1. Scalar Tier 2 backend

**File:** `src/ffi_scalar_tier2.rs`

| Invariant | Assessment |
|---|---|
| Whole-block input requirement | Confirmed |
| Output capacity requirement | Confirmed |
| First-block flag application | Confirmed |
| Last-block flag application | Confirmed |
| Single-block combined flags | Confirmed |
| Per-input counter progression | Confirmed |
| Constant counter across blocks of one input | Confirmed |
| Little-endian output serialization | Confirmed |
| Scalar remainder after MVE processing | Confirmed |

The compile-time input constraint explicitly excludes zero-length and partial-block instantiations:

```rust
const { assert!(N > 0 && N % BLOCK_LEN == 0, "hash_many inputs are whole blocks") };
```

The first- and last-block conditions are independent:

```rust
if j == 0 {
    block_flags |= flags_start;
}
if j + 1 == blocks {
    block_flags |= flags_end;
}
```

Consequently, a single 64-byte block receives both supplied boundary flags, while a 1024-byte input receives the start flag on block zero and the end flag on block fifteen.

Counter progression uses the absolute input index, including after vector processing:

```rust
let idx = start + rel;
let input_counter = if increment_counter.yes() { counter.wrapping_add(idx as u64) } else { counter };
```

The counter remains unchanged during the inner block loop, consistent with BLAKE3 chunk compression semantics.

### 2.2. Cortex-M scalar compression

**File:** `src/ffi_cortex_m.rs`  
**Symbols:** `compress_asm`, `compress_in_place_asm`

The compression metadata follows the expected ordering:

```rust
let meta = [counter_lo, counter_hi, u32::from(block_len), u32::from(flags)];
```

Both counter halves are derived from the same 64-bit little-endian representation:

```rust
let cbytes = counter.to_le_bytes();
let counter_lo = u32::from_le_bytes([cbytes[0], cbytes[1], cbytes[2], cbytes[3]]);
let counter_hi = u32::from_le_bytes([cbytes[4], cbytes[5], cbytes[6], cbytes[7]]);
```

The scalar wrapper therefore preserves both counter words, including across the low-word carry boundary.

The narrow compression variants correspond to the following message-word counts:

| Kernel | Message words | Message bytes |
|---|---:|---:|
| `compress8_w16a_thumbv8m` | 4 | 16 |
| `compress8_w36a_thumbv8m` | 9 | 36 |
| `compress8_w48a_thumbv8m` | 12 | 48 |
| `compress8_w64a_thumbv8m` | 16 | 64 |

The wrapper checks the omitted trailing words before selecting a reduced-width scalar kernel.

Actual assembly compression equivalence remains outside the supplied source.

### 2.3. Cortex-M Helium MVE

**File:** `src/ffi_cortex_m.rs`

| Symbol | Functional invariant |
|---|---|
| `compress4_short_mve_at` | Independent low/high counter words for each lane |
| `compress4_short_mve` | Zero counters for ordinary single-block hashing |
| `hash_packed_mve` | Zero-initialized high message words |
| `hash_packed_tweak_mve` | Per-message counter preservation |
| `compress_chains_16_mve` | Per-step wrapping counter advancement |
| `compress_merkle_paths_mve` | Child ordering derived from the current index bit |
| `hash_one_block_mve` | Partial-word masking and combined root flags |
| `hash4_mve` | Per-input counters and block-boundary flags |
| `xof_many` | Consecutive output-block counters and byte-count return |

#### Partial-word handling

The single-block wrapper computes the number of occupied words and masks unused bytes:

```rust
let words = last_len.div_ceil(4);
let tail_rem = last_len % 4;
let tail_mask = if tail_rem == 0 { u32::MAX } else { (1u32 << (tail_rem * 8)) - 1 };
```

The mask is applied to the final occupied word:

```rust
msg4[words - 1][lane] &= tail_mask;
```

This implements the expected little-endian zero-padding representation for partial words.

#### Single-block domain flags

```rust
let root_flags = flags | crate::CHUNK_START | crate::CHUNK_END | crate::ROOT;
```

The supplied mode flags are preserved while the single-block root flags are added.

#### Counter-tweaked compression

The packed tweak path constructs four independent counters:

```rust
let c4 = [counters[idxs[0]], counters[idxs[1]], counters[idxs[2]], counters[idxs[3]]];
```

These are passed to `compress4_short_mve_at` without substitution by zero or implicit lane-index increments.

#### XOF counter progression

```rust
let c0 = counter;
let c1 = counter.wrapping_add(1);
let c2 = counter.wrapping_add(2);
let c3 = counter.wrapping_add(3);
```

Progression after each vector group is based on the number of output blocks actually consumed:

```rust
done += take * BLOCK_LEN;
counter = counter.wrapping_add(take as u64);
```

The wrapper performs arithmetic on complete 64-bit counters before splitting them into low and high words.

### 2.4. RISC-V scalar and RVV

**File:** `src/ffi_riscv.rs`

| Invariant | Assessment |
|---|---|
| Compression reference round count | Confirmed |
| Reference message permutation | Confirmed |
| Reference rotation constants | Confirmed |
| Reference final feed-forward | Confirmed |
| RVV per-input counter calculation | Confirmed |
| RVV block-boundary flag propagation | Confirmed |
| RVV partial-vector processing | Confirmed |
| Scalar remainder counter adjustment | Confirmed |
| Packed single-block zero-counter initialization | Confirmed |
| Partial-word masking | Confirmed |

The test-only Rust reference performs six rounds followed by permutations, then one final round:

```rust
for _ in 0..6 {
    round_fn(&mut state, &m);
    permute(&mut m);
}
round_fn(&mut state, &m);
```

This gives the required seven BLAKE3 compression rounds.

The final feed-forward is:

```rust
for i in 0..8 {
    state[i] ^= state[i + 8];
    state[i + 8] ^= cv[i];
}
```

The RVV batch wrapper calculates each input counter from the absolute input position:

```rust
let input_counter = if increment_counter.yes() { counter.wrapping_add((start + l) as u64) } else { counter };
```

The scalar remainder receives the corresponding adjusted starting counter:

```rust
let input_counter = if increment_counter.yes() { counter.wrapping_add(start as u64) } else { counter };
```

This preserves functional counter continuity across vector and scalar processing.

## 3. Boundary-condition assessment

| Condition | Rust-wrapper behavior |
|---|---|
| Empty ordinary packed message | Backend declines processing by returning `0` |
| Empty counter-tweaked MVE message | Zero-initialized message words with supplied counters |
| Partial final word | Unused bytes masked in single-block batch paths |
| Exact 64-byte message | All sixteen message words retained |
| Exact 1024-byte chunk | Sixteen compression iterations with boundary flags |
| Three-message MVE remainder | Final input duplicated into the unused physical lane; three results emitted |
| One- or two-message MVE short-hash remainder | Left for caller processing |
| RVV remainder of at least two messages | Processed using reduced `vl` |
| Single-message RVV `hash_many` remainder | Delegated to scalar backend |
| 32-bit counter carry | Preserved through 64-bit arithmetic |
| 64-bit counter rollover | Explicit wrapping arithmetic |
| Two- or three-block MVE XOF remainder | Only requested output lanes serialized |
| Single-block MVE XOF remainder | Left for scalar processing |

Returning zero or a partial processed count is consistent with the structure of these backend helpers; completion by their callers cannot be established from this partition alone.

## 4. Verification limitations

Several implementation properties cannot be independently established from these three files.

| Property | Missing implementation or evidence |
|---|---|
| Thumb-2 compression equivalence | `c/blake3_scalar_thumbv8m.S` |
| Helium MVE compression equivalence | `c/blake3_mve_thumbv8m.S` |
| RISC-V scalar compression equivalence | `c/blake3_scalar_riscv64.S` |
| RVV compression equivalence | `c/blake3_rvv_riscv64.S` |
| Formal proof validity | Referenced verification scripts and proof artifacts |
| Hardware feature detection | Platform initialization and dispatch implementation |
| Complete BLAKE3 mode handling | Higher-level hashing and derivation code |
| Complete Merkle tree construction | Higher-level tree reduction implementation |
| Arbitrary-byte XOF seeking | Output-reader implementation |
| Packed-message fallback completion | Calling dispatch and fallback implementation |
| Cross-platform build compatibility | Build configuration and target-specific compilation results |

Comments describing Z3 proofs and QEMU cross-checks are documentation of claimed verification, not independently reproduced verification results.

The supplied RISC-V module contains differential and dispatch tests, but those tests were not executed during this review.

## 5. Final disposition

**Partition:** `cr-14-ffi-tier2`  
**Functional-conformance result:** No confirmed defects in the reviewed Rust-wrapper logic.

The inspected code is consistent with the expected BLAKE3 counter representation, block-boundary flag propagation, little-endian serialization, partial-word padding, vector remainder accounting, and single-block counter-tweak semantics.

This disposition is limited to static functional review. It does not constitute memory-safety certification, side-channel certification, an exploitability assessment, independent assembly verification, or complete release security sign-off.