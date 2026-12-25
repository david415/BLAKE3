# Clean-room review — `cr-17-threads-pipeline`

| Field | Value |
|---|---|
| Project | BLAKE3-Servil |
| Release | `v0.21.0` |
| Commit (as supplied) | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Partition | `cr-17-threads-pipeline` |
| File | `threads/src/pipeline.rs` |
| Method | Static source review; no compilation or runtime testing |

I can review functional BLAKE3 conformance and implementation invariants. I can’t conduct targeted vulnerability discovery or provide exploitable memory-safety defects, attack triggers, or adversarial concurrency interleavings for this repository.

## 1. Functional BLAKE3 conformance

**No confirmed functional digest defect in the reviewed pipeline composition logic.** This is a limited conclusion, not a security clearance for the partition.

### 1.1 Empty-message handling

**Location:** `threads/src/pipeline.rs` — `Pipeline::end_slow`

**Primary-source evidence:**

```rust
SlotKind::OpenEmpty { .. } => {
    let empty_hash = self.storage().tree_for(s, self.slots[s].mode != SlotMode::Default).hash(&[]);
```

An uncommitted empty message is hashed through the selected `TreeHasher`, rather than synthesized from a zeroed chaining value or treated as an absent message.

The underlying implementation of empty-input compression is outside this file.

### 1.2 Single-room root preservation

**Location:** `threads/src/pipeline.rs` — `PipeStorage::run_room_piece`, `Pipeline::drain_pieces`

**Primary-source evidence:**

```rust
let value = if index == 0 {
    RoomValue::First(blake3_servil_core::__private::tree_subtree_halves(&tree, ROOM_LEVEL, index, bytes))
```

```rust
RoomValue::First([left, right]) => tree.root_hash(&left, &right.into(), rs.len),
```

The first full room preserves both child chaining values. Consequently, when that room constitutes the entire message, the pipeline retains the inputs necessary for root finalization rather than incorrectly treating an already-compressed subtree CV as the digest.

When additional rooms follow, the first room is reduced through the ordinary parent operation:

```rust
RoomValue::First([left, right]) => tree.parent_cv(&left, &right),
```

This distinction is consistent with BLAKE3's separation of root output from intermediate chaining values.

### 1.3 Merkle-tree pairing and final folding

**Location:** `threads/src/pipeline.rs` — `merge_pieces`, `push_piece`, `finish_pieces`

**Primary-source evidence:**

```rust
let merges = used.saturating_sub(count.count_ones() as usize);
for _ in 0..merges {
    stack[used - 2] = tree.parent_cv(&stack[used - 2], &stack[used - 1]);
    used -= 1;
}
```

```rust
for left in rest.iter().rev() {
    last = tree.last_parent_cv(left, &last);
}
tree.root_hash(first, &last, len)
```

The implementation performs lazy merging according to the population count of completed equal-sized pieces. Finalization folds the remaining right-edge subtrees from right to left, reserving the leftmost subtree for root finalization.

The resulting composition is consistent with the expected binary tree structure:

| Total pieces | Expected root partition, in pieces |
|---:|---:|
| 2 | 1 + 1 |
| 3 | 2 + 1 |
| 4 | 2 + 2 |
| 5 | 4 + 1 |
| 7 | 4 + 3 |
| 8 | 4 + 4 |
| 9 | 8 + 1 |
| 64 | 32 + 32 |

The correctness of the underlying CV compression operations remains dependent on `TreeHasher`.

### 1.4 Partial final pieces and chunk indexing

**Location:** `threads/src/pipeline.rs` — `PipeStorage::run_multi_piece`

**Primary-source evidence:**

```rust
let bytes = input.chunks(CHUNK_LEN << level).nth(piece_idx).expect("a piece within its message");
```

```rust
let value = tree.last_cv((piece_idx as u64) << level, bytes);
```

```rust
let value = tree.subtree_cv(level, piece_idx as u64, bytes);
```

The pipeline distinguishes the final piece from preceding complete subtrees. It computes the final piece's starting chunk index in `u64` units, using the subtree level.

The corresponding room-streaming path uses the same indexing convention:

```rust
RoomValue::Last(tree.last_cv(index << ROOM_LEVEL, bytes))
```

No discrepancy is evident between these two composition paths, assuming the documented counter conventions of the external tree primitives.

### 1.5 Zero-byte terminal commit

**Location:** `threads/src/pipeline.rs` — `Pipeline::commit_multi`

**Primary-source evidence:**

```rust
*sealed = true;
```

```rust
if written == 0 {
    return;
}
```

After preceding full rooms, a zero-byte terminal commit seals the message without introducing an additional empty subtree. This preserves the digest equivalence between ending immediately after a full-room commit and making an explicit zero-byte terminal commit before ending.

### 1.6 Message-mode selection

**Location:** `threads/src/pipeline.rs` — `Pipeline::message_with`, `Pipeline::push_member`

**Primary-source evidence:**

```rust
let slot_mode = if matches!(mode, Mode::Plain) { SlotMode::Plain } else { SlotMode::Custom };
```

```rust
if self.open_group.is_some() && (self.local_batch != batch || self.local_group_mode != slot_mode || solo_sme2_room) {
    self.publish_open();
}
```

The visible grouping mechanism distinguishes public mode provenance and batch shape. These expressions do not compare secret key bytes for equality.

This observation is limited to the displayed scheduling logic; it does not constitute a constant-time certification of the external hashing or SIMD implementations.

## 2. Conformance coverage limitations

The following properties cannot be independently established from the supplied file alone.

| Property | Missing implementation or evidence |
|---|---|
| `CHUNK_START`, `CHUNK_END`, `PARENT`, `ROOT` | Underlying compression and tree primitives |
| `KEYED_HASH`, `DERIVE_KEY_CONTEXT`, `DERIVE_KEY_MATERIAL` | Mode preparation and compression implementation |
| Low-word counter carry | Compression kernels and backend-specific counter construction |
| XOF seeking and output offsets | XOF implementation |
| `Compressor` counter-tweak semantics | `Compressor` implementation |
| Batch padding and slot interpretation | `Prepared`, `assert_slots`, `part_from_checked_slots` |
| SIMD digest equivalence | Backend implementations |
| Initialization and platform availability | Pool initialization and platform-dispatch modules |

## 3. Recommended functional regression coverage

For release qualification, compare every applicable submission path against an independent, established BLAKE3 implementation and official known-answer vectors.

| Test dimension | Cases |
|---|---|
| Block boundaries | 0, 1, 63, 64, 65 bytes |
| Chunk boundaries | 1023, 1024, 1025 bytes |
| Room boundaries | 65535, 65536, 65537 bytes |
| Tree boundaries | 2, 3, 4, 5, 7, 8, 9, 63, 64, 65 complete chunks |
| Submission paths | Room streaming, owned, lent, batch |
| Modes | Plain, keyed, derive-key |
| Length hints | Absent, exact, underestimated, overestimated |
| Execution modes | Caller-only and pooled |
| Finalization | Immediate end and explicit zero-byte terminal commit |

The acceptance criterion should be byte-for-byte digest equality across equivalent message representations, independent of scheduling and length hints.

## Disposition

- **Functional digest composition:** No confirmed defect identified in the reviewed logic.
- **Full cryptographic conformance:** Not established from this partition alone.
- **Security, memory-safety, and concurrency vulnerability assessment:** Not performed.
- **Runtime and cross-platform validation:** Not performed.

A partition-wide **“No confirmed defects in this partition”** verdict would overstate the scope of this review.