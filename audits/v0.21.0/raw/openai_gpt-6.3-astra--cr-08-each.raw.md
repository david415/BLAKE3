# BLAKE3-Servil v0.21.0 — Clean-Room Review

**Partition:** `cr-08-each`  
**File:** `src/each.rs`  
**Commit:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**Review method:** Static inspection of the supplied source.

I can assess functional BLAKE3 specification conformance and interoperability, but I can’t conduct targeted vulnerability discovery or provide exploit triggers against this implementation.

## 1. Functional conformance verdict

**No confirmed defects in this partition** within the functional-conformance scope reviewed below.

This verdict applies to the visible batching, message scheduling, counter assignment, domain-flag composition, and Merkle reduction logic. It is not a security clearance or a certification of the external implementations invoked by this file.

## 2. BLAKE3 functional invariants reviewed

| Invariant | Relevant symbols | Assessment |
|---|---|---|
| Empty-message handling | `by_blocks_at_once` | Consistent |
| Partial final blocks | `by_blocks_at_once` | Consistent |
| Exact 64-byte boundaries | `by_blocks_at_once` | Consistent |
| Exact 1,024-byte boundaries | `hash_by_blocks`, `hash_each_on` | Consistent |
| Single-chunk domain flags | `hash_by_blocks` | Consistent |
| Non-root partial-chunk flags | `hash_each_middle_wave` | Consistent |
| Independent-message chunk counters | `hash_each_middle_wave` | Consistent |
| Consecutive staged-chunk counters | `hash_cohort_on` | Consistent at the call site |
| Parent counter and flags | `hash_cohort_on`, `hash_each_middle_wave` | Consistent |
| Odd-width Merkle reduction | `hash_each_middle_wave` | Consistent |
| Root-domain separation | `hash_each_middle_wave`, `root` | Consistent |
| Digest-to-message correspondence | `hash_each_on`, `hash_each_middle_wave` | Consistent |
| Per-hasher piece ordering | `update_turn`, `gather`, `drain` | Consistent under normal execution |
| Finalization index validation | `finalize_each` | Consistent |

### 2.1. Final-block partitioning

**Location:** `src/each.rs` — `by_blocks_at_once`

**Primary-source evidence:**

```rust
let whole = |item: &I| item.bytes().len().saturating_sub(1) / crate::BLOCK_LEN;
```

```rust
let last = item.bytes().len() - k * crate::BLOCK_LEN;
let start = if k == 0 { CHUNK_START } else { 0 };
```

The calculation reserves the final block for final compression, including when the message length is an exact multiple of 64 bytes.

| Message length | Prefix blocks (`k`) | Final-block length |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 0 | 1 |
| 63 | 0 | 63 |
| 64 | 0 | 64 |
| 65 | 1 | 1 |
| 127 | 1 | 63 |
| 128 | 1 | 64 |
| 1,023 | 15 | 63 |
| 1,024 | 15 | 64 |

These values agree with BLAKE3's final-block semantics. Exact-block messages do not acquire an additional empty final block.

### 2.2. Single-chunk versus non-root chunk flags

**Locations:** `src/each.rs` — `hash_by_blocks`, `hash_each_middle_wave`

**Primary-source evidence:**

```rust
hash_chunks_by_blocks(items, key, 0, flags, CHUNK_END | crate::ROOT, out, platform);
```

```rust
hash_chunks_by_blocks(slices, key, c as u64, flags, CHUNK_END, &mut digests[..slices.len()], platform);
```

The two call sites distinguish complete single-chunk messages from partial final chunks belonging to multi-chunk messages.

- A complete single-chunk message receives `CHUNK_END | ROOT`.
- A partial non-root chunk receives `CHUNK_END`, without `ROOT`.
- The underlying mode flags are forwarded in both cases.
- The final compression includes `CHUNK_START` when no prefix block has already been compressed.

This is consistent with BLAKE3 domain separation.

### 2.3. Chunk counter assignment

**Locations:** `src/each.rs` — `hash_each_middle_wave`, `hash_cohort_on`

**Primary-source evidence:**

```rust
round_platform.hash_many(refs, key, k as u64, IncrementCounter::No, flags, CHUNK_START, CHUNK_END, lanes);
```

For independent messages sharing a SIMD round, every lane represents chunk number `k` of its respective message. Consequently, the counter must remain identical across lanes.

Conversely, consecutive chunks belonging to a single staged message use:

```rust
platform.hash_many(
    &refs[k * ALONE_CHUNKS..(k + 1) * ALONE_CHUNKS],
    &key,
    counter,
    IncrementCounter::Yes,
    flags,
    CHUNK_START,
    CHUNK_END,
    level[k * ALONE_CHUNKS..(k + 1) * ALONE_CHUNKS].as_flattened_mut(),
);
```

The distinction between fixed and incrementing counters is correct at these call sites.

Actual low-word carry propagation and the implementation of 64-bit counter arithmetic reside outside this partition.

### 2.4. Merkle parent pairing and odd-node preservation

**Location:** `src/each.rs` — `hash_each_middle_wave`

**Primary-source evidence:**

```rust
let parent_flags = flags | crate::PARENT;
let parent_rounds = usize::BITS - (max_chunks - 1).leading_zeros() - 1;
```

```rust
let n = ((chunks - 1) >> round) + 1;
if n <= 2 {
    continue;
}
```

```rust
for j in 0..(n / 2) {
    jobs.push((at + 2 * j, at + j));
```

```rust
if (n & 1) == 1 {
    let pairs = n / 2;
    cvs[at + pairs] = cvs[at + 2 * pairs];
}
```

The reduction pairs adjacent chaining values from left to right and preserves an unpaired rightmost chaining value.

Representative reductions are:

| Initial chunk count | Non-root reduction sequence | Root inputs |
|---:|---|---:|
| 2 | None | 2 |
| 3 | 3 → 2 | 2 |
| 4 | 4 → 2 | 2 |
| 5 | 5 → 3 → 2 | 2 |
| 6 | 6 → 3 → 2 | 2 |
| 7 | 7 → 4 → 2 | 2 |
| 8 | 8 → 4 → 2 | 2 |
| 9 | 9 → 5 → 3 → 2 | 2 |
| 15 | 15 → 8 → 4 → 2 | 2 |

Stopping ordinary parent reduction at two remaining CVs preserves the final parent block for root compression.

### 2.5. Parent and root domain separation

**Location:** `src/each.rs` — `hash_each_middle_wave`

**Primary-source evidence:**

```rust
round_platform.hash_many(&refs, key, 0, IncrementCounter::No, parent_flags, 0, 0, &mut lane_out[..refs.len() * OUT_LEN]);
```

```rust
let root_flags = flags | crate::PARENT | crate::ROOT;
```

```rust
round_platform.hash_many(&refs, key, 0, IncrementCounter::No, root_flags, 0, 0, &mut lane_out[..refs.len() * OUT_LEN]);
```

The visible parent compression calls use:

- Counter zero.
- No counter increment between independent parent blocks.
- `PARENT` for intermediate parents.
- `PARENT | ROOT` for final parent compression.
- No additional chunk-start or chunk-end flags.
- Preservation of the underlying mode flags.

These assignments agree with BLAKE3 parent-node semantics for the fixed-length digest operation.

### 2.6. Full staged-group reduction

**Locations:** `src/each.rs` — `hash_cohort_on`, `commit_held_groups`

**Primary-source evidence:**

```rust
const ALONE_CHUNKS: usize = 16;
```

```rust
core::mem::swap(&mut level, &mut next);
per /= 2;
```

```rust
if counter == 0 {
    result.copy_from_slice(next[2 * k..2 * k + 2].as_flattened());
} else {
    result[..OUT_LEN].copy_from_slice(&level[k]);
}
```

A 16-chunk stage undergoes four parent reductions:

```text
16 → 8 → 4 → 2 → 1
```

After four swaps, `level` contains the reduced subtree CV, while `next` retains the two immediately preceding child CVs.

The counter-zero branch preserves those two child CVs, allowing the receiving hasher to distinguish a potential final root from an ordinary subtree. The nonzero-counter branch supplies the reduced subtree CV.

The visible buffer selection is consistent with the documented staging representation.

## 3. Collection and API semantics

### 3.1. Per-hasher input ordering

**Locations:** `src/each.rs` — `update_turn`, `gather`, `drain`

**Primary-source evidence:**

```rust
if turn.hashers[i].held_group().is_some() {
    turn.waiting.push((i, bytes));
    continue;
}
```

```rust
if !rest.is_empty() {
    waiting.push((i, rest));
}
```

```rust
let batch = core::mem::take(waiting);
for &(i, bytes) in &batch {
```

Under normal execution, a remainder and subsequent pieces belonging to the same held hasher enter the waiting list in caller order. The drain processes that list in order.

The visible scheduling logic is consistent with the documented equivalence to sequential per-hasher updates.

### 3.2. Finalization preflight

**Location:** `src/each.rs` — `finalize_each`

**Primary-source evidence:**

```rust
assert_eq!(which.len(), out.len(), "one digest per message named");
```

```rust
for &i in which {
    assert!(i < marked.hashers.len(), "finalize_each names hasher {i} of {}", marked.hashers.len());
    assert!(!marked.hashers[i].mark_finishing(), "each finalized index is distinct");
    marked.count += 1;
}
```

The visible implementation performs output-length validation, index validation, and duplicate detection before beginning digest production.

The finalization paths also explicitly handle empty and singleton selections separately from multi-hasher dispatch.

## 4. Existing functional regression coverage

The supplied source includes relevant differential and boundary tests.

| Test | Functional behavior covered |
|---|---|
| `test_hash_each_matches_hash_with` | Block and chunk boundaries across all three modes |
| `hash_each_multi_wave_matches_single_message_hashes` | Multiple bounded collection waves |
| `hash_each_middle_all_chunk_counts_partial_tails_and_modes` | Middle-sized messages, partial chunks, parent rounds |
| `test_update_each` | Interleaved updates of heterogeneous lengths |
| `messages_fed_by_turns_finish_together_and_reset` | Batched finalization and reset |
| `test_update_each_holds_groups_together` | Staged groups at different chunk counters |
| `held_workspace_preserves_distinct_message_rows` | Digest correspondence across multiple staged messages |
| `a_refused_finalize_each_preserves_length_hints` | Finalization rejection semantics |
| `test_held_key_groups_take_one_partition_pass` | Differential digest and XOF output comparisons |
| `a_sized_table_of_whole_block_messages_takes_the_sme2_message_kernel` | AArch64 whole-block dispatch and digest equivalence |

**Evidence qualification:** These tests are present in the supplied source. They were not compiled or executed as part of this review. Their presence does not establish that they pass on any particular target.

## 5. Verification boundaries

The following properties cannot be independently established from `src/each.rs` alone:

| Property | Required implementation evidence |
|---|---|
| Actual compression-round correctness | Platform-specific compression implementations |
| Mode-key derivation and domain constants | `Mode::key`, domain construction, flag definitions |
| 64-bit counter carry propagation | Underlying `hash_many` implementations |
| Maximum-message-length enforcement | `Hasher` and staging implementation |
| XOF output and seeking semantics | Output-reader implementation |
| Single-block `Compressor` semantics | `Compressor` implementation |
| Final-block padding representation | `Blocks` implementation |
| Architecture-specific digest equivalence | SIMD and FFI kernel implementations |
| Initialization semantics | Platform detection and initialization implementations |

Memory-safety certification, vulnerability discovery, timing-side-channel analysis, and concurrency-security assessment are not included in this functional-conformance verdict.

## 6. Final disposition

| Category | Result |
|---|---|
| Visible BLAKE3 flag composition | Consistent |
| Visible chunk counter assignment | Consistent |
| Block and chunk boundary handling | Consistent |
| Merkle tree construction | Consistent |
| Collection scheduling under normal execution | Consistent |
| Functional defect findings | **0 confirmed** |
| Runtime differential testing | Not executed |
| Independent security certification | Not performed |
| Release-wide approval | Not established |

**No confirmed defects in this partition within the reviewed functional-conformance scope.** No corrective source changes are recommended on the basis of those checks alone.