# BLAKE3-Servil — Clean-Room Review

| Field | Value |
|---|---|
| Release | `v0.21.0` |
| Partition | `cr-16-threads-sync` |
| Commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Files supplied | 5 |
| Review method | Static source inspection |

I can review ordinary functional correctness and implementation invariants, but I can’t conduct targeted vulnerability discovery or provide concrete exploitation triggers and failure interleavings for this release.

## Functional correctness observations

The following are positive, locally verifiable properties of the supplied source, rather than security findings.

### 1. `threads/src/park.rs` — `split`

**Invariant:** Wake-budget arithmetic preserves the requested total without exceeding the immediate fan-out limit.

```rust
let now = need.min(fanout);
(now, need - now)
```

For every representable `usize` input:

- `now <= fanout`
- `now <= need`
- `now + later == need`
- Subtraction cannot underflow.

### 2. `threads/src/finish.rs` — `Finish::finished_count`

**Invariant:** The accessor excludes the sleeping-status flag from its returned count.

```rust
pub(crate) const SLEEPING: usize = 1 << (usize::BITS - 1);
```

```rust
self.state.load() & !SLEEPING
```

The mask selects the lower `usize::BITS - 1` bits independently of the platform's pointer width.

### 3. `threads/src/pipeline_wire.rs` — `IndexRing`

**Invariant:** The ring's representational capacity bound permits single-subtraction index normalization.

```rust
assert!(cap <= (u32::MAX / 2) as usize, "IndexRing capacity fits u32 half-range");
```

```rust
let mut idx = self.head as usize + len;
if idx >= cap {
    idx -= cap;
}
```

Given the ring's maintained bounds `head < cap` and `len < cap` during insertion, the intermediate index is below twice the capacity. One subtraction therefore suffices to normalize it.

### 4. `threads/src/pipeline_wire.rs` — `RoomRefword`

**Invariant:** Closing status and credit extraction use complementary bit masks.

```rust
(self.0 & ROOM_CLOSING_BIT) != 0
```

```rust
self.0 & !ROOM_CLOSING_BIT
```

These accessors provide disjoint views of the status bit and numeric credit field.

### 5. `threads/src/pipeline_wire.rs` — `ActionExec`

**Invariant:** All four combinations of the two execution-mode flags have distinct representations.

| `custom` | `sme2` | Representation |
|---|---|---|
| `false` | `false` | `Default` |
| `true` | `false` | `Custom` |
| `false` | `true` | `Sme2Default` |
| `true` | `true` | `Sme2Custom` |

The `is_custom()` and `is_sme2()` accessors agree with this construction.

### 6. `threads/src/pipeline_wire.rs` — `ActionArg`

**Invariant:** The documented payload layout separates the action kind, index, and secondary payload.

| Bits | Field |
|---|---|
| 63 | SME2 execution flag, assuming the imported constant matches its documented value |
| 62–61 | Action kind |
| 60–32 | 29-bit primary index |
| 31–0 | Secondary payload |

The primary index and multi-piece index have explicit representational bounds:

```rust
assert!(piece < MULTI_CUSTOM_BIT, "multi piece index overlaps custom flag");
```

```rust
assert!(a <= Self::MAX_A, "action index exceeds 29-bit field");
```

Both are release-build assertions rather than debug-only assertions.

## Scope limitations

The supplied partition does not contain the implementations necessary to establish the following end-to-end properties:

| Requested property | Coverage in supplied files |
|---|---|
| BLAKE3 compression and domain flags | Not present |
| Chunk boundaries and Merkle construction | Not present |
| XOF seeking and counter semantics | Not present |
| Secret-key independence | No key-processing implementation present |
| ISA dispatch and platform implementations | Not present |
| Atomic wrapper implementations | Imported from other modules |
| Pipeline and room ownership lifecycle | Only supporting representations present |
| Shuttle model execution | Test harnesses not supplied or executed |

## Conclusion

The local arithmetic, masking, and representation invariants described above are consistent with their documented purposes.

**Security-audit verdict: Not issued.** These observations do not establish the absence of exploitable defects, undefined behavior, concurrency failures, or cryptographic nonconformance. Accordingly, reporting **“No confirmed defects in this partition”** as a completed security-audit verdict would overstate the scope of this review.