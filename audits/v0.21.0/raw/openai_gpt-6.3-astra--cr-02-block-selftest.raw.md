# BLAKE3-Servil v0.21.0 — Partition `cr-02-block-selftest`

**Review type:** Functional correctness and BLAKE3 interoperability  
**Commit:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**Files:** `src/block.rs`, `src/self_test.rs`  
**Method:** Static inspection of the supplied source; no compilation or execution.

I can review functional correctness and specification conformance, but I can’t conduct targeted vulnerability discovery or provide exploitable failure scenarios against this implementation.

## 1. Functional conformance review

### `src/block.rs` — Message representation and boundaries

The supplied code implements the following expected message-layout invariants.

| Location | Symbol | Invariant |
|---|---|---|
| `src/block.rs:24–26` | `Block` | Explicit 64-byte alignment and fixed-size byte-array representation. |
| `src/block.rs:47–57` | `Block::from_bytes` | Empty input is accepted independently of alignment; nonempty input requires aligned, whole blocks. |
| `src/block.rs:69–71` | `blocks_per` | Batch storage reserves at least one block per message, including empty messages. |
| `src/block.rs:153–162` | `Blocks::from_mut` | Partial final blocks receive zero padding. |
| `src/block.rs:168–178` | `Blocks::from_zero_padded` | Read-only inputs with nonzero trailing padding are rejected. |
| `src/block.rs:188–196` | `Blocks::from_bytes_zero_padded` | Rounded storage length is calculated using checked arithmetic. |
| `src/block.rs:254–259` | `Blocks::split_last_block` | Exact-block messages retain an active final block of 64 bytes rather than an artificial empty final block. |

**Primary-source evidence:**

```rust
#[repr(C, align(64))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Block(pub [u8; BLOCK_LEN]);
```

```rust
message_len.div_ceil(BLOCK_LEN).max(1)
```

```rust
if rem != 0 {
    blocks[used - 1].0[rem..].fill(0);
}
```

```rust
let used_bytes = len.checked_next_multiple_of(BLOCK_LEN)?;
```

The final-block calculation is:

```rust
let prefix_count = (self.len - 1) / BLOCK_LEN;
let tail_len = (self.len - prefix_count * BLOCK_LEN) as u8;
```

For the documented single-chunk input range, this produces the expected boundary behavior:

| Message length | Active blocks | Prefix blocks | Final active bytes |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1 | 0 | 1 |
| 63 | 1 | 0 | 63 |
| 64 | 1 | 0 | 64 |
| 65 | 2 | 1 | 1 |
| 127 | 2 | 1 | 63 |
| 128 | 2 | 1 | 64 |
| 1023 | 16 | 15 | 63 |
| 1024 | 16 | 15 | 64 |

These calculations agree with the BLAKE3 convention that a nonempty, exact-block-length message has a full final block.

### `src/self_test.rs` — Domain selection

**Location:** `src/self_test.rs:150–166`, `outputs`

The visible call sites select the expected BLAKE3 hashing modes.

| Operation | Initial chaining value | Domain flag |
|---|---|---|
| Ordinary hashing | `crate::IV` | `0` |
| Keyed hashing | Previous output interpreted as little-endian words | `KEYED_HASH` |
| Derivation context | `crate::IV` | `DERIVE_KEY_CONTEXT` |
| Derivation material | Context hash interpreted as little-endian words | `DERIVE_KEY_MATERIAL` |

**Primary-source evidence:**

```rust
let words = |key: &[u8; 32]| crate::platform::words_from_le_bytes_32(key);
```

```rust
Keyed { len } => digest(crate::hash_serial_from(platform, &input[..len], &words(previous), crate::KEYED_HASH, false)),
```

```rust
let context = crate::hash_serial_from(platform, CONTEXT.as_bytes(), crate::IV, crate::DERIVE_KEY_CONTEXT, false);
digest(crate::hash_serial_from(platform, &input[..len], &words(context.as_bytes()), crate::DERIVE_KEY_MATERIAL, false))
```

The two-stage derivation call sequence is consistent with BLAKE3's specified derive-key construction.

This establishes the visible call-site behavior, not the implementation of the underlying compression functions or flag constants.

### `src/self_test.rs` — XOF positioning

**Location:** `src/self_test.rs:177–194`, `xof`

The self-test positions the output reader before consuming output.

**Primary-source evidence:**

```rust
reader.set_position(skip);
reader.fill(out);
out.len()
```

The configured case is:

```rust
(Xof { len: 100, skip: 37, out: 300 }, "extended output from an unaligned position"),
```

This represents the expected byte interval `[37, 337)`, spanning output blocks 0 through 5.

The visible sequencing is consistent with seekable BLAKE3 extended-output semantics.

### `src/self_test.rs` — Reference interoperability

**Location:** `src/self_test.rs:70–77`, `CASES`

The six startup cases cover the following functional operations:

| Case | Input | Operation |
|---:|---|---|
| 0 | 65 bytes | Ordinary hashing |
| 1 | 4161 bytes | Multichunk ordinary hashing |
| 2 | 17 × 64 bytes | Independent-message batch hashing |
| 3 | 100 bytes | Keyed hashing |
| 4 | 64 bytes | Key derivation |
| 5 | 100 bytes | Seekable extended output |

The supplied test module includes a reference comparison against official BLAKE3:

```rust
chain(into(reference), |_, folded| folds.push(folded));
```

```rust
assert!(folds == EXPECTED, "EXPECTED differs from official BLAKE3's; its table:\n{table}");
```

This is a functional interoperability check. The supplied source establishes that the comparison exists; it does not establish that it passed for this commit or any particular target.

## 2. Review disposition

| Category | Disposition |
|---|---|
| Block-count arithmetic | Consistent with documented layout |
| Empty-message representation | Consistent with documented layout |
| Partial-block padding | Consistent with documented layout |
| Exact-block final length | Consistent with BLAKE3 semantics |
| Keyed-mode call-site selection | Consistent with expected domain |
| Derive-key call-site sequencing | Consistent with expected domains |
| XOF seek/fill sequencing | Consistent with expected semantics |
| Official-reference comparison | Present; not executed |
| Underlying compression and tree implementation | Not independently verified |
| Memory-safety and vulnerability assessment | Not performed |
| Concurrency and OS-boundary security assessment | Not performed |
| Cross-platform execution | Not performed |

**Conclusion:** The reviewed message-layout calculations and visible BLAKE3 mode-selection call sites are consistent with their documented functional semantics. This is a limited static conformance review, not a security clearance or a release-level certification of the partition.