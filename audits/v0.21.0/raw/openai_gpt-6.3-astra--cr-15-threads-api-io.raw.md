# Audit report — `cr-15-threads-api-io`

| Attribute | Scope |
|---|---|
| Project | BLAKE3-Servil |
| Requested release | `v0.21.0` |
| Supplied commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Partition | `cr-15-threads-api-io` |
| Files supplied | 6 |
| Review method | Static source inspection; no compilation or execution |

I can assess functional correctness, BLAKE3 interface conformance, and interoperability. I cannot conduct targeted vulnerability discovery or provide exploitable memory-safety, side-channel, or concurrency failure scenarios.

## 1. Functional correctness findings

**No confirmed defects in this partition within the functional-correctness scope reviewed.**

The supplied implementations exhibit the following invariants.

### 1.1. XOF reading and seeking

**Location:** `threads/src/wrappers.rs:53–55, 70–95` — `OutputReader::remaining`, `Read::read`, `Seek::seek`

```rust
fn remaining(&self) -> u64 {
    u64::MAX - self.position()
}
```

```rust
let len = usize::try_from(cmp::min(buf.len() as u64, self.remaining())).expect("bounded by buf.len()");
self.fill(&mut buf[..len]);
Ok(len)
```

Verified at the wrapper level:

- Reads are bounded by both the destination length and remaining output.
- The read length becomes zero at position `u64::MAX`.
- Relative seek arithmetic uses `i128`, accommodating the complete combination of `u64` positions and `i64` offsets.
- Negative target positions return `InvalidInput`.
- Positive target positions exceeding `u64::MAX` are clamped.
- End-relative seeking is explicitly rejected.

Actual XOF block generation and counter handling are delegated to the core implementation.

### 1.2. Owned-batch message representation

**Location:** `threads/src/block.rs` — `OwnedBatch::new`, `message_mut`, `messages_mut`, `blocks_mut`

```rust
OwnedBatch { blocks: std::vec![Block::ZERO; blocks], message_len }
```

```rust
&mut Block::bytes_mut(&mut self.blocks[i * per..][..per])[..len]
```

```rust
Block::bytes_mut(&mut self.blocks).chunks_exact_mut(slot).map(move |s| &mut s[..len])
```

The owning batch's ordinary message-writing interfaces expose only the logical message bytes. Whole-block mutation requires a nonzero message length divisible by `BLOCK_LEN`.

The supplied regression tests cover zero-length messages, block boundaries, chunk boundaries, repeated refilling, and preservation of padding.

### 1.3. Packed-message representation

**Location:** `threads/src/block.rs` — `Packed::new`, `Packed<32>::as_blocks`, `Prepared for Packed<N>`

```rust
const FITS: () = assert!(N == 16 || N == 32 || N == 64, "Packed holds messages of 16, 32, or 64 bytes");
```

```rust
let bytes = count.checked_mul(N).expect("Packed byte length overflow");
let lines = bytes.div_ceil(128);
```

```rust
fn message_len(&self) -> usize {
    N
}
#[inline]
fn slot(&self) -> usize {
    N
}
```

The representation consistently distinguishes logical message width from allocation rounding. The packed `Prepared` implementation reports the actual message width rather than the backing allocation's rounded size.

Conversion of 32-byte messages into 64-byte pairs explicitly requires an even message count.

### 1.4. Streaming I/O and recoverable errors

**Location:** `threads/src/io.rs:24–99` — `copy_wide`, `stream_heap`, `fill`

```rust
if n < small.len() || read.is_err() {
    hasher.update(&small[..n]);
    return read;
}
```

```rust
let (filled, read) = fill(reader, &mut buffer[start..]);
let n = start + filled;
hasher.update(&buffer[..n]);
read?;
```

```rust
Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
Err(e) => return (filled, Err(e)),
```

Verified behavior:

- Successfully read bytes are submitted to the hasher before an ordinary I/O error is propagated.
- Interrupted reads are retried.
- Short successful reads are accumulated.
- EOF terminates the current fill operation.
- Promotion from stack storage to heap storage preserves the initial bytes.
- The heap-reading loop resets its starting offset after submitting the accumulated bytes.

The supplied `test_update_reader_keeps_every_byte_across_errors` regression test specifically exercises repeated `WouldBlock` errors and compares the eventual digest against a one-shot hash.

### 1.5. Multithreaded API entry points

**Location:** `threads/src/lib.rs` — `throughput` module

All four supplied multithreaded hashing entry points invoke:

```rust
crate::lanes::require();
```

This occurs before their local dispatch decisions, including serial fallback paths.

The pooled batch entry point additionally checks the complete input/output cardinality before extracting a batch partition:

```rust
assert_eq!(Some(batch.bytes().len()), batch.slot().checked_mul(out.len()), "input holds one slot per output");
```

The collection entry point checks:

```rust
assert_eq!(items.len(), out.len(), "one digest per item");
```

These establish the visible API-level checks. The behavior of `lanes::require()` itself is outside the supplied implementation.

## 2. Release provenance qualification

**Location:** `threads/Cargo.toml:3,16`

The supplied manifest identifies the package as:

```toml
version = "0.20.0+dev"
```

and specifies:

```toml
blake3-servil-core = { version = "=0.20.0+dev", path = ".." }
```

This differs from the requested `v0.21.0` release designation. It may represent a pre-release development snapshot; the supplied files alone do not establish that the release artifact contains identical source.

This is a provenance qualification, not a demonstrated hashing defect. The release tag, manifest, and published artifact should be reconciled before attributing the review to `v0.21.0`.

## 3. Coverage limitations

Several requested properties cannot be established from these six files because their implementations reside elsewhere.

| Property | Assessment from supplied partition |
|---|---|
| XOF wrapper position arithmetic | Reviewed |
| Streaming I/O byte accounting | Reviewed |
| Owned-batch logical padding | Reviewed |
| Packed-message logical layout | Reviewed |
| Multithreaded API entry checks | Reviewed at call sites |
| BLAKE3 domain-separation flags | Delegated to core |
| Compression counter carry semantics | Delegated to core |
| Merkle-tree CV pairing | Delegated to core and pool implementation |
| XOF output-block generation | Delegated to core |
| `Compressor` semantics | Re-export only |
| CPU feature detection and ISA selection | Implementation not supplied |
| Worker initialization and scheduling | Implementation not supplied |
| Pipeline implementation | Implementation not supplied |

The presence of regression-test source is evidence of intended coverage, **not evidence that those tests passed**. No executable test results were supplied or independently obtained.

## 4. Final disposition

| Category | Result |
|---|---|
| Confirmed functional-correctness defects | **0** |
| Functional review disposition | No confirmed defects in the reviewed behavior |
| Full cryptographic conformance | Not established |
| Security and exploitability assessment | Not performed |
| Release identity | Requires reconciliation |

**Conclusion:** The supplied API wrappers, batch representations, XOF cursor operations, and streaming I/O logic are internally consistent within the functional scope reviewed. This conclusion does not constitute a security certification or a full BLAKE3 conformance certification of the underlying implementation.