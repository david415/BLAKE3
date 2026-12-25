# BLAKE3-Servil — Clean-room conformance review

| Field | Value |
|---|---|
| Partition | `cr-01-core-entry` |
| Requested release | `v0.21.0` |
| Supplied commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Review method | Static inspection of supplied source |
| Execution status | No compilation, execution, or independent repository verification |

I can review functional correctness, BLAKE3 specification conformance, interoperability, and implementation invariants. I can’t conduct the requested exploitable-vulnerability discovery or provide exploit triggers.

## 1. Functional conformance verdict

**No confirmed BLAKE3 functional-conformance defects in the supplied implementation logic.**

This is a partition-scoped conclusion, not a security certification or release-wide approval.

### Invariants verified by source inspection

| Component | Symbol | Result |
|---|---|---|
| BLAKE3 constants | `IV`, `OUT_LEN`, `KEY_LEN`, `BLOCK_LEN`, `CHUNK_LEN` | Consistent with BLAKE3 |
| Domain separation | `CHUNK_START` through `DERIVE_KEY_MATERIAL` | Correct bit assignments |
| Plain hashing | `Domain::plain` | IV and zero mode flags |
| Keyed hashing | `Domain::from_mode` | Selects `KEYED_HASH` |
| Key derivation | `Domain::from_mode` | Both derivation variants select `DERIVE_KEY_MATERIAL` |
| Generic single-chunk hashing | `hash_one_chunk_root` | Correct final-block selection and length handling |
| Parent compression | `compress_parents_parallel` | Adjacent CV pairing, parent flag, constant counter and odd-child preservation |
| SIMD lane rounding | `hash_many_rounded_slow` | Padded outputs discarded rather than returned |
| XOF seeking | `OutputReader::set_position` | Correct quotient/remainder decomposition and cache invalidation |
| XOF output accounting | `OutputReader::fill` | Explicit output-length bound and block-based advancement |
| Digest comparison | `ct::eq_32` | Correct XOR/OR equality reduction in the supplied assembly |
| Hexadecimal conversion | `Hash::to_hex`, `Hash::from_hex` | Correct arithmetic encoding and decoding |
| Inline vector semantics | `StackVec` | Initialized-prefix invariant maintained by the visible mutation operations |

## 2. Primary-source conformance observations

### 2.1 Domain separation

**Location:** `src/lib.rs` — domain flag constants

```rust
pub(crate) const CHUNK_START: u8 = 1 << 0;
pub(crate) const CHUNK_END: u8 = 1 << 1;
const PARENT: u8 = 1 << 2;
pub(crate) const ROOT: u8 = 1 << 3;
pub(crate) const KEYED_HASH: u8 = 1 << 4;
const DERIVE_KEY_CONTEXT: u8 = 1 << 5;
pub(crate) const DERIVE_KEY_MATERIAL: u8 = 1 << 6;
```

All seven assignments agree with the BLAKE3 domain-separation specification.

`Domain::from_mode` also distinguishes keyed hashing from derived-key material hashing using the appropriate mode flags. The actual context-hashing implementation is outside the supplied partition.

### 2.2 Empty, partial and exact-block handling

**Location:** `src/lib.rs` — generic `hash_one_chunk_root`

```rust
let blocks = cmp::max(1, input.len().div_ceil(BLOCK_LEN));
let whole = (blocks - 1) * BLOCK_LEN;
let tail = &input[whole..];
```

The resulting block decomposition is:

| Input bytes | Blocks | Prefix bytes | Final block length |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 1 | 0 | 1 |
| 63 | 1 | 0 | 63 |
| 64 | 1 | 0 | 64 |
| 65 | 2 | 64 | 1 |
| 128 | 2 | 64 | 64 |
| 1023 | 16 | 960 | 63 |
| 1024 | 16 | 960 | 64 |

The final flags are constructed as:

```rust
let last_flags = flags | if blocks == 1 { CHUNK_START } else { 0 } | CHUNK_END | ROOT;
```

This correctly retains a full final block for exact multiples of 64 and represents an empty message using one zero-length final block.

This conclusion concerns the generic implementation shown, not the separate architecture-specific kernels.

### 2.3 Merkle parent construction

**Location:** `src/lib.rs` — `compress_parents_parallel`

```rust
let (parent_blocks, remainder) = child_chaining_values.as_chunks::<BLOCK_LEN>();
let parents_so_far = parent_blocks.len();
let flags = flags | PARENT;
```

The generic parent path supplies:

```rust
0, // Parents always use counter 0.
IncrementCounter::No,
flags,
0, // Parents have no start flags.
0, // Parents have no end flags.
```

An unpaired chaining value is preserved:

```rust
if !remainder.is_empty() {
    out[parents_so_far * OUT_LEN..][..OUT_LEN].copy_from_slice(remainder);
    parents_so_far + 1
}
```

These operations implement the expected local parent-reduction semantics. Verification of the complete tree shape requires the separately implemented tree walk.

### 2.4 XOF positioning and output accounting

**Location:** `src/lib.rs` — `OutputReader`

Seeking uses:

```rust
self.position_within_block = u8::try_from(position % BLOCK_LEN as u64).expect("remainder < 64");
self.inner.counter = position / BLOCK_LEN as u64;
self.cache_valid = false;
```

Position reconstruction uses:

```rust
self.inner.counter * BLOCK_LEN as u64 + self.position_within_block as u64
```

The two expressions are mathematical inverses throughout the representable `u64` byte-position range.

The visible fill implementation additionally enforces the documented output limit:

```rust
assert!(buf.len() as u64 <= self.remaining(), "BLAKE3's output ends at 2^64 - 1 bytes");
```

Whole-block output uses the root domain:

```rust
self.inner.flags | ROOT,
```

The visible cursor bookkeeping is internally consistent, including partial-block consumption and cache invalidation following a seek.

### 2.5 Digest equality

**Location:** `src/ct.rs` — `eq_32`, `eq_32_portable`

The x86-64 and AArch64 implementations combine differences with OR rather than XOR, preserving differences across distinct words.

The portable implementation follows the same mathematical reduction:

```rust
diff |= core::hint::black_box(aw ^ bw);
```

The supplied unit tests cover individual bit differences, multiple-word differences, unaligned operands, aliasing and unequal slice lengths. Their presence is confirmed; their execution is not.

Functional equality correctness does not establish a compiler- and hardware-independent constant-time guarantee.

## 3. Release identification

**Location:** `Cargo.toml:20` — `[package].version`

The supplied manifest states:

```toml
version = "0.20.0+dev"
```

The requested release is `v0.21.0`. The manifest also explicitly documents release-time version generation:

```toml
# tools/gen-ver.py sets X.Y.Z+<commit> here and tags vX.Y.Z+<commit>.
```

Consequently, the supplied source alone does not establish that it corresponds to the final published `v0.21.0` artifact. This is a provenance qualification, **not a confirmed implementation defect**.

## 4. Coverage limitations

The following properties cannot be established from the supplied implementation bodies alone.

| Property | Required implementation not supplied |
|---|---|
| Complete compression-function interoperability | Architecture-specific compression kernels |
| Complete Merkle tree topology | `src/tree.rs` |
| Incremental hashing and finalization | `src/hasher.rs`, `src/incremental.rs` |
| Context-key computation | `src/throughput.rs` |
| XOF block generation | Platform and output implementations |
| Single-block `Compressor` semantics | Tweak and compressor implementations |
| Runtime CPU feature selection | `src/platform.rs` |
| Startup self-test behavior | `src/self_test.rs` |
| Batch and block representation | `src/block.rs`, `src/many.rs`, throughput implementations |
| Multithreaded runtime behavior | `threads` crate implementation |
| Target validation and assembly staging | `build/target.rs`, `build/stage.rs`, `build/asm.rs` |
| Generated build-version provenance | `version/build_version.rs` |

## 5. Final disposition

| Review category | Disposition |
|---|---|
| Functional BLAKE3 conformance of visible logic | No confirmed defects |
| Digest encoding and equality semantics | No confirmed defects |
| XOF cursor arithmetic | No confirmed defects |
| Complete cross-platform interoperability | Not established |
| Release artifact identity | Not established |
| Exploitability and vulnerability assessment | Not performed |
| Release-wide security approval | Not established |

**Partition conclusion:** The supplied core-entry logic is consistent with the examined BLAKE3 functional requirements. No speculative findings have been elevated into confirmed defects. The omitted implementation bodies and absence of executed verification prevent a broader certification.