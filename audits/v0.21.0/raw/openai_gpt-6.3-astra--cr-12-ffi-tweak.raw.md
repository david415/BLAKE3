# BLAKE3-Servil v0.21.0 — `cr-12-ffi-tweak`

**Commit:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**File:** `src/ffi_tweak.rs` (1,915 lines)  
**Review method:** Static source inspection of the supplied partition.

I can review functional correctness, specification conformance, interoperability, and build portability. I can’t conduct vulnerability discovery, identify exploitable security weaknesses, or provide exploit triggers. The following report is limited to the permitted review scope.

## 1. Confirmed portability finding

### F-01 — Merkle FFI layout assertions require 64-bit pointers without corresponding configuration guards

**Severity:** Low — build portability  
**Location:**
- `src/ffi_tweak.rs:883–911` — `MerkleBatchArgs` and associated compile-time assertions.
- `src/ffi_tweak.rs:914–938` — `MerklePathArgs` and associated compile-time assertions.

**Concrete failure condition:**

Compiling this module for an architecture that satisfies `target_arch = "x86_64"` or `target_arch = "aarch64"` but uses 32-bit pointers, such as `x86_64-unknown-linux-gnux32`.

The configuration predicates select the FFI structures based on architecture alone. Their compile-time layout assertions, however, require eight-byte pointers.

For example, `MerkleBatchArgs` contains six pointers followed by four `u64` fields:

| Layout property | Required layout | x32 layout |
|---|---:|---:|
| Pointer width | 8 bytes | 4 bytes |
| `indices` offset | 8 | 4 |
| `record_stride_bytes` offset | 48 | 24 |
| Structure size | 80 | 56 |

Consequently, constant evaluation rejects the structure layout on that target. This is a compile-time failure, not an observed incorrect digest or runtime failure.

**Primary-source evidence:**

`src/ffi_tweak.rs:883–896`:

```rust
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[repr(C)]
struct MerkleBatchArgs {
    records: *const u8,
    indices: *const u32,
    leaf_counters: *const u64,
    node_base_ctrs: *const u64,
    key: *const u32,
    out: *mut u8,
    record_stride_bytes: u64,
    height: u64,
    level_stride: u64,
    flags: u64,
}
```

`src/ffi_tweak.rs:898–902`:

```rust
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const _: () = {
    assert!(core::mem::size_of::<MerkleBatchArgs>() == 80);
    assert!(core::mem::offset_of!(MerkleBatchArgs, records) == 0);
    assert!(core::mem::offset_of!(MerkleBatchArgs, indices) == 8);
```

`src/ffi_tweak.rs:927–931`:

```rust
#[cfg(target_arch = "x86_64")]
const _: () = {
    assert!(core::mem::size_of::<MerklePathArgs>() == 64);
    assert!(core::mem::offset_of!(MerklePathArgs, leaf_out) == 0);
    assert!(core::mem::offset_of!(MerklePathArgs, auth_path) == 8);
```

**Recommended fix:**

Explicitly restrict these fixed-layout FFI backends to configurations with 64-bit pointers, consistently applying the restriction to their declarations, dispatch paths, and assembly build selection.

For example:

```rust
#[cfg(all(
    any(target_arch = "x86_64", target_arch = "aarch64"),
    target_pointer_width = "64"
))]
```

Retain the existing layout assertions. Select a compatible portable implementation for other pointer widths, or explicitly document unsupported ABIs.

**Qualification:** The supplied partition establishes the layout incompatibility, but does not establish whether the release officially supports ILP32 ABIs on these architectures. If they are deliberately excluded by the project’s supported-target policy, this is an existing platform limitation rather than a release regression.

---

## 2. Functional and cryptographic-conformance review

**No confirmed wrong-digest defect in the supplied Rust dispatch and scalar logic.**

The following invariants are consistent with the documented single-block counter-tweak semantics.

| Area | Location | Static inspection result |
|---|---|---|
| Root-domain flags | `18–20` | Preserves incoming mode flags and adds `CHUNK_START`, `CHUNK_END`, and `ROOT`. |
| Sequential counters | `25–33` | Computes segment starting counters using explicit wrapping addition. |
| Fixed-input tiling | `130–150` | Materializes consecutive counters and passes matching input, counter, and output lengths. |
| Single-block input lengths | `154–187` | Enforces the 64-byte maximum and dispatches specialized lengths separately. |
| Empty output ranges | `164–166`, `615–617` | Returns before performing compression. |
| Strided chain identity | `440–447` | Zero steps copy the initial states unchanged. |
| Strided counter semantics | `449–476` | Uses wrapping lane arithmetic and accounts for the complete step span when selecting segments. |
| Arbitrary chain identity | `779–787` | Zero steps preserve the original lane states. |
| Scalar chain advancement | `870–878` | Advances the 64-bit counter once per compression using wrapping addition. |
| Scalar Merkle ordering | `1049–1058`, `1139–1150` | Orders siblings using the current index parity and derives the parent index before calculating its counter. |
| Empty authentication paths | `1079–1081` | Returns the supplied leaf unchanged. |
| Batched Merkle dimensions | `1170–1182` | Validates corresponding lane counts and calculates the required record extent using checked arithmetic. |

### Domain separation

`src/ffi_tweak.rs:18–20`:

```rust
fn tweak_root_flags<const OUT: usize>(flags: u8) -> u32 {
    u32::from(flags | CHUNK_START | CHUNK_END | ROOT) | if OUT == 16 { PACKED_TRUNC16_BIT } else { 0 }
}
```

The visible flag composition is consistent with a single-block root-output operation. Incoming mode bits are preserved.

The custom 16-byte Merkle authentication-path operation should not be conflated with BLAKE3's native 64-byte parent-CV compression. Its reference implementation constructs a 32-byte message from two 16-byte nodes and applies the counter-tweaked single-block operation. The absence of `PARENT` in that operation is therefore not, by itself, a conformance defect.

### Counter arithmetic

`src/ffi_tweak.rs:457–460`:

```rust
let cur_ctr = start_counter.wrapping_add((offset as u64).wrapping_mul(u64::from(lane_stride)));
let lo = cur_ctr & 0xFFFF_FFFF;
let step_span = u64::from(steps - 1);
let fits_u32 = can_strided_kernel && lo + step_span <= u64::from(u32::MAX);
```

These expressions are consistent with the documented modulo-\(2^{64}\) lane-counter arithmetic. The zero-step case returns before evaluating `steps - 1`.

### Merkle pairing

`src/ffi_tweak.rs:1147–1150`:

```rust
idx >>= 1;
let ctr = level_base.wrapping_add(u64::from(idx));
level_base = level_base.wrapping_add(level_stride);
node = compress_one_at::<16>(&pair, ctr, key, flags, platform);
```

The parent index is calculated before constructing the parent counter. This agrees with the supplied reference walker.

---

## 3. Existing conformance-test coverage

The partition contains six test functions covering relevant functional behavior.

| Test location | Coverage represented in source |
|---|---|
| `1445–1513` | Keyed XOF interoperability, fixed-input ranges, counter wrapping, arbitrary chains |
| `1516–1553` | Strided chains, zero stride, zero steps, low-word carry boundaries |
| `1556–1583` | Sequential 32-byte input batches and counter boundaries |
| `1586–1682` | Empty-input ranges, sequential batches, architecture-specific dispatch |
| `1685–1898` | Merkle path ordering, batch dimensions, optional leaf hashing, multiple heights and strides |
| `1901–1914` | Single-lane Merkle records with an unused maximum-sized stride |

The official keyed-XOF comparison is particularly relevant.

`src/ffi_tweak.rs:1460–1468`:

```rust
let boundary_t = (1u64 << 58) - 1;
let got = th.compress_at(&input, boundary_t);
let mut xof = blake3::Hasher::new_keyed(&key);
xof.update(&input);
let mut reader = xof.finalize_xof();
reader.set_position(boundary_t * 64);
let mut xof_out = [0u8; 32];
reader.fill(&mut xof_out);
assert_eq!(*got.as_bytes(), xof_out, "compress_at boundary t=2^58-1 len={len}");
```

This checks the correspondence between the single-block counter tweak and the standard keyed XOF at the final 64-byte-aligned position representable by a `u64` byte offset.

**These tests were inspected, not executed.** Their presence establishes intended coverage rather than a passing test result.

---

## 4. Verification boundaries

The supplied partition delegates substantial functionality to components whose implementations are not included:

- `crate::ffi_packed`, including `compress_one_at`, `compress_many_at_on`, `non_wrap_u32_len`, and packed dispatch helpers.
- Native AVX-512, AVX2, SSE4.1, NEON, and SME2 kernel implementations.
- Cortex-M MVE implementations.
- Platform detection and initialization.
- The public `Compressor` implementation.
- Standard multi-chunk BLAKE3 tree construction and XOF reader implementations.

Consequently, the Rust dispatch logic alone cannot establish end-to-end cryptographic interoperability across every backend. The partition also does not implement the concurrency, TLS, synchronization, or process-lifecycle machinery listed in the requested scope.

## 5. Summary

| Classification | Result |
|---|---|
| Confirmed build-portability incompatibilities | **1 Low**, subject to supported-target policy |
| Confirmed functional wrong-digest defects in inspected Rust logic | **0** |
| Runtime tests executed | None |
| Native kernel conformance | Not independently verified |
| Security and exploitability assessment | Not performed |

**Functional conclusion:** The supplied Rust-level implementation is internally consistent with the documented counter-tweaked single-block and custom Merkle-path semantics in the inspected areas. The identified portability limitation concerns fixed-width FFI structure layouts on non-LP64 targets. This conclusion is not an end-to-end security certification or release sign-off.