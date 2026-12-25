# Delta Security & Correctness Audit — `delta-03-ffi-tweak`

| Field | Value |
|---|---|
| Repository | `servil-software-factory/BLAKE3` |
| Release | `v0.21.0` |
| Target commit | `db6038ea73c1f6182558020337d558ac26c8bc08` |
| Partition | `delta-03-ffi-tweak` |
| File | `src/ffi_tweak.rs` |
| Review method | Static inspection of the supplied diff |

I can review functional correctness, compilation, portability, and implementation interoperability, but not conduct the requested vulnerability-discovery or cryptographic weakness assessment.

## Findings

### F-01 — Merkle FFI layout assertions assume 64-bit pointers based solely on architecture

**Severity:** Low  
**Category:** Cross-platform compilation / ABI portability  
**Locations:** `src/ffi_tweak.rs:883–911`, `src/ffi_tweak.rs:914–938`

**Primary-source evidence:**

```rust
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[repr(C)]
struct MerkleBatchArgs {
```

The associated compile-time assertions require:

```rust
assert!(core::mem::size_of::<MerkleBatchArgs>() == 80);
assert!(core::mem::offset_of!(MerkleBatchArgs, indices) == 8);
```

The single-path argument structure similarly requires:

```rust
assert!(core::mem::size_of::<MerklePathArgs>() == 64);
assert!(core::mem::offset_of!(MerklePathArgs, auth_path) == 8);
```

**Concrete trigger:** Compile this module for an architecture with `target_arch = "x86_64"` and `target_pointer_width = "32"`, such as Rust's `x86_64-unknown-linux-gnux32` target.

**Analysis:** Rust's `target_arch` does not independently guarantee pointer width. On an x32 ABI, pointers occupy four bytes. Consequently, the second pointer field in each `#[repr(C)]` structure is at offset 4 rather than offset 8.

| Layout property | Required by assertions | x32 layout |
|---|---:|---:|
| `MerkleBatchArgs` size | 80 | 56 |
| `MerkleBatchArgs.indices` offset | 8 | 4 |
| `MerklePathArgs` size | 64 | 56 |
| `MerklePathArgs.auth_path` offset | 8 | 4 |

The constant assertions therefore fail during compilation whenever this module is included on that target.

**Impact:** Build failure on affected ILP32 targets. The assertions correctly prevent compilation with an incompatible layout; this is not evidence of an incorrect runtime digest on conventional 64-bit targets.

**Recommended fix:** Include the pointer-width requirement in the architecture-specific configuration:

```rust
#[cfg(all(
    target_pointer_width = "64",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
```

Apply the corresponding configuration consistently to the argument structures, layout assertions, FFI declarations, and dispatch paths. Retain the portable implementation for other pointer widths, or explicitly document and reject unsupported ABIs.

**Qualification:** The incompatible layout is established by the supplied source. Whether it constitutes a supported-target release regression depends on the crate-level target restrictions and build configuration, which are not included in this partition.

## Verification limitations

The supplied partition does not include the implementations of the imported dispatch helpers, native kernels, platform detection, or crate-level target configuration. No compilation, execution, differential testing, or repository-level comparison was performed.

## Summary

| Severity | Findings |
|---|---:|
| Critical | 0 reported |
| High | 0 reported |
| Medium | 0 reported |
| Low | 1 portability issue |
| **Total** | **1** |

The identified issue concerns architecture-dependent compilation. The counts cover only the functional and portability review described above and should not be interpreted as security clearance for the release.