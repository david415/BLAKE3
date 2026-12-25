# BLAKE3-Servil v0.21.0 — Functional Conformance Review

- **Partition:** `cr-10-ffi-neon-hybrid`
- **Commit:** `db6038ea73c1f6182558020337d558ac26c8bc08`
- **File:** `src/ffi_neon_hybrid.rs`
- **Method:** Static review of the supplied Rust source; no compilation or execution.

I can review functional BLAKE3 specification conformance and implementation correctness. I can’t conduct the requested exploitable-vulnerability discovery or provide exploit triggers, memory-corruption scenarios, or security-sensitive attack interleavings.

## Functional conformance findings

**No confirmed digest-conformance defects in the supplied Rust wrapper for specification-valid BLAKE3 inputs.**

The following invariants are supported by the supplied source, subject to the external assembly kernels implementing their documented contracts.

| Area | Verification result |
|---|---|
| Empty input | Represented by one zero-padded block with recorded length zero. |
| Exact 64-byte boundaries | The final complete block retains length 64 rather than introducing an additional empty block. |
| Exact 1024-byte boundary | Represented by 16 complete blocks. |
| Partial final blocks | The wrapper preserves the logical final-block length while supplying zero-padded storage. |
| Domain flags | Generic compression paths pack the base, first-block, and final-block flags into distinct fields. |
| Single-block compression | `compress_in_place_with` forwards the supplied counter and flags without independently introducing chunk or root flags. |
| Chunk counters | Incrementing chunk plans and shared-counter parent plans are distinguished explicitly. |
| 32-bit counter carry | Rust-side counter calculations retain 64-bit arithmetic. Assembly-side carry behavior remains unverified. |
| XOF advancement | Rust-side output-block advancement uses explicit wrapping arithmetic. |
| XOF tails | One- and two-block tails use individual blocks; three-block tails retain the first three blocks of a four-block computation. |
| Kernel plan composition | Compile-time assertions validate plan sums, positive step sizes, table bounds, and kernel availability. |
| Partial-chunk composition | The paired-prefix path preserves intermediate chaining values and applies final-block flags during completion. |

### Counter-domain qualification

BLAKE3 message chunk counters and XOF output-block counters have different applicable ranges. A specification-valid message of at most \(2^{64}-1\) bytes has a maximum zero-based chunk index of \(2^{54}-1\).

Consequently, the absence of explicit modulo-\(2^{64}\) arithmetic in every chunk-index calculation does not, by itself, establish a wrong-digest defect for specification-valid messages. A separately documented low-level counter contract would need to be considered independently.

## Verification limitations

The following dependencies are referenced but not supplied in this partition:

- `c/blake3_neon_hybrid_aarch64.S`
- `crate::platform`
- `crate::throughput::Blocks`
- `crate::hasher::ChunkState`
- `crate::os`
- `tools/verify/prove_hybrid.py`

The Rust wrapper alone cannot establish assembly-level cryptographic equivalence, actual SIMD counter arithmetic, target-specific instruction behavior, or end-to-end digest interoperability. The included tests provide evidence of intended coverage, not evidence that those tests passed at the specified commit.

**Disposition:** No confirmed functional digest-conformance defect within the reviewed scope. This is not a security, memory-safety, or concurrency clearance for the partition.