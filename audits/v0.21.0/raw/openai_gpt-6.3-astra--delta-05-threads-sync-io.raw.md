## Delta audit — `delta-05-threads-sync-io`

**Target:** `db6038ea73c1f6182558020337d558ac26c8bc08`  
**Release:** `v0.21.0`

I can review functional correctness, implementation maintenance, and release compatibility, but not conduct vulnerability discovery. This review is limited to the supplied diff; no builds or tests were executed.

### Finding 1 — Breaking public API changes retain the previous Cargo compatibility version

**Severity:** Medium  
**Category:** Release compatibility / package versioning

**Locations:**
- `threads/Cargo.toml:3`
- `threads/Cargo.toml:16`
- `threads/src/lib.rs:882`
- `threads/src/lib.rs:909`

**Primary-source evidence**

The target manifest declares:

```toml
version = "0.20.0+dev"
```

```toml
blake3-servil-core = { version = "=0.20.0+dev", path = ".." }
```

Meanwhile, the public hashing API changes from:

```rust
pub fn hash_multithreaded(mode: Mode, input: &[Block], len: usize) -> Hash {
```

to:

```rust
pub fn hash_multithreaded(mode: Mode, input: Blocks<'_>) -> Hash {
```

The collection API similarly changes to:

```rust
pub fn hash_each_multithreaded(mode: Mode, items: &[Blocks<'_>], out: &mut [[u8; OUT_LEN]]) {
```

**Concrete trigger**

A downstream consumer uses a path dependency constrained to `=0.20.0` and calls the previously supported API:

```rust
throughput::hash_multithreaded(
    Mode::Plain,
    &[Block::ZERO],
    64,
);
```

Replacing the dependency checkout with the supplied target leaves its Cargo compatibility version at `0.20.0`, but the consumer no longer compiles because the function now accepts two arguments instead of three.

Conversely, a downstream dependency requiring `=0.21.0` cannot resolve this manifest as written.

Cargo ignores build metadata when evaluating version requirements. The `+dev` suffix therefore does not establish a separate compatibility boundary.

**Impact**

- Existing `0.20.0` consumers can encounter source-incompatible changes without a corresponding compatibility-version change.
- Consumers requiring the advertised `0.21.0` release cannot select the target manifest as supplied.
- The core dependency requirement likewise does not identify the new compatibility version.

**Recommended fix**

Before releasing, update the manifest and corresponding core package consistently:

```toml
[package]
version = "0.21.0"

[dependencies]
blake3-servil-core = { version = "=0.21.0", path = ".." }
```

Add a release validation check comparing the intended release version against `cargo metadata` output.

**Qualification:** This finding applies to the supplied target tree as written. If a deterministic release-packaging stage rewrites both manifests before distribution, the published artifact may already avoid this issue.

### Summary

| Severity | Confirmed findings |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 1 |
| Low | 0 |

No additional functional correctness regressions were confirmed from the supplied diff. That conclusion does not constitute security assurance or independent verification of implementations outside this partition.