# Delta audit: BLAKE3-Servil v0.21.0, partition `delta-01-core-api-tree-a-1`

**Verdict:** no Critical or High defects are confirmed in this partition. There is one Medium finding (a pointer-provenance error in the new `Blocks` type) and four Low findings.

Line numbers are derived from the hunk headers and refer to the post-change files; the `Cargo.toml` ones are approximate. Nothing was compiled or run. Several changes delegate to code outside this partition and are listed at the end as unverified.

## Findings

### F1 — `Blocks` stores a one-element pointer and later widens it to the whole slice (Medium)

**Location:** `src/block.rs:144` (creation); `src/block.rs:220` and `src/block.rs:264` (use).

**Source:**
```rust
// Sound: `blocks` is non-empty (`used > 0`) so its pointer is non-null,
// 64-byte aligned, and valid for `used` `Block`s for lifetime `'a`.
core::ptr::NonNull::from(&blocks[0])
```
```rust
unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), count) }
```
```rust
unsafe { (core::slice::from_raw_parts(base, prefix_count), &*base.add(prefix_count), tail_len) }
```

**Problem:** `&blocks[0]` is a reference to a single `Block`, so the stored pointer is only valid for 64 bytes. The safety comment describes the slice pointer, but the code takes the element pointer.

**Trigger:** any `Blocks` covering more than 64 bytes, then `.blocks()`, `.as_bytes()`, `split_last_block()` or `chunk_tail()`. The new unit test does this with `Blocks::from(&whole[..])` over three blocks followed by `wb.blocks()`.

**Impact:** this is undefined behaviour under Stacked Borrows, which is Miri's default model. Tree Borrows accepts the pattern, and I know of no current rustc/LLVM miscompilation from it. I rate it Medium because every multi-block read through the new public type depends on it; downgrade to Low if the project's stated model is Tree Borrows.

**Fix:** derive the pointer from the slice: `NonNull::from(&blocks[..used]).cast::<Block>()`, or `blocks.as_ptr()`. The slice pointer is non-null even when empty, so the `used == 0` branch can go too.

### F2 — Release labelling depends on a `git-bolt` binary found on `PATH` (Low)

**Location:** `version/build_version.rs:38-45`, `:58`, `:106-114`.

**Source:**
```rust
let out = Command::new(bolt_exe).current_dir(dir).args(["id", rev]).output().ok()?;
```
```rust
} else if let Some(b3) = named.strip_prefix("b3-") {
    is_crockford52(b3) && git_bolt_id(bolt_exe, dir, "HEAD^").as_deref() == Some(b3)
```

**Trigger:** a clean checkout of a genuine `X.Y.Z+b3-<52>` release commit, built on a machine without `git-bolt` (or with a failing or different one).

**Impact:**
- `git_bolt_id` returns `None`, `release` becomes false, and the build is silently labelled `{version}.{commit}` instead of the release version. The same clean tree yields different `BUILD_VERSION` strings on different machines.
- The build script now executes whatever `git-bolt` is first on `PATH`.
- No rerun trigger for the tool or `PATH` is added in this diff, so a cached answer persists after the tool is installed or removed.

**Fix:**
- Make the outcome explicit when the tool is missing (a `cargo::warning`, or a hard error in release tooling).
- Preferably have `tools/gen-ver.py` record the 40-hex parent commit alongside the `b3-` ID so the existing `git rev-parse HEAD^` check suffices.
- If the tool stays, resolve it from an explicit environment variable and emit `rerun-if-env-changed` for it.

### F3 — Narrowing-cast lint gate removed while new `as` casts are added (Low)

**Location:** `Cargo.toml:13-15` (approx.); `src/block.rs:259`; `src/lib.rs` former lines ~847-859.

**Source:**
```toml
-suspicious = { level = "warn", priority = -1 }
-cast_possible_truncation = "deny"
+all = { level = "allow", priority = -1 }
+correctness = "deny"
```
```rust
let tail_len = (self.len - prefix_count * BLOCK_LEN) as u8;
```

**Problem:** `cast_possible_truncation` drops from deny to allow and `suspicious` from warn to allow. The same delta deletes the `low_byte` and `low_byte_u16` helpers and adds a raw `as u8` on a length.

**Impact:** I checked the new cast and it is safe: with `len > 0`, `prefix_count = (len-1)/64`, so the value is always 1..=64. The regression is that a future silent truncation of a block length or counter will no longer fail the build.

**Fix:** restore `cast_possible_truncation = "deny"` and `suspicious = "warn"`. Use `u8::try_from(..).expect(..)` at `block.rs:259`, as `one_block_root` already does.

### F4 — Crate docs claim x86-64 macOS support (Low)

**Location:** `src/lib.rs:207`.

**Source:**
```
//! It runs on 64-bit little-endian x86-64 (Linux GNU/musl, macOS, Windows,
```

**Problem:** this contradicts the same delta in two places:
- `Cargo.toml` description: `x86-64 (Linux/Windows)`.
- `src/lib.rs:2-3`: `x86-64 (Linux, Windows, bare-metal)`.

The target gate removed from `build.rs` allowed x86-64 only on Linux, Windows and bare-metal. Unless `build/target.rs` (outside this partition) added macOS, a user following the docs on `x86_64-apple-darwin` hits the build-time assertion.

**Fix:** remove "macOS" from the x86-64 list, or confirm that `build/target.rs` and the Mach-O x86-64 staging really support it.

### F5 — Manifest version is still `0.20.0+dev` at the audited head (Low, informational)

**Location:** `Cargo.toml:21` (approx.), dependency pin `=0.20.0+dev`; `version/Cargo.toml:4`.

**Source:** `version = "0.20.0+dev"`

**Impact:** building this commit yields a `0.20.0+dev.<commit>` build version rather than a 0.21.0 one. Publishing it as-is would collide with the existing 0.20.0, because registries ignore build metadata.

**Fix:** confirm that the `gen-ver.py` release commit follows this one and that the release pipeline rejects a `+dev` version.

## Reviewed and found correct

- **`Blocks` constructors:** the bounds and tail-zero logic in `from_mut`, `from_zero_padded`, `from_bytes_zero_padded` and `From<&[Block]>` is correct, including `len == 0`, exact multiples of 64, and overflow handling.
- **`split_last_block`:** the arithmetic gives `(0, ZERO, 0)` for empty input, and a tail of 64 (not 0) for exact multiples.
- **`Batch::message_blocks`:** the index check is overflow-safe, and the `message_len == 0` case yields an empty `Blocks`.
- **`Part::from_checked_slots`:** the `checked_mul` change is a strict tightening.
- **`compress_chunks_parallel`:** `as_chunks::<CHUNK_LEN>()` is equivalent to the old `chunks_exact` plus remainder; counters and flags are unchanged.
- **Generic `hash_one_chunk_root_blocks` (RISC-V / Cortex-M):** the flags are right — `CHUNK_START` only on the first block, `CHUNK_END | ROOT` on the last, counter 0, and the empty message as one zero-length block.
- **`Send`/`Sync` for `Blocks`:** sound.

## Not verifiable from this partition

These need cross-checking against the partitions that hold the callee code:

- **`__private::hash_independent_one_block` (`src/lib.rs:1294-1307`):** a safe function whose "0..=64 B" precondition is not enforced here. It also takes an `input` closure that may return a different slice on each call. `ffi_output::hash_independent_one_block` must bound and pad every lane itself and must not check a length from one call and read a pointer from another.
- **AArch64 `hash_one_chunk_root` (`src/lib.rs:1010-1014`):** the `assert!(input.len() <= CHUNK_LEN)` is gone and `CHUNK_START` is no longer passed explicitly. `neon_hybrid::hash_chunk_slice` must enforce both.
- **`hash_one_chunk_root_blocks` on x86-64 and AArch64 (`src/lib.rs:1051-1063`):** only the caller, `hash_serial_blocks`, checks the length. `chunk_root_blocks` and `hash_chunk_blocks` must check it too.
- **`one_block_root` (`src/lib.rs:997`):** the switch from `hash_chunk_unrolled` to `hash_chunk_with::<true>` depends on the const-generic's meaning.
- **`build/asm.rs`, `build/stage.rs`, `build/target.rs`:** all target gating, preprocessing and per-`.S` rerun triggers moved here and are not shown.
- **`mod ffi_tweak` and `mod os`:** `ffi_tweak` is compiled on every architecture and must build on RISC-V and Cortex-M.