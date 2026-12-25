# Audit result: `cr-15-threads-api-io` (`threads/Cargo.toml`, `lib.rs`, `block.rs`, `wrappers.rs`, `io.rs`, `aligned.rs`)

**No confirmed Critical, High, or Medium defects in this partition.** I found two Low items: a memory-contract documentation mismatch and a release-version mismatch. Neither affects digests, memory safety, or concurrency.

Most of the security-relevant logic these files call into (`lanes`, `pipeline`, `park`, `finish`, `waker`, `action_ring`, and all of `blake3-servil-core`) is outside this partition. I list the assumptions this partition makes about that code at the end; they are not findings. Line numbers are counted from the listing as supplied.

---

## Finding 1: `update_reader` memory contract in the crate docs contradicts `io.rs`

- **Severity:** Low (documented contract is wrong; no wrong digest, no UB)
- **Location:** `threads/src/lib.rs:156-159` (crate-level `# Memory` section) versus `threads/src/io.rs:33-43` and `:58`, `copy_wide`
- **Concrete failure scenario:** A caller relying on the crate-level memory contract sees three different behaviours.
  1. A `Hasher::new(mode, Some(hint))` with a hint of 8 KiB or more never uses the stack buffer. It heap-allocates before the first read, even on immediate EOF. The crate's own test exercises `(0usize, Some(10_000_000u64))`, which allocates 256 KiB (1 MiB on AArch64) to read zero bytes.
  2. Without a hint, promotion is to 64 KiB, not 1 MiB.
  3. On non-AArch64, the unhinted buffer never exceeds 64 KiB; 1 MiB is unreachable.
  
  A retry loop on a non-blocking reader (the pattern in `test_update_reader_keeps_every_byte_across_errors`) with a hinted hasher also re-allocates the full hinted buffer on every `WouldBlock` return.
- **Primary-source evidence:**
  - `lib.rs`: "`Hasher::update_reader` … uses an 8 KiB stack buffer for the first read (even on immediate EOF), and promotes to a 1 MiB heap buffer once 8,192 bytes or more are read before EOF, freed when it returns."
  - `io.rs`:
    ```rust
    if let Some(cap) = hasher.length_hint() {
        ...
        let mut buffer = std::vec![0u8; cap];
        return stream_heap(&mut reader, &mut buffer, 0, hasher);
    }
    ```
    ```rust
    #[cfg(not(target_arch = "aarch64"))]
    const MAX_HEAP_LEN: usize = 64 * 1024;
    ...
    let mut buffer = std::vec![0u8; MEDIUM_HEAP_LEN];
    ```
  - The method-level doc in `wrappers.rs` (`Hasher::update_reader`) describes the real behaviour correctly, so the two docs disagree with each other.
- **Recommended fix:** Rewrite the `lib.rs` paragraph to match `wrappers.rs` and `io.rs`: hinted path allocates up front, tiers are 64 KiB → ×4 → target cap, and the cap is 64 KiB unhinted / 256 KiB hinted on non-AArch64. Optionally defer the hinted allocation until the first read returns data.

## Finding 2: Manifest version does not match the audited release

- **Severity:** Low (release hygiene, outside the four focus areas; confirm intent)
- **Location:** `threads/Cargo.toml:3` and `:16`
- **Concrete failure scenario:** The commit is presented as release `v0.21.0`, but the crate identifies itself as `0.20.0+dev` and pins the core at `=0.20.0+dev`. An artifact built from this commit carries the wrong version. Cargo also ignores build metadata in version requirements, so `=0.20.0+dev` matches any `0.20.0` build and does not pin the `+dev` build.
- **Primary-source evidence:**
  ```toml
  version = "0.20.0+dev"
  blake3-servil-core = { version = "=0.20.0+dev", path = ".." }
  ```
- **Recommended fix:** Bump both to `0.21.0` in the release commit, or confirm the tag points at the intended commit. Drop `+dev` from the requirement string.

---

## Invariants verified in the visible code

**`block.rs`**
- **`OwnedBatch` zero-padding invariant holds**, which is what makes the `unsafe` `blocks_from_trusted_slot` call in `message_blocks` sound.
  - Storage starts as `Block::ZERO`.
  - `message_mut`, `set`, and `messages_mut` expose only `..message_len`.
  - `blocks_mut` asserts `message_len % 64 == 0 && message_len > 0`, and `digests_mut` asserts `message_len == 64`, so neither can reach padding.
  - No other mutator exists, and `message_len` is immutable.
- **Index arithmetic is checked.** `message_blocks` and `message_mut` use `checked_add`/`checked_mul` before `i * per`; `OwnedBatch::new` and `Packed::new` check capacity overflow.
- **`digests_mut` cast is sound:** `[u8; 32]` has alignment 1, two fit in each `Block`, and the length cannot overflow.
- **`Packed<N>` is sound.**
  - `new` is the only constructor (private fields, no `Clone` or `Default`), so the `FITS` const assertion gates every value.
  - `Deref`/`DerefMut` cover exactly `count * N` bytes, within `lines * 128` initialised bytes.
  - The empty case yields a 128-aligned dangling pointer with length 0, which is valid.
  - `as_blocks` goes through checked `Block::from_bytes`.

**`wrappers.rs`**
- **`Read`** clamps to `u64::MAX - position`, so it never triggers `fill`'s past-the-end panic and returns 0 at the end.
- **`Seek`** uses `i128` arithmetic (no overflow), rejects negative targets and `SeekFrom::End`, and clamps to `u64::MAX`. This matches the official BLAKE3 `OutputReader`.
- **`as_core_slice_mut`** is a valid cast: `Hasher` is `#[repr(transparent)]` over the core type.

**`io.rs`**
- **Every byte read is hashed before an error returns**, on both the stack path (`hasher.update(&small[..n]); return read;`) and the heap path (`hasher.update(&buffer[..n]); read?;`).
- **A lying reader is rejected:** `assert!(n <= buffer.len() - filled, ...)`.
- **The loop terminates:** each continuing pass consumes at least one byte, and `start` (8192) is always below the 64 KiB buffer on the unhinted path.

**`lib.rs`**
- **`initialize_multithreaded`:** `OnceLock::get_or_init` serialises first-time start-up, and a mismatched later `Some(n)` panics as documented.
- **`hash_many_multithreaded`:** the size gate uses `saturating_mul`, and the pooled path asserts `bytes().len() == slot * out.len()` before `part(0..out.len())`, so a short `out` cannot silently hash a prefix.
- **`hash_each_multithreaded`:** asserts `items.len() == out.len()` and sums small-item bytes in `u128`.
- **No key-dependent control flow** exists in these files: branches depend only on lengths, counts, hints, and mode kind.

**`aligned.rs`**
- Plain `#[repr(align(128))]` wrapper with a `Deref`; no `unsafe`.

---

## Assumptions about code outside this partition (not findings)

1. **`io.rs:41` and `:74` rely on `hasher_length_hint` never returning `Some(0)`.** A zero-capacity buffer would hit `assert!(filled > 0, "a full buffer with nothing read")` and panic. The comment says the core returns 12 KiB..1 MiB; the core should be checked for the `(hint / 4096 + 1) * 4096` overflow at `u64::MAX`. A local `cap.max(SMALL_STACK_LEN)` would remove the dependency.
2. **`Packed<16>` and `Packed<32>` expose exactly `count * N` bytes.** When that is a multiple of 128, the last message ends at the allocation boundary. Any kernel or tail path that loads a 64-byte block from a 16- or 32-byte slot would over-read (for example `Packed::<16>::new(8)`: the last message is at offset 112, and a 64-byte load would end at 176 in a 128-byte allocation). The core's direct-load paths need guard-page verification.
3. **`pipeline_sync::SlotRef(&'static T)` coexists with `retire_storage!` (`Box::from_raw`).** This is sound only if `pipeline.rs` never puts a reference into retired storage inside a `SlotRef`.
4. **`Ran::EqualMembers`** (the test path marker in `lib.rs`) should be confirmed in `lanes`/`pipeline` to mean equal public shape, not equal keys, given the "key equality selects neither groups nor temporary storage sizes" contract.
5. **Fork during initialisation.** A child forked while another thread is inside `STARTED.get_or_init` would block forever on the `OnceLock` if it calls `initialize_multithreaded`. The documented fork contract (async-signal-safe calls only in a multithreaded parent's child) already excludes this.
6. **`hash_each_multithreaded` correctness** depends on `lanes::hash_each_small` and `lanes::hash_each` tolerating the items of 512 KiB or more that the caller re-hashes afterwards.