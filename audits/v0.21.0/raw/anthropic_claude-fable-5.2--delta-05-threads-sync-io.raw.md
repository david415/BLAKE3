# Delta audit: `delta-05-threads-sync-io` (v0.20.0 → `db6038ea`)

**No confirmed defects in this delta partition** at Critical, High or Medium severity. I found no memory-safety, lost-wake, ordering, counter/flag or key-dependence regression that can be demonstrated from the diff. There are four Low findings (release metadata, two assurance/documentation regressions, one performance-policy inconsistency) and five items that cannot be closed from this partition.

Nothing was compiled or run. Line numbers are new-side positions computed from the hunk headers.

## Confirmed findings (all Low)

### L-1. Release commit still carries `0.20.0+dev`, and the "exact" core pin does not pin
- **Where:** `threads/Cargo.toml:3`, `threads/Cargo.toml:16`
- **Quote:** `version = "0.20.0+dev"` and `blake3-servil-core = { version = "=0.20.0+dev", path = ".." }`
- **Trigger:** packaging or resolving this commit as "v0.21.0" outside the workspace path.
- **Why it matters:**
  - SemVer and Cargo ignore build metadata in requirements, so `=0.20.0+dev` matches any `0.20.0+*`, including the previous core `0.20.0+5d7c…`.
  - That older core has no `Blocks`, `Compressor`, `hash_many_keyed_one` or `__private::blocks_from_trusted_slot`, all of which this delta now requires.
  - The delta changes public signatures (`hash_multithreaded(mode, &[Block], usize)` becomes `(mode, Blocks)`; `hash_each_multithreaded` likewise) under an unchanged `0.20.0`.
- **Caveat:** the previous tag had a stamped hash in-tree, so release tooling may rewrite this line; I cannot see that from here.
- **Fix:** bump both crates to `0.21.0` and add a CI check that the tagged tree contains no `+dev`. Do not rely on `+metadata` for core/threads lockstep; assert `BUILD_VERSION` equality at build or initialisation instead.

### L-2. The SeqCst guard is weaker than the test it replaced, and the docs overstate it
- **Where:** `threads/src/finish.rs:10-12`, `finish.rs:37`, `finish.rs:44`, `threads/src/lib.rs:311`; removed test at old `finish.rs:143-364`.
- **Quote:** "Every atomic operation in this file is SeqCst, enforced at compile time … (this file does not import `Ordering`)", alongside `use super::finish_sync::{AtomicUsize, …}` and `pub(crate) published: Line<AtomicUsize>`.
- **Trigger:** any future edit that either
  - writes `self.published.load(std::sync::atomic::Ordering::Relaxed)` in `finish.rs` (the raw `AtomicUsize` is still exported, so this compiles), or
  - weakens an ordering inside the `finish_sync`, `park_sync` or `waker_sync` wrappers in `lib.rs`.
- **Why it matters:**
  - The removed test scanned `finish.rs`, `park.rs` and `waker.rs` for any `Relaxed`/`Acquire`/`Release`/`AcqRel` token, however imported.
  - The orderings now live in `lib.rs`, which the Shuttle models do not compile (the module docs say they substitute their own `*_sync`), and which no test scans.
  - The file header records that a Relaxed load here previously caused a real bug (Oct 24), so this is the regression class the guard existed for.
- **Current state is correct:** every wrapper method in all three modules is `SeqCst`, including both `compare_exchange` orderings and both fences.
- **Fix:** wrap `published` in a type exposing only the SeqCst load to `finish.rs`, keeping the Release/Acquire/Relaxed accessors in a `lanes`-only extension. Add a small test (or `clippy::disallowed_types` on `Ordering` in the three files) and have the Shuttle `*_sync` modules `#[path]`-include the same wrapper source.

### L-3. Hint band 64–128 KiB is neither capped nor stage-aligned, and later read sizes are untested
- **Where:** `threads/src/io.rs:36-40`; rationale at `io.rs:11-16` and `io.rs:29-30`.
- **Quote:** `if c >= 2 * MEDIUM_HEAP_LEN { ((c + STAGE_ALIGN - 1) & !(STAGE_ALIGN - 1)).min(HINTED_MAX_HEAP_LEN) } else { c }`
- **Trigger:** non-AArch64, `Hasher::new(mode, Some(n))` with 65,536 ≤ n < 126,976, then `update_reader` on a stream longer than the hint.
- **Why it matters:**
  - The old code clamped these to 64 KiB. They now get page-rounded 69,632–126,976-byte buffers that are not 16 KiB multiples (for example hint 100,000 gives 102,400).
  - This contradicts the stated goal that large multi-read files "never leave misaligned remainders in `Hasher.stage`". It is performance-only; digests are unaffected.
- **Related:** `stream_heap` (not in the diff) was previously always entered with `buffer.len() <= MAX_HEAP_LEN`. That precondition is now false on non-AArch64 for every hint ≥ 65,536. The new tests assert digest equality but only `read_caps[0]`, so a re-clamp to 64 KiB after the first full read would silently cancel the claimed 4× syscall reduction.
- **Fix:** either clamp to `MAX_HEAP_LEN` below 128 KiB or align the whole band above 64 KiB. Assert the full `read_caps` sequence in the 140,000 B and 1 MiB tests. Name the threshold (`HINTED_ALIGN_MIN`) instead of `2 * MEDIUM_HEAP_LEN`.

### L-4. AVX-512 thread budget silently extended to all x86-64 operating systems
- **Where:** `threads/src/lanes.rs:304`; test at `lanes.rs:4594`.
- **Quote:** `if cfg!(target_arch = "x86_64") && degree >= 16 { len.div_ceil(MAX_PIECE_LEN).max(2).min(available) } else { available }`
- **Trigger:** x86-64 macOS, BSD or illumos with a degree-16 kernel and a tree hash at or above the split length.
- **Why it matters:** thread count drops from `available` to `ceil(len/MAX_PIECE_LEN).max(2)` on platforms the retained doc line ("experiment, #125") does not cover. The test was edited to match rather than to justify. Policy only; no correctness impact.
- **Fix:** restore the OS gate, or record measurements for the newly covered targets and update the doc comment.

## Open items that need out-of-partition source (not asserted as defects)

1. **`OwnedBatch::message_blocks`, `threads/src/block.rs:84-92`** — this is the only new `unsafe` in the partition. Its justification ("`message_mut` exposes only `..self.message_len`") is sound only if no other safe path can write padding bytes or supply caller blocks.
   - Check for any `from_blocks`/`From<Vec<Block>>` constructor, `blocks_mut`, `DerefMut`, or a `Packed` conversion.
   - If `blocks_per(0) == 0`, the bounds assert passes for every `i` and returns an empty `Blocks` for out-of-range indices.
   - Suggested hardening: `assert!(i < self.len())` plus a debug-only padding scan.

2. **`SeqAtomicU64::swap` gating, `lib.rs:380`** — it is `#[cfg(any(target_os = "linux", test))]`, but `park.rs:114` calls `word.swap(0)` in a function whose attributes are not in the diff. If that function is not gated identically, non-Linux release builds (macOS, Windows) fail to compile.

3. **Dropped negative-API doctest, old `lib.rs:611-616`** — the `compile_fail` guard for `th.compress_counter_range_trunc16(...)` was deleted in the same change that newly re-exports `Compressor` and `hash_many_keyed_one` (`lib.rs:749-751`). Confirm in the core partition whether a raw truncated-output or caller-chosen-counter primitive became public, and if so that domain flags and counters cannot be chosen by the caller.

4. **`Blocks::as_bytes()` length, `lib.rs:890` and the `alone` loop in `hash_each_multithreaded`** — it replaces `&Block::bytes(input)[..len]` and must return exactly `len` bytes, not the padded block span. All visible direct tests use multiples of 64; only the `hash_mt` helper would cover other lengths.

5. **`ActionArg` layout, `pipeline_wire.rs:196-226`** — the encoding puts `b` in bits 0–31, `a` in 32–60 and `kind` in 61–62, which is only collision-free if `lanes::sources::ACTION_SME2 == 1 << 63`. Add `const _: () = assert!(ACTION_SME2 == 1 << 63);`. Also confirm the Shuttle `finish_sync`/`park_sync`/`waker_sync` modules were updated with the new wrapper names.

## Reviewed and found sound

- **`finish.rs`, `park.rs`, `waker.rs`:** every call-site rewrite is a 1:1 SeqCst substitution. The sleeping-bit handshake, owed-generation CAS, park-bit fence and waker state machine are unchanged.
- **`IndexRing`:** wraparound, empty/full handling and the u32 bounds are correct.
- **`EventRing`:** the manual `Unpin` impl is safe code and the capacity assert is correct.
- **`ActionArg`:** encode and decode round-trip under the release-mode asserts (`a ≤ 2²⁹−1`, `piece < 2³¹`).
- **`io.rs` arithmetic:** no overflow; the new test expectations (147,456 / 143,360 / 262,144) match the code.
- **`hash_each_small` and `small_bytes`:** equivalent to the previous logic.