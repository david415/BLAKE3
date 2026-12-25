# Audit report: `cr-02-block-selftest` (`src/block.rs`, `src/self_test.rs`)

I found two confirmed defects in this partition, both in category 3/4 (provenance UB and fork handling). I found no BLAKE3 conformance or key-dependence defects in these two files. Nothing was compiled or run; this is from reading the supplied listing, and line numbers are my own count of it (approximate where marked ≈).

---

## Finding 1 — `Blocks` derives its pointer from `&blocks[0]`, so every multi-block read is outside that pointer's provenance

- **Severity:** Medium. This is undefined behaviour under Stacked Borrows (Miri's default model) on every message longer than 64 bytes. It is accepted under Tree Borrows, and I know of no miscompilation today.
- **Location:**
  - `src/block.rs:144`, `Blocks::from_parts` (origin)
  - `src/block.rs:220`, `Blocks::blocks` (use)
  - `src/block.rs:260–264`, `Blocks::split_last_block` (use)
  - Transitively: `as_bytes`, `last_block_padded`, `chunk_tail`, `PartialEq::eq`.
- **Concrete failure scenario:** any `Blocks` with `len > 64`. For example, the doc-test's `Blocks::from_mut(&mut storage, 100)` followed by `hash_blocks` goes through one of the two use sites. `&blocks[0]` is a shared reborrow of one 64-byte `Block`, and the `NonNull` built from it carries permission for bytes `[0, 64)` only. `blocks()` then builds a `count`-block slice from it, and `split_last_block` does `base.add(prefix_count)` and dereferences. Both touch bytes at offset 64 and beyond, where that tag is not on the borrow stack. The `// Sound:` comment asserts exactly the property that does not hold.
- **Primary-source evidence:**
  ```rust
  // Sound: `blocks` is non-empty (`used > 0`) so its pointer is non-null,
  // 64-byte aligned, and valid for `used` `Block`s for lifetime `'a`.
  core::ptr::NonNull::from(&blocks[0])
  ```
  ```rust
  unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), count) }
  ```
  ```rust
  let base: *const [u8; BLOCK_LEN] = self.ptr.as_ptr().cast();
  ...
  unsafe { (core::slice::from_raw_parts(base, prefix_count), &*base.add(prefix_count), tail_len) }
  ```
- **Recommended fix:** derive the pointer from the whole slice so it carries provenance for all `used` blocks:
  ```rust
  // blocks.len() >= used > 0
  core::ptr::NonNull::from(&blocks[..used]).cast::<Block>()
  ```
  `NonNull::new_unchecked(blocks.as_ptr().cast_mut())` works equally. Then correct the comment. A Miri test of pure-Rust accessors (`blocks()`, `as_bytes()`, `split_last_block()`) on a two-block message would catch a regression.

---

## Finding 2 — Fork recovery in `ensure_slow` identifies the owner only by `getpid()`; a child with the same PID value waits forever

- **Severity:** Low. It needs a fork during the brief first-use self-test window plus a PID collision, but the result is a permanent hang of every hashing thread in the child.
- **Location:** `src/self_test.rs` ≈570 (`running_tag`) and ≈597–604 (`Err(cur) if cur == running_tag` arm), `ensure_slow`; design statement at ≈506–512 (`INIT_STATE`).
- **Concrete failure scenario:**
  1. Thread A in process P wins the CAS and is inside `run()`. `INIT_STATE == (1<<32) | pid(P)`.
  2. Thread B forks. The child inherits that value, but thread A does not exist in it.
  3. The child's `getpid()` returns the same number as P's. In that case `cur == running_tag`, and the child takes the "another thread of my process is running it" arm: `expected = 0; usleep(50)` forever. `DETECTED` is never published, so every `ensure()` caller in the child livelocks.

  The PID can match in these ways:
  - **PID namespaces:** P is PID 1 in its container, and the child is created with `clone(CLONE_NEWPID)` or `unshare(CLONE_NEWPID)` + `fork()`, so it is PID 1 in the new namespace.
  - **PID reuse:** a later descendant (via an intermediate child that never hashed) is assigned P's old PID after P exits.
  - **Stale cached PID (from memory, worth confirming):** glibc before 2.25 cached `getpid()`, so a child made by raw `syscall(SYS_fork/SYS_clone)` would report the parent's PID.

  The crate's own fork test does not cover this, because it forks in the same namespace with a live parent.
- **Primary-source evidence:**
  ```rust
  let running_tag: InitVal = (1u64 << 32) | u64::from(unsafe { getpid() }.cast_unsigned());
  ```
  ```rust
  Err(cur) if cur == running_tag => {
      expected = 0;
      ...
          let _ = usleep(50);
  ```
  ```rust
  /// ... Packing the owning Unix
  /// PID atomically into the running tag prevents a post-`fork()` child from
  /// deadlocking forever if `fork()` happened while another thread held the
  /// barrier
  ```
- **Recommended fix:** do not use PID equality as proof that the owner is alive. Either:
  - register a `pthread_atfork` child handler that resets a non-`2` `INIT_STATE` to `0` (or bumps a fork-generation counter folded into the tag); or
  - bound the wait and then run the self-test locally instead of waiting (CAS `cur → running_tag'`), on the assumption — to be confirmed in the platform partition — that `run()` has no side effects before `platform.record()` and that `record()` is idempotent.

  A bounded wait would also end the same infinite loop if the initialising thread re-enters `ensure()` (for example from a signal handler that hashes during `run()`).

---

## Checked and found sound

**`block.rs`**
- `Block::bytes`, `bytes_mut` and `from_bytes`: `repr(C, align(64))` over `[u8; 64]` has no padding; `from_bytes` checks alignment and whole-block length and never dereferences an empty slice's pointer.
- `Blocks::EMPTY` and the `used == 0` path use a 64-aligned dangling pointer that `blocks()` and `split_last_block()` never read (both return early).
- `from_mut`, `from_zero_padded`, `from_bytes_zero_padded` and `From<&[Block]>` bound `len` with saturating or checked arithmetic. They zero or verify bytes `rem..64` of the last block only, which is the only padding that can exist.
- `from_mut` consumes the `&'a mut` and hands out only a shared view, so the padding cannot be re-dirtied during `'a`. `Send`/`Sync` are equivalent to `&[Block]`.
- `split_last_block`: `tail_len` is in `1..=64` for non-empty input, so the `as u8` cast cannot truncate.
- `chunk_tail`: an out-of-range index panics (slice bound or the `from_parts` assert) rather than over-reading, including on release-mode wraparound.
- `batch_slot_bytes`, `Batch::from_blocks`, `from_blocks_with` and `message_blocks`: slot arithmetic is overflow-checked and whole-slot division is asserted in every build. The closure only ever sees the `message_len` bytes; padding is zeroed first, and no `Batch` exists if the closure unwinds.
- `Prepared::part` and `Part::from_checked_slots`: range and layout are asserted, and `blocks_per(..).checked_mul` rejects lengths near `usize::MAX`.
- No key-dependent control flow. `PartialEq` on `Block`/`Blocks` is documented as not constant-time.

**`self_test.rs`**
- Buffer bounds hold for all six cases: maximum input read is 3 + 4161 ≤ 4224; batch is 1 + 17·64 = 1089 = `BATCH_LEN`; outputs are 544 and 300 ≤ `OUTPUT_LEN`.
- The chain is consistent with the reference generator for every case. The 17 batch messages differ in bytes 32..64, so a lane swap is detectable.
- Domain flags match the spec: plain uses `IV, 0`; keyed uses key words + `KEYED_HASH`; derive uses `DERIVE_KEY_CONTEXT` then `DERIVE_KEY_MATERIAL` keyed by the context chaining value.
- Verification finishes before `platform.record()`. The fast path's `Acquire` load pairs with that `Release` store, and `store(2, Release)` after `record()` pairs with waiters' `Acquire` CAS failure.
- A panic in `run()` reaches `Failed::drop` → `stop` → abort and cannot be caught by `catch_unwind`.
- In the ordinary fork case (child PID differs) the child's CAS chain reclaims exactly once.
- The CPUID bits are correct: LZCNT is `8000_0001h:ECX[5]`, BMI1 is `7.0:EBX[3]`, each guarded by a max-leaf check.
- The trap loops (`ud2`, `brk`, uncompressed `ebreak` under `.option norvc`, `udf`) cannot fall through.
- The Unix and Windows fail-stop paths are bounded by `alarm(1)` and the watchdog thread respectively.

---

## Not rated as defects; need confirmation outside this partition

- **Target coverage (compile-time, fail-closed).**
  - `stop()` calls `fail_stop_bytes` unconditionally, but it exists only for `linux`, `macos`, `windows` and `none`. `ensure_slow` is written for all `cfg(unix)`, so Android, iOS and the BSDs do not build unless another module already rejects them.
  - `arch_fail_stop() -> !` has bodies only for `x86_64`, `aarch64`, `riscv64` and `arm`, so `riscv32` bare-metal and `i686` Windows do not build.
- **Alignment is erased by `Prepared`.** An align-1 `[[u8; 64]]` and an align-64 `Batch` of 64-byte messages both become `Part { message_len: 64, slot: 64 }`. Any consumer that rebuilds `&[Block]` or `Blocks` from `Prepared::bytes()` must re-check alignment.
- **Empty-message batches keep caller bytes.** With `message_len == 0`, `from_blocks_with` does not zero the slot. Every kernel path must ignore slot contents at length 0. The test here covers only a 5-message batch.
- **Self-test callees must bypass `ensure()`.** If `hash_serial_from`, `HasherCore::new_from`, `many::hash_run` or `Sme2Turn::take` ever call `ensure()`, the first use self-deadlocks via the same arm as Finding 2.
- **`Sme2Turn` across fork.** A fork taken while the parent's self-test holds the SME2 turn should be checked for a stuck turn in the child.
- **Stale comments.** The module docs and test comments still mention `std::sync::Once`, `INIT.call_once` and `std::process::abort`. The code uses the `INIT_STATE` CAS barrier and `crate::os::abort`. This is misleading for `no_std` review.