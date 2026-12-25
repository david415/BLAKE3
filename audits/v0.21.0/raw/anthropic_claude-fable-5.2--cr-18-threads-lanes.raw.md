# Clean-room audit: `threads/src/lanes.rs` (partition `cr-18-threads-lanes`, v0.21.0 @ `db6038ea`)

**Verdict:** no Critical or High defects confirmed in this partition. I found one Medium defect that applies only to 32-bit targets, and three Low items. Two of the Lows are reachable only if the public wrappers in `throughput` (outside this partition) do not already filter the triggering input.

**Limits of this review:**
- I could not run a line counter over the pasted text, so I give symbol names and grep-able quotes rather than invented line numbers.
- `crate::park`, `crate::finish`, `crate::action_ring`, `throughput::*` and `blake3_servil_core::__private::*` are not in this partition. Where a property depends on them I say so under "Cross-partition obligations" instead of guessing.
- Nothing was compiled or executed; all findings are from reading the source.

---

## Finding 1: job-source counters never reset; on 32-bit targets they run out and abort the process

- **Severity:** Medium on 32-bit `usize` targets (e.g. i686, armv7 Linux); not reachable on 64-bit.
- **Location:** `threads/src/lanes.rs`, `sources::Source::publish_job` together with `Pool::run_job`.
- **Failure scenario:**
  - `published`, `claimed` and `finished` are `usize` and are designed never to reset.
  - Sources are recycled through `FREE_JOBS` when a thread exits, so the count also survives thread churn.
  - Pieces are as small as 8 KiB. A 512 KiB `hash_many_multithreaded` batch on 16 threads cuts into roughly 46 pieces.
  - 2³² pieces is therefore a few tens of TiB hashed through one source, which is hours of sustained hashing at GB/s rates. If `finish::SLEEPING` is a high-bit flag (not visible here), the limit is 2³¹ and the time halves.
  - When the limit is hit, the check fires after `AbortOnUnwind` is armed, so the result is `process::abort()` with the source still registered, not a recoverable panic.
- **Evidence:**
  ```rust
  /// ... Both only count up, across everything a source ever
  /// carries, so a stale claim is impossible.
  ```
  ```rust
  let published = AbortOnUnwind;
  ...
  let target = unsafe { source.publish_job(ptr, pieces, own, near) };
  ```
  ```rust
  let base = self.finish.published.load(Ordering::Relaxed);
  ...
  let target = base.checked_add(pieces).expect("Source job counter overflow");
  assert!(target < crate::finish::SLEEPING, "Source job counter reached Finish::SLEEPING limit");
  ```
  ```rust
  fn drop(&mut self) {
      FREE_JOBS.lock().unwrap().push(self.0);
  }
  ```
- **Recommended fix:**
  - Make the three counters `AtomicU64` (or a 64-bit epoch plus index) regardless of pointer width.
  - Alternatively retire a source instead of recycling it once it nears the limit: leak it and allocate a fresh one in `try_job_source`.
  - In either case, do the overflow check before registering the source and before arming `AbortOnUnwind`, so the fallback is "hash on the caller's thread" rather than abort.

---

## Finding 2: `hash_each` writes outputs through a raw pointer without checking `out.len()` against `items.len()`

- **Severity:** Low as a hardening gap in this partition. It becomes High (heap overflow from safe code) if `throughput::hash_each_multithreaded` does not assert the lengths before calling in; that must be confirmed in the `throughput` partition.
- **Location:** `hash_each` → `run_ranges` → `Work::Each` → `Job::hash_piece` → `piece_outputs`.
- **Failure scenario:**
  - Call `hash_each` with `items.len() == n` and `out.len() < n`.
  - `cut_items` cuts ranges over `items.len()`, and `run_ranges` discards the output length.
  - Worker threads then build `&mut [[u8; 32]]` slices past the end of `out` and write digests there.
  - The two paths disagree on the same input: the pool-busy fallback (`hash_each_small`) panics on a checked slice index, while the pool path silently corrupts memory.
- **Evidence:**
  ```rust
  pub(crate) fn hash_each(tree: &TreeHasher, items: &[crate::throughput::Blocks<'_>], small_bytes: u128, out: &mut [[u8; crate::OUT_LEN]]) {
      run_ranges(tree, places::Kind::Each, ..., RangeInput::Each(items), out, |pieces, threads| {
          cut_items(pieces, items, small_bytes, threads, |item| {
  ```
  ```rust
  let outputs = outputs.as_mut_ptr();
  ```
  ```rust
  unsafe { core::slice::from_raw_parts_mut(outputs.add(piece.offset), piece.len) }
  ```
  The sibling entry point does check at this layer:
  ```rust
  assert_eq!(Some(input.len()), slot.checked_mul(outputs.len()), "input holds one slot per output");
  ```
- **Recommended fix:** add `assert_eq!(items.len(), out.len(), "one output per item");` at the top of `hash_each`, or inside `run_ranges` for the `Each` arm before `as_mut_ptr()`.

---

## Finding 3: `run_job` underflows on a zero-piece job

- **Severity:** Low. It is latent unless the public short path lets an empty batch or collection through to the pool; the doc comments say it does not, but nothing in this file enforces it.
- **Location:** `Pool::run_job`, reached from `hash_many_over_pool` and `hash_each` via `run_ranges`.
- **Failure scenario:**
  - `hash_many_over_pool` with zero outputs and zero bytes passes its assert (`Some(0) == slot.checked_mul(0)`). `hash_each` with `items == []` likewise reaches the pool.
  - `cut_messages` and `cut_items` push nothing, so `run_job(work, 0, 0, …)` evaluates `pieces - own - 1` as `0 - 0 - 1`.
  - With overflow checks on (debug builds, or `overflow-checks = true`), this panics while `AbortOnUnwind` is live and the process aborts.
  - In a default release build it wraps to `usize::MAX`, is clamped to `threads - 1`, and wakes every worker for an empty job.
- **Evidence:**
  ```rust
  let published = AbortOnUnwind;
  ...
  if slot.is_some() {
      ...
      let wanted = (pieces - own - 1).min(threads.saturating_sub(1));
  ```
  ```rust
  let mut start = 0;
  while start < count {
  ```
- **Recommended fix:** return early from `run_ranges` when the cut produces no pieces, and/or use `pieces.saturating_sub(own + 1)`.

---

## Finding 4: `FREE_JOBS` mutex is not fork-safe; a forked child can deadlock at thread exit

- **Severity:** Low (narrow race window; affects only children that keep running Rust code without `exec`).
- **Location:** `sources::FREE_JOBS`, `sources::Held::drop`, `sources::try_job_source`, and the `pthread_atfork` registration in `initialize`.
- **Failure scenario:**
  1. Parent thread B is inside the `FREE_JOBS` critical section. The window includes a heap allocation of a 128-byte-aligned `Source` when the free list is empty.
  2. Parent thread A, which already owns a job source, calls `fork()`.
  3. The child inherits the mutex in its locked state, with no owner.
  4. When A's copy in the child exits (or `main` returns and thread-local destructors run), `Held::drop` blocks forever on `FREE_JOBS.lock()`. `prepare_thread()` on a fresh child thread blocks the same way.
  
  The only fork handler is the child-side flag; it is not registered at all for a one-thread pool, and it does nothing about this lock.
- **Evidence:**
  ```rust
  assert_eq!(unsafe { pthread_atfork(None, None, Some(mark_forked)) }, 0, "registering the fork handler");
  ```
  ```rust
  impl Drop for Held {
      fn drop(&mut self) {
          FREE_JOBS.lock().unwrap().push(self.0);
      }
  }
  ```
  ```rust
  let source = FREE_JOBS.lock().unwrap().pop().unwrap_or_else(|| Box::leak(Box::new(Source::new())));
  ```
- **Recommended fix (any one):**
  - In `Held::drop`, leak the source instead of locking when `is_forked()` is set, or use `try_lock` and leak on contention.
  - Replace the mutex-protected `Vec` with a lock-free stack.
  - Register `prepare`/`parent`/`child` handlers that hold and release the lock across `fork`.
  
  Also move the `Box::new` out of the critical section.

---

## Cross-partition obligations (not findings; they must hold in files I was not given)

1. **Worker park handshake (`crate::park::Park::park_unless`).**
   - `sources::visible()` reads `published` and `claimed` with `Acquire`, not `SeqCst`. The publisher side is correct here: a `Release` store followed by `fence(SeqCst)`.
   - The SME2 thread is also correct in this file: it stores `SME2_PARKED`, issues `fence(SeqCst)`, then calls `visible(true)`.
   - For ordinary workers, `park_unless` must provide the same fence (or an equivalent full barrier) between setting the parked bit and calling the `stays` closure.
   - Without it, the no-lost-wakeup argument rests only on the incidental `ACTIVE.load(SeqCst)` inside `find_from`. That is sufficient on current x86, AArch64 and RISC-V code generation, but it is not guaranteed by the language memory model.
2. **`finish::Finish::own()` versus a late `finished()`.** A worker can still be inside `finished()` (about to unpark) after the polling caller has returned, its thread has exited, and the source has been re-owned by another thread via `FREE_JOBS`. `own()` must tolerate that.
3. **`Task::run_members` and empty members.** The body calls `slice::from_raw_parts(m.input, m.len)`. The `# Safety` text only requires "valid for reads of `m.len` bytes", which a null pointer satisfies for `len == 0` but `from_raw_parts` does not accept. Pipeline must never store a null `input` for an active empty member. Tightening the contract to "non-null even when `len == 0`" is advisable.
4. **Shared access to `TreeHasher`, `Part` and `Blocks`.** `Job` is shared with workers through a raw pointer, so the compiler does not check that these types are `Sync`. They must have no unsynchronised interior mutability.

---

## Invariants verified in this partition

**Tree shape and chunk counters**
- `cut_with_prefix` always settles: the first-after-prefix size is monotone over five possible values, so the final assert cannot fire.
- Every non-last piece is a power of two and sits at a multiple of its own length. Sizes never skip a level on the way down to 8 KiB, and the last piece is at most 8 KiB.
- `hash_piece` derives each piece's chunk counter as `counter + offset / CHUNK_LEN` and asserts the alignment `place << level == chunk`.
- `merge_to_children` pairs only contiguous equal-size siblings that start on a `2w` boundary. An odd value joins `last` with a valid left-subtree size, and the result is exactly the root's two children.
- With an SME2 prefix, the `sme2_prefix` share (at most 62.5%) rules out an empty merge level beyond the test's exhaustive range.
- Domain flags, root finalisation, XOF and low-word carry handling are delegated to `TreeHasher` and core, and are not decided in this file.

**Key independence**
- Cutting, scheduling, grouping (`tree_try_hash_group` is gated on member length) and reach learning depend only on lengths, counts, topology and timing.
- No branch or index in this file reads key or context-key bytes.

**Claim protocol**
- `publish_job` stores `job`, `base` and `claimed` before the `Release` store of `published`.
- A successful CAS in `take()` requires having observed the current `published`, so the relaxed loads of `job` and `base` that follow are ordered after the publisher's writes.
- Stale claims fail the CAS because the counters are monotone.
- Racing `register` and `unregister` on the same slot can only yield null or a live, never-freed source.

**Lifetime and unwind**
- Every worker access to the caller's `Job`, `cvs`, `last` and `outputs` is bracketed by `publish_job` and `wait(target)`.
- A caller unwind in between aborts (`AbortOnUnwind`); a worker or SME2-thread panic aborts (`catch_unwind` then `abort`).
- The `Caller` guard restores `callers` on every path.

**SME2 thread wake**
- The store, fence, re-check on the parking side and the fence, `swap(false)`, unpark on the publishing side form a correct handshake.

**Thread-local teardown**
- `spare_pool` declines the pool when `SCRATCH` or `MINE` is already destroyed.
- `LEARNED` and `LAST` have no destructors, so `with` on them cannot panic during teardown.

**Fork**
- The child-side handler only stores to an atomic, which is async-signal-safe, and it is registered before any thread starts and before `POOL` is published.
- `pool()` rejects multithreaded calls in a flagged child.
- The remaining gap is Finding 4.

**Linux affinity FFI**
- The CPU set is a fixed 8192-bit array passed with its true size, and return codes are checked or deliberately ignored.
- `sched_getcpu` failures and CPUs outside the mask map to "no place".
- `assign` bounds places to `u8`/`u16` and rejects CPU numbers at or above 8192.