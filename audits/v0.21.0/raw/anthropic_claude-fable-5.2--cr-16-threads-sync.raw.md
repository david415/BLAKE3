# Audit of `cr-16-threads-sync` (`park.rs`, `finish.rs`, `waker.rs`, `action_ring.rs`, `pipeline_wire.rs`) at `db6038ea`

**No confirmed Critical, High or Medium defects in this partition.** There is one Low finding, and it depends on object lifetimes defined outside these five files. This is a read-through of the supplied source only: nothing was compiled, run or model-checked.

Focus areas 1 and 2 (BLAKE3 conformance, key independence) do not apply here. These files contain no compression, flag, counter, XOF or key-handling code; the only encoding is the `ActionArg` ticket bitfield, checked below.

## Finding L-1: cumulative piece and ticket counters panic the caller mid-job on 32-bit targets

- **Severity:** Low. It affects only 32-bit `std` targets (e.g. i686, armv7) and is unreachable on 64-bit. It also assumes a `Finish` / `Source` is reused across jobs, as the comments indicate; that lifetime is set in `lanes.rs`, which I was not given.
- **Location (line numbers by my count):**
  - `threads/src/finish.rs:40` (`SLEEPING`)
  - `threads/src/finish.rs:71` (`Finish::finished`)
  - `threads/src/finish.rs:85` (`Finish::wait`)
  - `threads/src/action_ring.rs:30` (`publish_slice`)
- **Failure scenario:** On a 32-bit target, one long-lived source processes 2³¹ pieces in total.
  1. The next job's `wait(target)` has `target >= SLEEPING` and panics at the assert, after that job's pieces are already published and workers are running them.
  2. Those workers' `fetch_add` calls then carry into bit 31, which is the `SLEEPING` flag. `finished_count()` masks that bit off and reports a count 2³¹ too low, and every later finisher sees a phantom sleeper.
  3. Independently, `publish_slice` panics at 2³² tickets.
  
  Whether the panic in step 1 is only a denial of service, or unwinds past buffers the workers still borrow, depends on the unwind guard around `wait` in `lanes.rs`.
- **Primary-source evidence:**
  - `pub(crate) const SLEEPING: usize = 1 << (usize::BITS - 1);`
  - `/// The pieces finished, all the source's jobs', and SLEEPING.` The field is private and is only ever changed by `fetch_add`, `fetch_or(SLEEPING)` and `fetch_and(!SLEEPING)`; there is no reset path.
  - `let before = self.state.fetch_add(n);`
  - `assert!(target < SLEEPING, "Finish target must stay below the SLEEPING flag bit");`
  - `let next = p.checked_add(args.len()).expect("Source action ticket counter exhausted");`
- **Recommended fix:** Rebase the counters when the source is quiescent. When `finished_count() == published` and no ticket is outstanding, subtract the common base from `published`, `state` and `claimed`. Alternatively, make these counters `u64` on every target and keep the flag in bit 63. If neither is done, make the exhaustion path abort the process rather than unwind out of `wait` with pieces in flight.

## Invariants verified

**`park.rs`**
- **No lost wake in the park handshake.** The worker does `fetch_or(bit)`, then `seq_fence()`, then `visible()`. The publisher publishes, fences, then does SeqCst loads of `parked`. Either the publisher sees the bit or the worker's check sees the work, including under Arm's weaker load ordering.
- **A wake spent on a departing worker is passed on.** `if word.fetch_and(!bit) & bit == 0 { self.wake_one(); return true; }` forwards it. Stale park tokens are harmless because the loop is `while word.load() & bit != 0 { thread::park(); }`.
- **Each parked worker is unparked by exactly one waker.** `wake_one_of` and `wake_all` take ownership of a bit via `fetch_and` / `swap(0)` before unparking.
- **Bit arithmetic is correct.** `1u64.wrapping_shl(me)` equals `1 << (me % 64)`, matching `parked[me / 64]` and `handles.chunks(64)`. The precedence in `bits >> worker & 1 == 1` and `word.load() & bit != 0` is as intended.
- **`owed` cannot be wrongly cleared.** A decrement never borrows into the generation because `count != 0` is checked first. Every publisher addition bumps the generation, so the empty-scan `compare_exchange(next, cleared)` can only succeed against the exact word it decremented. Generation wrap is benign because `<<` discards the carry. The count saturates at `u32::MAX`.
- **No underflow in `wake_for`.** `self.handles.len() - parked` is safe because each worker owns one bit.
- **Dropped or stale debt costs only parallelism.** It causes missed or spurious extra wakes, never stranded work.

**`finish.rs`**
- **The one-word handshake is sound.** The waiter's `fetch_or(SLEEPING)` and the finisher's `fetch_add(n)` are totally ordered on one atomic. Either the finisher sees the bit and unparks on `count == published`, or the waiter's returned count is already complete.
- **Spurious wakes are handled.** The waiter re-reads the count in a loop.
- **A late finisher is harmless.** If it runs after the owner has returned and published a new job, it sees `count != published` and does nothing, or at worst issues a spurious unpark.
- **No mutex poisoning path.** No code that can panic runs while `owner` is locked; in `own()`, `thread::current()` is evaluated before the lock is taken.
- **All accesses in this file are SeqCst**, via the wrapper types.

**`waker.rs`**
- **The cell is exclusively owned whenever touched.** It is only accessed after a CAS into `WRITING` (`register`, `clear`) or `WAKING` (`wake_slow`), so `unsafe impl Sync` is justified.
- **No user code runs while the cell is held.** `will_wake`, `replace` and `take` are the only operations inside. `clone`, `drop` and `wake` all run after the state is released; `wake` is abort-guarded.
- **`REGISTERED` implies the cell is `Some`.**
- **No lost wake.** A notifier that observes `WRITING`, `WAKING` or `IDLE` skips the wake. In every such interleaving its SeqCst completion precedes the waiter's `REGISTERED` store and fence, so the waiter's re-check sees completion. This covers the `will_wake` fast path too, which still fences.

**`action_ring.rs`**
- **The speculative read is safe.** Slot `c % cap` can only be overwritten after the publisher observes `claimed > c`. Since `claimed` is monotonic, a claimer whose read was torn or overwritten must fail its CAS.
- **A claimer never reads a stale slot.** The `Acquire` load of `published` synchronises with the `Release` store that follows the slot writes.
- **Capacity is enforced in release builds, before any slot is written.**
- **All shared fields are atomics**, so there is no data-race UB.

**`pipeline_wire.rs`**
- **`IndexRing` is bounds-safe.** Head and length arithmetic stays in range (`cap <= u32::MAX / 2`), and `push_back` asserts capacity.
- **`EventRing` never reallocates.** `push_back` asserts `len != capacity`. The manual `Unpin` impl is safe because there is no pin projection.
- **`ActionArg` fields are disjoint and round-trip.** `b` occupies bits 0–31, `a` bits 32–60 (asserted `<= MAX_A`), `kind` bits 61–62, SME2 bit 63. `Multi.piece` is asserted below `MULTI_CUSTOM_BIT`.
- **No `unsafe` in this file.**

## Obligations these files place on code I could not see

These are not findings; they are the caller contracts that the conclusions above depend on, and none of them is enforced locally. They need checking in the partitions that own `lanes.rs`, `lanes::sources`, `pipeline.rs` and the `*_sync` shims.

1. **`ACTION_SME2 == 1 << 63`.** `encode` / `decode` are only disjoint if this constant from `lanes::sources` is bit 63.
2. **`Finish` outlives late finishers.** `finished()` reads `self.published` and locks `self.owner` after the `fetch_add` that can release the waiter (for example via a stale park token). The `Finish` must not be freed while a worker can still be in that tail.
3. **`wait(target)` is called with `target == published`, after `own()` on the same thread.** The wake predicate is `count == published`, not `count >= target`. A smaller target, or a `poll` closure that publishes more to the same source, delays the wake until everything published has finished.
4. **Every publisher fences before `Park::wake_for` / `wake_one`,** and every completer performs a SeqCst operation before `notify_after_seqcst`.
5. **`publish_slice` has one publisher per ring,** since it reads `published` with `Relaxed`.
6. **Place masks passed to `set_places` have at least `ceil(workers / 64)` words.** `wake_one_of` indexes `m[i]` unchecked, so a short mask panics the publishing thread.
7. **`Action::near` is only a hint.** `take_one` does not return it, and a read after the claim can observe a later ticket's value.
8. **Fork safety is handled elsewhere.** Nothing here does so: after `fork()`, `parked` bits and `handles` refer to threads that do not exist in the child.
9. **The sync shims match their names.** `SeqAtomic*`, `seq_fence` and `spin` are assumed to be SeqCst atomics, a SeqCst fence and a bounded spin hint. They also need 64-bit atomics on every supported target.