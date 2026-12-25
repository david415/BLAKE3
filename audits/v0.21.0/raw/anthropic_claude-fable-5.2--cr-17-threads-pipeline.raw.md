# Audit of `threads/src/pipeline.rs` (partition `cr-17-threads-pipeline`, v0.21.0)

**Result:** no Critical or High defects are confirmed in this partition. I found one Medium ordering defect, which holds only if `WakerSlot` (not in this partition) is lock-free as its API name implies, and one Low resource leak on 32-bit targets. Nothing was compiled or run; this is a read of the supplied file only.

The paste carries no line markers, so line numbers are approximate (`≈`); anchor on the symbol and the quoted text.

---

## Finding 1: the waiter's re-check after `register` uses `Acquire`, not `SeqCst` (lost wakeup)

- **Severity:** Medium. On x86-64 the defect is masked by TSO. The hang is realisable on weakly ordered targets.
- **Location:**
  - `Pipeline::poll_wait` (≈1740–1770)
  - `Pipeline::epoch_reached` (≈2305)
  - `Pipeline::try_take_room` (≈1838)
  - `Pipeline::try_reap_one` (≈2535–2550)
  - `Pipeline::drain_pieces` (≈2472)

**Failure scenario.** A store-buffering (Dekker) handshake is only sound if all four operations are `SeqCst`. Here the completing side is `SeqCst`, but the waiter's re-check is not.

1. Owner thread O is in `ready().await`, `message().await` or `room().await`. It runs `waker.register(cx)` and then re-checks completion with an `Acquire` load.
2. Worker thread N (or a `Room::drop` on another thread) does its `SeqCst` swap or `fetch_sub`, then calls `notify_after_seqcst()`.
3. Because O's load is not in the `SeqCst` total order, this execution is permitted: N's notify sees no registered waker, and O's load reads the pre-completion value.
4. O returns `Poll::Pending` with no wake coming. If this was the last in-flight message or room, `block_on` parks forever and an external executor never re-polls.

On AArch64 with RCpc (default on Apple Silicon, which this crate tunes for; also `-C target-cpu=native` on ARMv8.3+), LLVM may lower `Acquire` loads to `LDAPR`. `LDAPR` may be reordered ahead of a preceding `STLR`, which is exactly this window. RISC-V and POWER can also expose it, depending on how `register` writes its state.

**Evidence.**

Waiter side:
```rust
self.pipe_slot.waker.register(cx);
if let Some(r) = try_ready(self) {
    self.pipe_slot.waker.clear();
    return Poll::Ready(r);
}
```
```rust
let now = self.pipe_slot.group_completed[g].load(Ordering::Acquire);
```
```rust
if st.rooms.refs[i].load(Ordering::Acquire) == 0 {
```
```rust
SlotKind::WaitMulti { .. } => self.storage().slot_done[s].load(Ordering::Acquire),
```
```rust
... || !st.pieces[head as usize].done.load(Ordering::Acquire) {
```

Completing side, which is written for a `SeqCst` handshake:
```rust
finished(waker, || {
    completed.swap(epoch, Ordering::SeqCst);
});
...
fn finished(waker: &'static WakerSlot, publish: impl FnOnce()) {
    publish();
    waker.notify_after_seqcst();
}
```
```rust
let prev = RoomRefword::from_raw(unsafe { (*ref_ptr).fetch_sub(unused, Ordering::SeqCst) });
...
waker.notify_after_seqcst();
```

The doc comment on `poll_wait` itself says it is "preserving the Dekker waker handshake".

**Dependency to confirm.** `WakerSlot` is outside this partition. The finding stands if `notify_after_seqcst` has a lock-free "no waiter" fast path, as its name implies. It does not apply if `register` already ends with `fence(SeqCst)`, or if both sides take a lock.

**Recommended fix.** Use `Ordering::SeqCst` for the loads reached from the post-`register` `try_ready` closures: `group_completed`, `slot_done`, `pieces[..].done` and `rooms.refs`. Alternatively, call `core::sync::atomic::fence(Ordering::SeqCst)` immediately after `waker.register(cx)` in `poll_wait`. Add a Shuttle or loom test for register-versus-completion.

---

## Finding 2: a `PipeSlot` is leaked when `Rooms::new` panics after `PipeSlot::acquire` (32-bit targets)

- **Severity:** Low.
- **Location:** `Pipeline::create` (≈1650) and `Rooms::new` (≈250).

**Failure scenario.** On a 32-bit `std` target, call `Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 40_000 })`. This passes `pipeline_capacities`, since `messages + rooms < 2^29 - 1`.

- `rooms * ROOM_LEN + 64` exceeds `isize::MAX`, so `vec![0u8; size]` panics with "capacity overflow".
- From 65,536 rooms upward the `expect` fires instead.
- Both panics happen inside `PipeStorage::alloc`, after `PipeSlot::acquire` has popped or allocated a `'static` slot.
- No guard returns the slot to `FREE_PIPE_SLOTS`. Each caught panic permanently strands one slot: at least a 24 KiB action ring plus its completion lines.

On 64-bit targets the same failure is an allocator abort rather than a panic, so nothing leaks.

**Evidence.**
```rust
// Build all fallible caller-side arrays ... BEFORE taking a PipeSlot lease, allocating PipeStorage, ...
// so a layout panic in caller-side construction cannot leak process resources.
...
let (pipe_slot, next_group_epoch, next_loan_epoch) = PipeSlot::acquire(actions_cap, m);
let storage = PipeStorage::alloc(pipe_slot, tree, m, limits.rooms, p_cap, g_cap);
```
```rust
let size = if count == 0 { 0 } else { count.checked_mul(ROOM_LEN).and_then(|n| n.checked_add(64)).expect("rooms byte size fits usize") };
let backing = Box::into_raw(vec![0u8; size].into_boxed_slice());
```

**Recommended fix.** Either validate `rooms * ROOM_LEN + 64 <= isize::MAX` in `pipeline_capacities`, or construct `Rooms` before `PipeSlot::acquire`. A drop guard that calls `PipeSlot::release` on unwind would also work.

---

## Items that need a file outside this partition (not counted as findings)

- **`batch` re-reads the shape after validating it.** `assert_slots(batch.bytes(), batch.message_len(), batch.slot(), …)` runs on the value before it is moved. After the move, `hold.0.message_len()`, `.slot()` and `.bytes()` are called again and feed `from_raw_parts` in `run_multi_piece`. This is sound only if `Prepared` is sealed or an `unsafe trait`. If downstream safe code can implement it, an implementation that returns different values on the second call gives an out-of-bounds read. By contrast, `owned` calls `as_ref` exactly once.
- **Fork enforcement is partial.** `lanes::require()` is called in `create`, `alloc_piece_node` and `acquire_free_group`, but not on the `dispatch_actions` or `poll_wait` pending path. An inherited pooled Pipeline in a forked child, driven by an executor other than this crate's `block_on`, would wait forever unless `publish_actions` or `wake_for_waiting` checks for fork themselves.
- **Other unseen dependencies.** I assumed the following are correct: the `ActionArg` encoding of `NONE` and `ACTION_SME2`, the value of `ROOM_CLOSING_BIT`, a happens-before edge from `Source::publish_actions` to the worker (needed for the `Relaxed` pre-dispatch stores), and the kernels' handling of zero-length inputs.

---

## Invariants verified

**BLAKE3 tree shape**
- Room index 0 is always a full `ROOM_LEN` piece on all three dispatch paths, so `RoomValue::First` halves give the correct root for a one-room message.
- `merged_pieces + 1 == len.div_ceil(ROOM_LEN)` selects exactly the final piece, whether the last room is partial, full, or sealed by a zero-length commit.
- The lazy popcount merge in `merge_pieces`, `push_piece` and `finish_pieces` gives the left-full tree.
- `fold_multi_cvs` never exceeds its 6-entry stack with at most 63 whole pieces.
- `level`, `index` and `index << level` are used consistently.

**Key independence**
- Grouping uses only `SlotMode` (`Default`, `Plain`, `Custom`) and the public batch shape.
- `Custom` members get per-member trees via `slot_trees`; no key bytes are compared.
- A slot's tree is immutable from dispatch until its group, piece or slot completes.

**Memory safety and lifetimes**
- Room credit accounting balances, including the `ROOM_CREDITS - 1` refill, zero-length commits, abort, and unwinding.
- The writable suffix of a room and the committed ranges read by workers are disjoint.
- Every worker ends its `&PipeStorage` borrow before its completion store; the last multi-piece worker is protected by `slot_done`.
- The `Pipeline::drop` and `Room::drop` closing protocol accounts for every hold: `room_count` holds are reserved before the closing-bit stamp, and survivors release one each.
- Group and loan epochs stay monotonic across `PipeSlot` reuse, so a `Lent` guard cannot pass while a worker may still read.
- `owned` keeps the owner at a stable heap address and has an unwind guard around `as_ref`.
- Completion-line arrays in a reused slot are always at least as long as the Pipeline's group and message counts.

**Concurrency**
- `block_on`'s `woken` flag plus park token loses no wake, including when nested.
- `in_block_on` and `prepare_thread` use `try_with`, so they are safe during thread-local teardown.
- Action-ring capacity bounds hold for both `rooms == 0` and `rooms > 0`.