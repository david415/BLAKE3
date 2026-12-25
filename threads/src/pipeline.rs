//! The one streaming API ([`Pipeline`]): messages fed through reusable
//! [`Room`]s, owned values (`owned`), borrowed slices (`lent`), or
//! [`Batch`]es, hashed across this crate's worker pool within a fixed
//! memory budget ([`Limits`]).
//!
//! Every call takes `&mut Pipeline`, and [`Message`], [`Room`], [`Lent`],
//! and [`Event`] hold no borrow of the pipeline. Bookkeeping on the
//! producer side needs no lock, tasks holding a pipeline and its tokens
//! move freely between threads, and worker threads write only into memory
//! the pipeline owns or took by value.
//!
//! Cross-CPU rings (message slots, rooms, short-message groups, piece nodes,
//! and source actions) cycle in FIFO order rather than LIFO, so cache lines
//! written or read by one worker core are reused only after a full lap of
//! the ring rather than immediately bounced to another core.

use crate::aligned::Aligned128;
use crate::lanes::places::{Kind as PlaceKind, Plan};
use crate::lanes::sources::Source;
use crate::lanes::{MEMBERS, Member, TASK_LEN, Task};
#[cfg(target_arch = "aarch64")]
use crate::pipeline_wire::ACTION_SME2;
use crate::pipeline_wire::{ActionArg, ActionExec, EventRing, IndexRing, ROOM_CLOSING_BIT, RoomRefword};
use crate::throughput::{Cv, LastCv, OwnedBatch, Prepared, TreeHasher, level_of};
use crate::{CHUNK_LEN, Hash, Mode, OUT_LEN};
use core::future::Future;
use core::marker::PhantomData;
use core::mem::MaybeUninit;
use core::pin::Pin;
// The primitives the Pipeline runs on: the standard library's here, and
// Shuttle's in tests/shuttle_pipeline.rs, which compiles this same file
// beside its own `pipeline_sync` and a stand-in for the pool.
use crate::pipeline_sync::{AtomicBool, AtomicU64, AtomicUsize, Mutex, Ordering, UnsafeCell, process_static, thread};
use core::task::{Context, Poll, Waker};
use std::sync::Arc;

/// Bytes in each [`Room`]: sixty-four chunks (64 KiB), a whole BLAKE3
/// subtree on a 64-byte boundary. Chosen by empirical measurement across
/// x86-64 (AVX2 and AVX-512) and ARM64 (NEON and SME2), where 64 KiB
/// reaches both the 32-lane AVX-512 chunk kernel and SME2's flat subtree
/// walk with one mechanism (`1 whole Room == 1 worker piece`).
pub const ROOM_LEN: usize = 64 * 1024;
const ROOM_LEVEL: u32 = level_of(ROOM_LEN as u64);

/// Minimum subtree size that benefits from the SME2 coprocessor (16 chunks).
const SME2_MIN_LEN: usize = 16 * CHUNK_LEN;

/// Maximum subtree pieces one in-memory message or batch splits into.
const MAX_SLOT_PIECES: usize = 64;

/// Initial reference credit placed on a [`Room`] when handed to the caller;
/// each `commit` consumes 1 credit locally on `&mut Room` without atomic RMW,
/// and `Room::drop` returns the unused credits in one atomic subtraction.
const ROOM_CREDITS: usize = 1 << 30;
const NONE: u32 = u32::MAX;

/// Move-insensitive heap array of uninitialized interior-mutable slots
/// (matching `Rooms::backing`): held by raw pointer rather than `Box<[...]>`,
/// so moving `Pipeline` by value never retags pointers derived from inline
/// values stored inside the array. The caller drops every initialized element
/// before dropping `RawSlots`; `Drop` frees the backing allocation itself.
struct RawSlots<T> {
    ptr: *mut UnsafeCell<MaybeUninit<T>>,
    len: usize,
}

// Sound: `RawSlots<T>` exclusively owns its heap allocation of `len` slots.
unsafe impl<T: Send> Send for RawSlots<T> {}

impl<T> RawSlots<T> {
    fn new(len: usize) -> Self {
        let v: Vec<UnsafeCell<MaybeUninit<T>>> = (0..len).map(|_| UnsafeCell::new(MaybeUninit::uninit())).collect();
        let ptr = Box::into_raw(v.into_boxed_slice()) as *mut UnsafeCell<MaybeUninit<T>>;
        RawSlots { ptr, len }
    }

    #[inline(always)]
    fn slot(&self, index: usize) -> *mut MaybeUninit<T> {
        assert!(index < self.len);
        // Sound: `index < self.len`, within the owned allocation.
        unsafe { (*self.ptr.add(index)).get() }
    }
}

impl<T> Drop for RawSlots<T> {
    fn drop(&mut self) {
        // Sound: `ptr` and `len` came from `Box::into_raw(boxed_slice)`; all
        // initialized elements have already been dropped (or leaked if the
        // Pipeline was forgotten), and `MaybeUninit<T>` has no drop glue.
        unsafe {
            drop(Box::from_raw(core::ptr::slice_from_raw_parts_mut(self.ptr, self.len)));
        }
    }
}

/// Fixed memory bounds for a [`Pipeline`].
///
/// # Trait implementations
///
/// - `Clone` duplicates both capacity bounds.
/// - `Copy` preserves both counts without reserving any storage.
/// - `Debug` reports the message and room counts.
/// - `Eq` identifies limits with equal bounds.
/// - `PartialEq` compares both counts by value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Messages open or in flight at once; as many finished [`Event`]s
    /// again may wait to be pulled.
    pub messages: usize,
    /// [`Room`]s of [`ROOM_LEN`] bytes for arriving message data.
    pub rooms: usize,
}

/// Completion of a message submitted to a [`Pipeline`].
pub enum Event<T, B = (), P = OwnedBatch> {
    Hashed { tag: T, hash: Hash, owner: Option<B> },
    Aborted { tag: T, owner: Option<B> },
    Batch { tag: T, batch: P, digests: Box<[[u8; 32]]> },
}

/// An open message on a [`Pipeline`].
///
/// Every `Message` goes back to its Pipeline: to [`Pipeline::end`], or to
/// [`Pipeline::abort`] when its bytes will not all come. Dropping one
/// panics. In async code an early return through `?` drops what the task
/// holds, so give the message to `abort` before returning the error.
///
/// # Trait implementations
///
/// - `Drop` panics on an unfinished message unless the thread is already
///   unwinding; dropping is not cancellation.
#[must_use = "end, abort, or hand the message's bytes over; dropping an unfinished Message stops the program"]
pub struct Message {
    pipeline_id: u64,
    slot: u32,
}

impl Message {
    #[inline(always)]
    fn take_for(self, pipeline_id: u64) -> u32 {
        assert_eq!(self.pipeline_id, pipeline_id, "Message belongs to a different Pipeline");
        let slot = self.slot;
        core::mem::forget(self);
        slot
    }
}

impl Drop for Message {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            panic!("blake3-servil: a Pipeline Message was dropped without end, abort, owned, lent, or batch");
        }
    }
}

/// Guard for a message hashed in place on loan ([`Pipeline::lent`]).
///
/// Hold this guard until its message's event has been taken. Dropped
/// while a worker may still read the bytes (before the message is
/// hashed), it stops the process: no worker reads freed memory.
///
/// # Trait implementations
///
/// - `Drop` stops the process (an abort, not a panic) while the loan's
///   hashing has not finished, even where no worker has been given it yet
///   or its Pipeline is gone; once it has finished, the guard may be
///   dropped before its event is taken. The guard reads a monotonic count
///   of its slot's finished work: after its Pipeline was dropped with the
///   loan still not handed to a worker, and a later Pipeline has reused
///   the same slot, the drop may pass though the loan was never hashed,
///   and no worker reads its bytes then either.
#[must_use = "hold the guard until the message's event; dropping an active loan aborts the process"]
pub struct Lent<'a> {
    completed: &'static AtomicU64,
    epoch: u64,
    _bytes: PhantomData<&'a [u8]>,
}

impl Drop for Lent<'_> {
    #[inline]
    fn drop(&mut self) {
        if self.completed.load(Ordering::Acquire) < self.epoch {
            stop_process("blake3-servil: a Pipeline Lent guard was dropped before its message finished hashing\n");
        }
    }
}

/// Say why, and end the process: a breach after which a worker would read
/// freed memory. As the pool's own stop, the words go straight to
/// descriptor 2: `std::io::stderr` takes a lock, and a thread that holds
/// it while it waits for this one would wait for ever.
#[cold]
#[inline(never)]
fn stop_process(why: &str) -> ! {
    crate::lanes::stop(why)
}

use crate::waker::WakerSlot;

/// Lock-free pre-allocated rooms buffer and per-room credit reference counts.
/// Aligned to its own 128-byte cache-line pair.
#[repr(align(128))]
struct Rooms {
    /// 64-byte-aligned start of the `count * ROOM_LEN` room bytes inside
    /// `backing`, kept as a raw pointer so callers and workers alias disjoint
    /// sub-slices without violating `Box`'s uniqueness.
    buf: *mut u8,
    /// Original `Box<[u8]>` backing allocation (`count * ROOM_LEN + 64` bytes
    /// when `count > 0`, empty when `count == 0`), reconstructed via
    /// `Box::from_raw` in `Drop`. Keeping 1-byte element alignment lets
    /// `vec![0u8; size]` route through `alloc_zeroed` (`calloc` / OS lazy
    /// demand-zero pages on standard allocators).
    backing: *mut [u8],
    count: usize,
    refs: Box<[AtomicUsize]>,
}

// Sound: `backing` owns the boxed `[u8]` buffer (with `buf` pointing to the
// 64-byte-aligned `count * ROOM_LEN` slice inside it) until `Rooms::drop`
// runs (after `PipeStorage`'s final holder drops and every worker task has
// published completion); what may touch which bytes is governed by `refs`.
unsafe impl Send for Rooms {}
// Sound: shared `&Rooms` accesses are disjoint because `Room::bytes_mut`
// requires `&mut` on the unwritten suffix while `Pipeline::commit` advances
// the writable offset, atomic `refs` counts prevent room reuse until all
// worker reads finish, and the backing allocation stays live until
// `PipeStorage` has zero holders and zero in-flight tasks.
unsafe impl Sync for Rooms {}

impl Drop for Rooms {
    fn drop(&mut self) {
        // Sound: `backing` came from `Box::into_raw` of a boxed `[u8]`, and
        // `Rooms::drop` runs only once `PipeStorage` has zero live holders and
        // zero in-flight worker tasks.
        unsafe { drop(Box::from_raw(self.backing)) };
    }
}

impl Rooms {
    fn new(count: usize) -> Self {
        let size = if count == 0 { 0 } else { count.checked_mul(ROOM_LEN).and_then(|n| n.checked_add(64)).expect("rooms byte size fits usize") };
        let backing = Box::into_raw(vec![0u8; size].into_boxed_slice());
        let raw = backing.cast::<u8>();
        // Sound: when `count == 0`, `align_offset(64)` is unused (no room
        // exists); when `count > 0`, `size == count * ROOM_LEN + 64` and
        // `align_offset(64) < 64`.
        let buf = if count == 0 { raw } else { unsafe { raw.add(raw.align_offset(64)) } };
        Rooms { buf, backing, count, refs: (0..count).map(|_| AtomicUsize::new(0)).collect() }
    }

    #[inline(always)]
    fn room_ptr(&self, index: usize) -> *mut u8 {
        assert!(index < self.count, "room index out of bounds");
        // Sound: `index < self.count`, so `index * ROOM_LEN` lies inside the
        // `count * ROOM_LEN`-byte allocation at `self.buf`.
        unsafe { self.buf.add(index * ROOM_LEN) }
    }

    #[inline(always)]
    fn init_taken(&self, idx: u32) {
        self.refs[idx as usize].store(ROOM_CREDITS, Ordering::Relaxed);
    }

    #[inline(always)]
    fn release_n(&self, index: u32, n: usize) -> bool {
        self.refs[index as usize].fetch_sub(n, Ordering::SeqCst) == n
    }
}

struct MemberGroup {
    task: UnsafeCell<Task>,
    rooms: UnsafeCell<[u32; MEMBERS]>,
    slots: UnsafeCell<[u32; MEMBERS]>,
    per_member_slots: UnsafeCell<bool>,
    epoch: UnsafeCell<u64>,
}

/// Recycled `'static` worker-facing slot (`Source`, `WakerSlot`, and monotonic
/// completion lines for [`Lent`] guards).
///
/// Pool workers touch `source` (while scanning `REGISTERED`), `waker` (after
/// publishing task completion or when `Room::drop` wakes a waiter), and the
/// monotonic completion lines (`group_completed`, `loan_completed`). Keeping
/// this handle alive for the process lets per-`Pipeline` [`PipeStorage`]
/// (`Rooms`, groups, pieces, slots, and hashes) be freed cleanly on drop with
/// zero worker-side epoch fences, no worker grace period or join in
/// `Pipeline::drop`, and zero `holders` atomics on [`Pipeline::lent`] /
/// [`Lent::drop`] (#465). Matched exact-tier first then best-fit via per-tier
/// stacks indexed by power-of-two tier capacity (minimum 1,024: a 24 KiB
/// action ring on multi-worker pools, or 0 action slots on one-thread pools,
/// plus per-tier loan completion lines and up to 256 group completion lines),
/// so ascending `Limits` keep retained action-ring and loan-line tier units
/// below `2x` the largest tier at peak concurrency (while capped group lines
/// and fixed per-slot headers scale linearly with distinct retained tiers) and
/// acquisition is O(tiers) independent of peak count.
struct PipeSlot {
    source: Source,
    waker: WakerSlot,
    /// Per-group monotonic completion epochs (at most 256 cache-line-isolated
    /// `AtomicU64`s); short `Lent` guards borrow directly from here.
    group_completed: Box<[Aligned128<AtomicU64>]>,
    /// Per-slot monotonic completion epochs for multi-piece (`> TASK_LEN`)
    /// `Lent` guards; `cap / MAX_SLOT_PIECES >= Limits.messages` always holds.
    loan_completed: Box<[Aligned128<AtomicU64>]>,
}

/// Recycled `PipeSlot` entry in `FREE_PIPE_SLOTS`, transferring the slot's
/// monotonic group/loan epoch counters under the free-list lock without
/// extra atomics on `PipeSlot`.
struct FreeSlot {
    slot: &'static PipeSlot,
    next_group_epoch: u64,
    next_loan_epoch: u64,
}

const MIN_SLOT_SHIFT: u32 = 10; // 1,024 actions
const SLOT_TIERS: usize = 28; // 2^10 .. 2^37 actions (covers all admitted 64-bit Limits)

#[inline]
fn slot_tier(cap: usize) -> usize {
    (cap.trailing_zeros() - MIN_SLOT_SHIFT) as usize
}

process_static! {
    /// Recycled `'static` worker-facing `PipeSlot`s grouped by power-of-two
    /// action-ring tier so exact-tier hits are O(1) and best-fit fallback is
    /// O(SLOT_TIERS), never scanning the historical peak count.
    static FREE_PIPE_SLOTS: Mutex<[Vec<FreeSlot>; SLOT_TIERS]> = Mutex::new([const { Vec::new() }; SLOT_TIERS]);
}

#[cfg(any(test, shuttle))]
process_static! {
    /// The `PipeSlot`s made so far in this process (or Shuttle run).
    static PIPE_SLOTS_MADE: AtomicUsize = AtomicUsize::new(0);
}

#[cfg(any(test, shuttle))]
process_static! {
    /// Live `PipeStorage` allocations not yet freed (tests and Shuttle leak checks).
    static LIVE_STORAGES: AtomicUsize = AtomicUsize::new(0);
}

#[cfg(shuttle)]
struct OwnedPipeSlotPtr(*mut PipeSlot);

#[cfg(shuttle)]
// Sound: only pushed at creation and drained in `free_storages_for_model`
// after all Shuttle worker threads have joined.
unsafe impl Send for OwnedPipeSlotPtr {}

#[cfg(shuttle)]
process_static! {
    /// Original `Box::into_raw` owning pointers for model teardown so
    /// `free_storages_for_model` frees the run's `PipeSlot`s without casting
    /// `&'static PipeSlot` back to `*mut`.
    static MODEL_OWNED_PIPE_SLOTS: Mutex<Vec<OwnedPipeSlotPtr>> = Mutex::new(Vec::new());
}

/// The model's alone (tests/shuttle_pipeline.rs): verifies all `PipeStorage`s
/// were freed and frees the run's `PipeSlot`s at its end.
#[cfg(shuttle)]
#[allow(dead_code)]
#[path = "../tests/model/storages.rs"]
pub(crate) mod model_storages;

#[derive(Clone, Copy, PartialEq, Eq)]
enum DispatchMode {
    Pooled,
    CallerOnly,
}

impl PipeSlot {
    fn required_action_capacity(actions: usize, messages: usize, mode: DispatchMode) -> usize {
        let need = match mode {
            DispatchMode::Pooled => actions,
            DispatchMode::CallerOnly => messages * MAX_SLOT_PIECES,
        };
        need.max(1024).checked_next_power_of_two().expect("admitted action capacity fits power of two")
    }

    fn alloc_slot(cap: usize, mode: DispatchMode) -> &'static PipeSlot {
        let max_slots = cap / MAX_SLOT_PIECES;
        let max_groups = max_slots.clamp(4, 256);
        #[cfg(any(test, shuttle))]
        PIPE_SLOTS_MADE.fetch_add(1, Ordering::Relaxed);
        // A one-thread pool never registers a `Source` or dispatches tickets to
        // workers, so keep its ticket ring empty while retaining stable waker
        // and group/loan completion lines for synchronous execution.
        let source = match mode {
            DispatchMode::Pooled => Source::with_actions(cap, PipeStorage::run_action),
            DispatchMode::CallerOnly => Source::new(),
        };
        let raw = Box::into_raw(Box::new(PipeSlot {
            source,
            waker: WakerSlot::new(),
            group_completed: (0..max_groups).map(|_| Aligned128(AtomicU64::new(0))).collect(),
            loan_completed: (0..max_slots).map(|_| Aligned128(AtomicU64::new(0))).collect(),
        }));
        #[cfg(shuttle)]
        MODEL_OWNED_PIPE_SLOTS.lock().unwrap().push(OwnedPipeSlotPtr(raw));
        // Sound: `raw` stays live for the process (freed only after all Shuttle
        // worker threads join in `model_storages::free_storages_for_model`).
        unsafe { &*raw }
    }

    fn acquire(actions: usize, messages: usize) -> (&'static PipeSlot, u64, u64) {
        let mode = if crate::lanes::pool_has_workers() { DispatchMode::Pooled } else { DispatchMode::CallerOnly };
        let cap = Self::required_action_capacity(actions, messages, mode);
        let tier = slot_tier(cap);
        if let Some(FreeSlot { slot, next_group_epoch, next_loan_epoch }) = FREE_PIPE_SLOTS.lock().unwrap()[tier..].iter_mut().find_map(Vec::pop) {
            return (slot, next_group_epoch, next_loan_epoch);
        }
        (Self::alloc_slot(cap, mode), 1, 1)
    }

    fn release(slot: &'static PipeSlot, next_group_epoch: u64, next_loan_epoch: u64) {
        let tier = slot_tier(slot.loan_completed.len() * MAX_SLOT_PIECES);
        FREE_PIPE_SLOTS.lock().unwrap()[tier].push(FreeSlot { slot, next_group_epoch, next_loan_epoch });
    }
}

/// Per-`Pipeline` heap-allocated backing storage (`Rooms`, short-message
/// groups, piece nodes, per-slot buffers, and completion flags), freed cleanly
/// when its `Pipeline` and any surviving [`Room`]s drop (#465).
pub(crate) struct PipeStorage {
    slot: crate::pipeline_sync::SlotRef<PipeSlot>,
    tree: TreeHasher,
    rooms: Rooms,
    groups: Box<[MemberGroup]>,
    /// Per-slot prepared mode, written by the owner only when a slot opens via
    /// `message_with` (`OverrideOpenMode::install`) before any work for that
    /// slot is dispatched, and read-only by workers until the slot finishes.
    /// Default `message()` slots leave this untouched.
    slot_trees: Box<[UnsafeCell<TreeHasher>]>,
    hashes: Box<[UnsafeCell<[u8; OUT_LEN]>]>,
    cvs: Box<[UnsafeCell<PieceValues>]>,
    slot_done: Box<[Aligned128<AtomicBool>]>,
    tasks_left: Box<[Aligned128<AtomicUsize>]>,
    multi: Box<[UnsafeCell<MultiDesc>]>,
    pieces: Box<[PieceNode]>,
    /// Who holds this storage: its `Pipeline` while alive (1), plus teardown
    /// reservations for surviving [`Room`]s stamped with `ROOM_CLOSING_BIT`.
    holders: Aligned128<AtomicUsize>,
}

// Sound: each mutable location inside `PipeStorage` has one writer at a time
// governed by its slot, group, or piece state: the owner before dispatch, a
// single worker per slot/group/piece — or disjoint elements/fields of
// `cvs[slot]` written concurrently by distinct multi-piece workers and joined
// by the `tasks_left` AcqRel countdown — until the completion store, and the
// owner again after observing it. `PipeStorage` stays live at its heap address
// until every task has published completion and `holders` reaches 0.
unsafe impl Send for PipeStorage {}
// Sound: concurrent worker and owner accesses to `PipeStorage` fields are
// disjointly synchronized by slot/group/piece atomics and `holders`/`tasks_left`.
unsafe impl Sync for PipeStorage {}

impl PipeStorage {
    /// Give up `n` holds on `st` (`Pipeline::drop` or surviving `Room::drop`):
    /// when `holders` reaches 0, free `PipeStorage` cleanly.
    ///
    /// # Safety
    ///
    /// `n > 0`, `st` must point to a live `PipeStorage` allocated by
    /// `PipeStorage::alloc`, and the caller must exclusively surrender `n`
    /// counted holds in `(*st).holders` without touching `*st` afterwards.
    /// Releasing the Pipeline's initial hold is valid only after `Pipeline::drop`
    /// has verified zero outstanding worker work, returned local room credits,
    /// and reserved one hold per surviving `Room` before stamping
    /// `ROOM_CLOSING_BIT`; each surviving `Room::drop` releases only its unique
    /// reserved hold (`n = 1`).
    #[inline(never)]
    unsafe fn release_n(st: *mut PipeStorage, n: usize) {
        // Sound: caller's safety contract guarantees `st` is live and owns `n`
        // references in `holders`. When `fetch_sub(n, AcqRel)` returns `n`,
        // every worker task has already published completion (leaving zero
        // references into `*st`), and no `Pipeline` or `Room` retains any
        // pointer to `*st`.
        if unsafe { (*st).holders.fetch_sub(n, Ordering::AcqRel) } == n {
            // Sound: `holders` reached 0, so no other holder or worker retains
            // access to `*st`. Under Shuttle, poison `slot` before quarantine so
            // any late worker access panics deterministically.
            unsafe { (*st).slot.poison() };
            #[cfg(any(test, shuttle))]
            LIVE_STORAGES.fetch_sub(1, Ordering::Relaxed);
            crate::pipeline_sync::retire_storage!(st);
        }
    }

    fn alloc(slot: &'static PipeSlot, tree: TreeHasher, messages: usize, rooms: usize, pieces: usize, groups: usize) -> *mut PipeStorage {
        #[cfg(any(test, shuttle))]
        LIVE_STORAGES.fetch_add(1, Ordering::Relaxed);
        let raw = Box::into_raw(Box::new(PipeStorage {
            slot: crate::pipeline_sync::SlotRef::new(slot),
            slot_trees: (0..messages).map(|_| UnsafeCell::new(tree.clone())).collect(),
            tree,
            rooms: Rooms::new(rooms),
            groups: (0..groups)
                .map(|_| MemberGroup {
                    task: UnsafeCell::new(Task::members(None)),
                    rooms: UnsafeCell::new([NONE; MEMBERS]),
                    slots: UnsafeCell::new([NONE; MEMBERS]),
                    per_member_slots: UnsafeCell::new(false),
                    epoch: UnsafeCell::new(0),
                })
                .collect(),
            hashes: (0..messages).map(|_| UnsafeCell::new([0u8; OUT_LEN])).collect(),
            cvs: (0..messages).map(|_| UnsafeCell::new(PieceValues { whole: [Cv::unset(); MAX_SLOT_PIECES], last: None })).collect(),
            slot_done: (0..messages).map(|_| Aligned128(AtomicBool::new(true))).collect(),
            tasks_left: (0..messages).map(|_| Aligned128(AtomicUsize::new(0))).collect(),
            multi: (0..messages).map(|_| UnsafeCell::new(MultiDesc::empty())).collect(),
            pieces: (0..pieces)
                .map(|_| PieceNode {
                    slot: UnsafeCell::new(0),
                    room: UnsafeCell::new(0),
                    offset: UnsafeCell::new(0),
                    len: UnsafeCell::new(0),
                    index: UnsafeCell::new(0),
                    out: Aligned128(UnsafeCell::new(RoomValue::Whole(Cv::unset()))),
                    done: Aligned128(AtomicBool::new(true)),
                    next: UnsafeCell::new(NONE),
                })
                .collect(),
            holders: Aligned128(AtomicUsize::new(1)),
        }));
        crate::pipeline_sync::register_storage!(raw);
        raw
    }
}

/// Reusable `ROOM_LEN`-byte buffer for arriving message bytes.
///
/// # Trait implementations
///
/// - `Drop` returns the unused credits; workers retain access to committed
///   bytes until they finish.
/// - `Send` lets another thread take the token and its exclusive access to
///   the writable bytes.
/// - `Sync` permits sharing a reference; writing still requires an
///   exclusive borrow.
#[must_use = "commit from the room; a dropped Room gives back what is left of it"]
pub struct Room {
    pipeline_id: u64,
    index: u32,
    offset: u32,
    commits: u32,
    ptr: *mut u8,
    storage: core::ptr::NonNull<PipeStorage>,
}

// Sound: a Room is the only way to its uncommitted bytes, and its other fields
// are plain values; `*storage` stays live until `Room::drop` releases its
// credits (or its `ROOM_CLOSING_BIT` hold).
unsafe impl Send for Room {}
// Sound: `&Room` only exposes immutable room bounds/index and synchronized
// atomic operations on `*self.storage`.
unsafe impl Sync for Room {}

impl Room {
    #[inline(always)]
    fn storage(&self) -> &PipeStorage {
        // Sound: this Room's live credit (or `ROOM_CLOSING_BIT` hold after
        // `Pipeline::drop`) keeps `*self.storage` live until `Room::drop`.
        unsafe { self.storage.as_ref() }
    }

    /// Remaining writable bytes in this room, starting on a 64-byte boundary.
    #[inline(always)]
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        let rem = ROOM_LEN - self.offset as usize;
        // Sound: the bytes from `offset` to the room's end are this Room's
        // alone: committed bytes lie before `offset`, and no other Room has
        // this index while this one's credits are out (take_credit).
        unsafe { core::slice::from_raw_parts_mut(self.as_mut_ptr(), rem) }
    }

    /// Pointer to the start of the remaining writable bytes.
    #[inline(always)]
    pub fn as_mut_ptr(&mut self) -> *mut u8 {
        // Sound: `offset` is at most ROOM_LEN, inside or one past the room.
        unsafe { self.ptr.add(self.offset as usize) }
    }

    /// Number of writable bytes remaining in this room.
    #[inline(always)]
    pub fn len(&self) -> usize {
        ROOM_LEN - self.offset as usize
    }

    /// Take one of this Room's credits for a commit: the pool counts a
    /// Room free when all ROOM_CREDITS are back, each commit's from the
    /// worker that finishes it and the rest from the Room's drop. A Room
    /// never gives out its last: before that it takes a new set, so the
    /// pool cannot count it free while the caller holds it. An empty
    /// commit moves the Room on by nothing, so one Room can take them
    /// without end (BLAKE3 #418: after ROOM_CREDITS of them a second Room
    /// was made over the same bytes).
    #[inline(always)]
    fn take_credit(&mut self) {
        if self.commits as usize == ROOM_CREDITS - 1 {
            self.storage().rooms.refs[self.index as usize].fetch_add(ROOM_CREDITS - 1, Ordering::Relaxed);
            self.commits = 0;
        }
        self.commits += 1;
    }
}

#[cfg(test)]
impl Room {
    /// Leave this Room `left` of its credits, as that many short of
    /// ROOM_CREDITS commits would.
    fn spend_all_but(&mut self, left: u32) {
        let spent = ROOM_CREDITS as u32 - left;
        self.storage().rooms.release_n(self.index, spent as usize);
        self.commits += spent;
    }
}

impl Drop for Room {
    #[inline]
    fn drop(&mut self) {
        let unused = ROOM_CREDITS - (self.commits as usize);
        // End the `&PipeStorage` borrow strictly BEFORE `fetch_sub`: on the
        // non-closing path (`prev & ROOM_CLOSING_BIT == 0`), once `fetch_sub`
        // drops `refs[i]` to 0, a concurrent `Pipeline::drop` may immediately
        // free `*self.storage`, so that path touches only `&'static WakerSlot`
        // afterwards. On the closing path, `Pipeline::drop` reserved a
        // `holders` ref keeping `*self.storage` live until `PipeStorage::release`.
        let (waker, ref_ptr) = {
            let st = self.storage();
            (&st.slot.get().waker, core::ptr::addr_of!(st.rooms.refs[self.index as usize]))
        };
        // Sound: `ref_ptr` points to `rooms.refs[self.index]` inside `*self.storage`,
        // which stays live until this `SeqCst` subtraction completes.
        let prev = RoomRefword::from_raw(unsafe { (*ref_ptr).fetch_sub(unused, Ordering::SeqCst) });
        if prev.is_closing() {
            // `Pipeline::drop` stamped `ROOM_CLOSING_BIT` after all worker
            // tasks finished and reserved a `holders` ref for this Room; drop
            // that hold so the last survivor frees `PipeStorage` cleanly.
            assert_eq!(prev.credits(), unused, "surviving room ref count");
            // Sound: `Pipeline::drop` reserved one hold in `holders` for every
            // room that saw `prev != 0` when stamping `ROOM_CLOSING_BIT`, and
            // this `Room::drop` consumes that unique hold once and never reads
            // `self.storage` again.
            unsafe { PipeStorage::release_n(self.storage.as_ptr(), 1) };
        } else if prev.credits() == unused {
            // Even if `Pipeline::drop` raced right after `fetch_sub` and freed
            // `PipeStorage`, `waker` lives in `&'static PipeSlot` and waking it
            // is benign.
            waker.notify_after_seqcst();
        }
    }
}

struct PieceNode {
    slot: UnsafeCell<u32>,
    room: UnsafeCell<u32>,
    offset: UnsafeCell<u32>,
    len: UnsafeCell<u32>,
    index: UnsafeCell<u64>,
    out: Aligned128<UnsafeCell<RoomValue>>,
    done: Aligned128<AtomicBool>,
    next: UnsafeCell<u32>,
}

#[derive(Clone, Copy)]
enum RoomValue {
    // A first room might be the whole message. Keep both children of its root.
    First([Cv; 2]),
    Whole(Cv),
    Last(LastCv),
}

struct PieceValues {
    whole: [Cv; MAX_SLOT_PIECES],
    last: Option<LastCv>,
}

/// Split-work payload kind inside [`MultiDesc`]: keeps batch-only fields
/// (`message_len`, `slot_len`, `per_part`, `count`, non-null `digests`)
/// disjoint from multi-piece slice fields (`total_len`, `piece_level`,
/// `loan_epoch`) so mixed combinations are unrepresentable.
#[derive(Clone, Copy)]
enum MultiKind {
    Batch { message_len: usize, slot_len: usize, per_part: usize, count: usize, digests: core::ptr::NonNull<[u8; OUT_LEN]> },
    Slice { total_len: usize, piece_level: u32, loan_epoch: u64 },
}

#[derive(Clone, Copy)]
struct MultiDesc {
    input: *const u8,
    pieces: usize,
    kind: MultiKind,
}

const _: () = assert!(core::mem::size_of::<MultiDesc>() <= 64);

impl MultiDesc {
    fn empty() -> Self {
        Self { input: core::ptr::null(), pieces: 0, kind: MultiKind::Slice { total_len: 0, piece_level: level_of(TASK_LEN as u64), loan_epoch: 0 } }
    }
}

/// The last thing a worker does for a task: `publish` stores the task's
/// completion, then `waker` (living in `&'static PipeSlot`) wakes the owner.
/// Every reference into `PipeStorage` ends BEFORE `publish` runs so that once
/// `publish` completes, `Pipeline::drop` may immediately free `PipeStorage`
/// without any worker holding a dangling reference or touching freed memory.
/// A wake that reaches a later `Pipeline` reusing the same `PipeSlot` is a
/// benign spurious wake (tests/shuttle_waker.rs checks `WakerSlot` under late
/// finishers).
#[inline(always)]
fn finished(waker: &'static WakerSlot, publish: impl FnOnce()) {
    publish();
    waker.notify_after_seqcst();
}

impl PipeStorage {
    /// Prepared mode selected by `custom`: either `slot_trees[slot]` (written
    /// by `OverrideOpenMode::install` before dispatch and immutable until
    /// completion) or the Pipeline's default `tree`.
    #[inline(always)]
    fn tree_for(&self, slot: usize, custom: bool) -> &TreeHasher {
        if custom {
            // Sound: the action (or owner-side `SlotMeta::mode`) selects
            // `slot_trees[slot]` only for a slot opened via `message_with`,
            // whose tree stays read-only until all work for `slot` finishes.
            unsafe { &*self.slot_trees[slot].get() }
        } else {
            &self.tree
        }
    }

    fn tree_for_worker(&self, slot: usize, custom: bool, use_sme2: bool) -> TreeHasher {
        let base = self.tree_for(slot, custom);
        if use_sme2 { base.clone() } else { base.clone().on_this_core() }
    }

    unsafe fn run_action(ctx: *const (), arg: u64, use_sme2: bool) {
        // Sound: `ctx` is the `*const PipeStorage` its Pipeline dispatched
        // with, valid until this task publishes completion below. Every
        // `&PipeStorage` borrow passed to `run_group`, `run_room_piece`,
        // `run_multi_piece`, and `finish_multi_slot` ends strictly BEFORE the
        // worker executes its completion atomic (`swap` or `tasks_left.fetch_sub`)
        // so `Pipeline::drop` may immediately free `*st` once the final
        // completion store executes.
        let st = ctx as *const PipeStorage;
        match ActionArg::decode(arg) {
            ActionArg::Group { group, custom_slot } => {
                // Sound: `*st` stays live until `group_completed[group].swap(SeqCst)` below.
                let (waker, completed, epoch) = unsafe { &*st }.run_group(group as usize, custom_slot, use_sme2);
                finished(waker, || {
                    completed.swap(epoch, Ordering::SeqCst);
                });
            }
            ActionArg::RoomPiece { pnode, exec } => {
                // Sound: `*st` stays live until `pnode.done.swap(SeqCst)` below.
                let (waker, done_ptr) = unsafe { &*st }.run_room_piece(pnode as usize, exec.is_custom(), use_sme2);
                finished(waker, || {
                    // Sound: `done_ptr` points to `pieces[pnode].done` inside `*st`,
                    // live until this `SeqCst` swap completes.
                    unsafe { (*done_ptr).swap(true, Ordering::SeqCst) };
                });
            }
            ActionArg::Multi { slot, piece, exec } => {
                let slot = slot as usize;
                let custom = exec.is_custom();
                // Sound: `*st` stays live until `tasks_left.fetch_sub(AcqRel)` below.
                let tasks_left_ptr = unsafe { &*st }.run_multi_piece(slot, piece as usize, custom, use_sme2);
                // `&*st` borrow has ended; non-last pieces touch nothing in `*st`
                // during or after this decrement.
                // Sound: `tasks_left_ptr` points to `tasks_left[slot]` inside `*st`,
                // live until this `AcqRel` decrement completes.
                if unsafe { (*tasks_left_ptr).fetch_sub(1, Ordering::AcqRel) } == 1 {
                    // Sound: returning 1 means this worker is the last piece of
                    // `slot`, so `*st` remains live until `slot_done.swap(SeqCst)` below.
                    let (waker, done_ptr, loan_mark) = unsafe { &*st }.finish_multi_slot(slot, custom);
                    if let Some((loan_completed, epoch)) = loan_mark {
                        loan_completed.store(epoch, Ordering::Release);
                    }
                    finished(waker, || {
                        // Sound: `done_ptr` points to `slot_done[slot]` inside `*st`,
                        // live until this `SeqCst` swap completes.
                        unsafe { (*done_ptr).swap(true, Ordering::SeqCst) };
                    });
                }
            }
        }
    }

    fn run_custom_members(&self, members: &[Member], slots: &[u32], use_sme2: bool) {
        let mut short_idx = [0usize; MEMBERS];
        let mut n_short = 0usize;
        for (i, m) in members.iter().enumerate() {
            if m.len <= crate::BLOCK_LEN {
                short_idx[n_short] = i;
                n_short += 1;
            } else {
                assert_ne!(slots[i], NONE, "custom member slot must be populated");
                let tree = self.tree_for_worker(slots[i] as usize, true, use_sme2);
                // Sound: the submission keeps each member's input bytes readable and
                // its 32-byte digest slot writable until `group_completed` publishes.
                let bytes = unsafe { core::slice::from_raw_parts(m.input, m.len) };
                let digest = *tree.hash(bytes).as_bytes();
                // Sound: each member has its own output slot, live until completion.
                unsafe { m.out.cast::<[u8; OUT_LEN]>().write(digest) };
            }
        }
        if n_short >= 2 {
            blake3_servil_core::__private::hash_independent_one_block(
                n_short,
                |j| {
                    let s = slots[short_idx[j]];
                    assert_ne!(s, NONE, "custom member slot must be populated");
                    self.tree_for(s as usize, true)
                },
                |j| {
                    let m = members[short_idx[j]];
                    // Sound: each member's bytes stay readable until `group_completed` publishes.
                    unsafe { core::slice::from_raw_parts(m.input, m.len) }
                },
                |j, digest| {
                    let m = members[short_idx[j]];
                    // Sound: each member has its own writable 32-byte output slot.
                    unsafe { m.out.cast::<[u8; OUT_LEN]>().write(digest) };
                },
            );
        } else if n_short == 1 {
            let i = short_idx[0];
            let m = members[i];
            assert_ne!(slots[i], NONE, "custom member slot must be populated");
            let tree = self.tree_for_worker(slots[i] as usize, true, use_sme2);
            // Sound: the submission keeps `m.input` readable and `m.out` writable until completion.
            let bytes = unsafe { core::slice::from_raw_parts(m.input, m.len) };
            let digest = *tree.hash(bytes).as_bytes();
            // Sound: each member has its own writable 32-byte output slot.
            unsafe { m.out.cast::<[u8; OUT_LEN]>().write(digest) };
        }
    }

    fn run_group(&self, group_idx: usize, custom_slot: u32, use_sme2: bool) -> (&'static WakerSlot, &'static AtomicU64, u64) {
        let group = &self.groups[group_idx];
        // Sound: the owner wrote this group's task, per-member slot list (when
        // `per_member_slots` is true), epoch, and metas before dispatching the
        // group (`publish_open`), and carried `custom_slot` in the action
        // argument. Every slot referenced by `custom_slot` or `group.slots`
        // stays immutable until `group_completed[group_idx]` reaches `epoch`.
        let task = unsafe { &*group.task.get() };
        let count = task.members;
        // Sound: the owner wrote `group.epoch` and `group.per_member_slots`
        // before dispatch and keeps them immutable until `completed_epoch` reaches `epoch`.
        let (epoch, per_member_slots) = unsafe { (*group.epoch.get(), *group.per_member_slots.get()) };
        if per_member_slots && task.batch.is_none() {
            // Sound: `publish_open` wrote `group.slots[..count]` before dispatch,
            // and each referenced slot stays immutable until `group_completed` publishes.
            let slots = unsafe { &(&*group.slots.get())[..count] };
            self.run_custom_members(&task.member[..count], slots, use_sme2);
        } else {
            let tree = self.tree_for_worker(custom_slot as usize, custom_slot != NONE, use_sme2);
            // Sound: `task` holds `count` valid members whose inputs and outputs
            // remain live until `group_completed[group_idx]` reaches `epoch`.
            unsafe { task.run_members(&tree) };
        }
        // Sound: `rooms` was written before dispatch and stays read-only until `group_completed` publishes.
        let rooms = unsafe { &*group.rooms.get() };

        // Coalesce consecutive members sharing a Room into a single atomic subtraction.
        let mut cur_room = NONE;
        let mut cur_n = 0usize;
        for &room in &rooms[..count] {
            if room != NONE {
                if room == cur_room {
                    cur_n += 1;
                } else {
                    if cur_room != NONE {
                        self.rooms.release_n(cur_room, cur_n);
                    }
                    cur_room = room;
                    cur_n = 1;
                }
            }
        }
        if cur_room != NONE {
            self.rooms.release_n(cur_room, cur_n);
        }
        // Caller publishes `group_completed[group_idx]` (in `&'static PipeSlot`)
        // after `&self` drops.
        let slot = self.slot.get();
        (&slot.waker, &slot.group_completed[group_idx].0, epoch)
    }

    fn run_room_piece(&self, pnode_idx: usize, custom: bool, use_sme2: bool) -> (&'static WakerSlot, *const AtomicBool) {
        let pnode = &self.pieces[pnode_idx];
        // Sound: the owner wrote the piece's fields before dispatching it
        // (commit_multi), and touches the node again only once `done` is set,
        // which is the caller's last store after `&self` drops.
        let slot = unsafe { *pnode.slot.get() } as usize;
        let room_idx = unsafe { *pnode.room.get() };
        let offset = unsafe { *pnode.offset.get() } as usize;
        let len = unsafe { *pnode.len.get() } as usize;
        let index = unsafe { *pnode.index.get() };
        let rooms = &self.rooms;
        assert!((room_idx as usize) < rooms.count && offset <= ROOM_LEN && len <= ROOM_LEN - offset, "a piece stays within its room");
        // Sound: these are just the committed bytes. The Room's credit keeps
        // them from being written again until this task releases them below.
        let ptr = unsafe { rooms.room_ptr(room_idx as usize).add(offset) };
        let bytes = unsafe { core::slice::from_raw_parts(ptr, len) };
        let tree = self.tree_for_worker(slot, custom, use_sme2);
        let value = if index == 0 {
            RoomValue::First(blake3_servil_core::__private::tree_subtree_halves(&tree, ROOM_LEVEL, index, bytes))
        } else if len == ROOM_LEN {
            RoomValue::Whole(tree.subtree_cv(ROOM_LEVEL, index, bytes))
        } else {
            RoomValue::Last(tree.last_cv(index << ROOM_LEVEL, bytes))
        };
        // Sound: this piece's output is its worker's alone until `done`.
        unsafe { *pnode.out.0.get() = value };
        self.rooms.release_n(room_idx, 1);
        (&self.slot.get().waker, core::ptr::addr_of!(pnode.done.0))
    }

    fn run_multi_piece(&self, slot: usize, piece_idx: usize, custom: bool, use_sme2: bool) -> *const AtomicUsize {
        // Sound: the owner wrote the description before dispatching the slot's
        // tasks (batch, submit_multi_slice), and writes it again only after
        // `slot_done`.
        let desc = unsafe { *self.multi[slot].get() };
        assert!(piece_idx < desc.pieces, "the action names a piece of its submission");
        let tree = self.tree_for_worker(slot, custom, use_sme2);
        match desc.kind {
            MultiKind::Batch { message_len, slot_len, per_part, count: total_count, digests: digests_ptr } => {
                let first = piece_idx * per_part;
                let count = (total_count - first).min(per_part);
                // Sound: the batch and its digests stay in the slot (`batches[s]`)
                // until the slot's event, which waits for `slot_done`; this task's
                // messages and digests are its own range of them (`first`,
                // `count`).
                let bytes = unsafe { core::slice::from_raw_parts(desc.input.add(first * slot_len), count * slot_len) };
                let digests = unsafe { core::slice::from_raw_parts_mut(digests_ptr.as_ptr().add(first), count) };
                // Sound: `MultiKind::Batch` came from a validated `Prepared` batch
                // (including zero-length messages padded to `BLOCK_LEN`) held alive
                // in `Pipeline::batches[slot]` until `slot_done`.
                let part = unsafe { blake3_servil_core::__private::part_from_checked_slots(bytes, message_len, slot_len) };
                tree.hash_many(&part, digests);
                core::ptr::addr_of!(self.tasks_left[slot].0)
            }
            MultiKind::Slice { total_len, piece_level: level, .. } => {
                // Sound: the owner, or the Lent guard, keeps all the message's
                // bytes in place until the slot is done. The chunks of this slice
                // are the same partition the submitter put in the action list.
                let input = unsafe { core::slice::from_raw_parts(desc.input, total_len) };
                let bytes = input.chunks(CHUNK_LEN << level).nth(piece_idx).expect("a piece within its message");
                let values = self.cvs[slot].get();
                if piece_idx + 1 == desc.pieces {
                    let value = tree.last_cv((piece_idx as u64) << level, bytes);
                    // Sound: only the last piece writes this field.
                    unsafe { (*values).last = Some(value) };
                } else {
                    let value = tree.subtree_cv(level, piece_idx as u64, bytes);
                    // Sound: a separate slot for each index (submit_multi_slice
                    // limits the count); form no borrow of other workers' slots.
                    unsafe { core::ptr::addr_of_mut!((*values).whole).cast::<Cv>().add(piece_idx).write(value) };
                }
                core::ptr::addr_of!(self.tasks_left[slot].0)
            }
        }
    }

    fn finish_multi_slot(&self, slot: usize, custom: bool) -> (&'static WakerSlot, *const AtomicBool, Option<(&'static AtomicU64, u64)>) {
        let mut loan_mark = None;
        // Sound: this is the slot's last task (`tasks_left` reached zero),
        // so every piece's value is written and no one else reads or
        // writes the slot's descriptor, values, or hash until `slot_done` below.
        let desc = unsafe { *self.multi[slot].get() };
        if let MultiKind::Slice { total_len, loan_epoch, .. } = desc.kind {
            // Sound: last task of `slot` holds exclusive mutable access to `cvs[slot]` until `slot_done` below.
            let values = unsafe { &mut *self.cvs[slot].get() };
            let last = values.last.take().expect("the last piece supplied its value");
            let hash = fold_multi_cvs(self.tree_for(slot, custom), &values.whole[..desc.pieces - 1], last, total_len as u64);
            // Sound: last task of `slot` holds exclusive write access to `hashes[slot]` until `slot_done` below.
            unsafe { *self.hashes[slot].get() = *hash.as_bytes() };
            if loan_epoch != 0 {
                loan_mark = Some((&self.slot.get().loan_completed[slot].0, loan_epoch));
            }
        }
        (&self.slot.get().waker, core::ptr::addr_of!(self.slot_done[slot].0), loan_mark)
    }
}

/// Settle the lazy merges of `count` equal-size pieces. The 1-bits of
/// `count` name the whole subtrees left on the stack, largest first.
fn merge_pieces(tree: &TreeHasher, stack: &mut [Cv], mut used: usize, count: u64) -> usize {
    let merges = used.saturating_sub(count.count_ones() as usize);
    for _ in 0..merges {
        stack[used - 2] = tree.parent_cv(&stack[used - 2], &stack[used - 1]);
        used -= 1;
    }
    used
}

/// Add a whole piece. The same fold serves slice pieces and rooms.
fn push_piece(tree: &TreeHasher, stack: &mut [Cv], used: &mut usize, preceding: u64, piece: Cv) {
    let n = merge_pieces(tree, stack, *used, preceding);
    stack[n] = piece;
    *used = n + 1;
}

/// The whole subtrees meet the final piece on the right edge. Check the
/// root against the submitted length.
fn finish_pieces(tree: &TreeHasher, stack: &mut [Cv], used: usize, count: u64, mut last: LastCv, len: u64) -> Hash {
    let used = merge_pieces(tree, stack, used, count);
    let (first, rest) = stack[..used].split_first().expect("a whole piece before the last");
    for left in rest.iter().rev() {
        last = tree.last_parent_cv(left, &last);
    }
    tree.root_hash(first, &last, len)
}

fn fold_multi_cvs(tree: &TreeHasher, whole: &[Cv], last: LastCv, len: u64) -> Hash {
    // There is always a separate last piece. Below a power-of-two cap,
    // no push needs more slots than the cap's base-two logarithm.
    const { assert!(MAX_SLOT_PIECES.is_power_of_two()) };
    let mut stack = [Cv::unset(); MAX_SLOT_PIECES.ilog2() as usize];
    let mut used = 0;
    for (i, &value) in whole.iter().enumerate() {
        push_piece(tree, &mut stack, &mut used, i as u64, value);
    }
    finish_pieces(tree, &mut stack, used, whole.len() as u64, last, len)
}

/// Compact hot-path slot state (24 bytes; multi-room state sits in `room_streams`).
#[derive(Clone, Copy)]
enum SlotKind {
    Free,
    OpenEmpty { hint_single_room: bool },
    OpenShort { room: u32, offset: u32, len: u32 },
    OpenShortDispatched { group: u32, epoch: u64 },
    OpenRooms { sealed: bool },
    WaitSingle { has_owner: bool, group: u32, epoch: u64 },
    WaitRoomMulti,
    WaitMulti { has_owner: bool },
    WaitBatch { group: u32, epoch: u64 },
    WaitAborted { group: u32, epoch: u64 },
}

#[derive(Clone, Copy)]
struct RoomStream {
    len: u64,
    head_piece: u32,
    tail_piece: u32,
    /// Position of this slot in `Pipeline::piece_slots`, or `NONE` when `head_piece == NONE`.
    piece_slot_pos: u32,
    stack_len: usize,
    merged_pieces: u64,
}

impl RoomStream {
    const EMPTY: Self = RoomStream { len: 0, head_piece: NONE, tail_piece: NONE, piece_slot_pos: NONE, stack_len: 0, merged_pieces: 0 };
}

/// Public mode provenance of a slot for short-message group batching.
/// Never inspects or compares secret key bytes: keyed and derived modes
/// always use `Custom` and are never grouped across messages.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotMode {
    Default,
    Plain,
    Custom,
}

struct SlotMeta<T> {
    tag: Option<T>,
    kind: SlotKind,
    mode: SlotMode,
}

process_static! {
    static NEXT_PIPELINE_ID: AtomicU64 = AtomicU64::new(1);
}

/// Streaming multithreaded hasher with bounded memory and pull-based
/// [`Event`] delivery.
///
/// In a pool of one thread (`initialize_multithreaded` asked for one, or
/// a machine with one CPU) there is no worker, and the calling thread
/// hashes: in the calls that hand work over
/// ([`commit`](Pipeline::commit), [`end`](Pipeline::end),
/// [`owned`](Pipeline::owned), [`lent`](Pipeline::lent) and
/// [`batch`](Pipeline::batch)), and in the waits
/// ([`ready`](Pipeline::ready), [`room`](Pipeline::room) and
/// [`message`](Pipeline::message)). Short messages are gathered into
/// groups, and a group that is not yet full is hashed by a later call or
/// by a wait: so a short message's event may come only after `ready` has
/// been awaited, there as with workers, and its [`Lent`] guard is held
/// until its event.
///
/// Pipelines, and the other multithreaded calls made beside them, share
/// the pool's workers. A worker looks for work among them in one order,
/// and after every 16 takings it takes once from the next of them
/// that has any, going round (a taking is one action, or a run of a
/// call's pieces): a Pipeline that streams without a pause slows
/// another's messages, and does not keep them waiting while it streams.
/// The thread kept for SME2, where there is one, takes in the one order
/// only.
///
/// # Memory
///
/// A Pipeline allocates its per-pipeline storage (`Rooms` — 64 KiB each,
/// using a 1-byte-aligned zeroed byte buffer whose layout allows OS lazy
/// demand-zero paging under standard allocators such as `System`/`calloc`,
/// though custom allocators that eagerly zero on allocation will fault
/// those pages — plus its groups, piece nodes, slots, and completion
/// buffers) at construction and frees all of it back to the allocator once
/// the Pipeline and any surviving [`Room`]s have dropped. Completed
/// [`Lent`] guards do not pin per-pipeline storage. Because freeing
/// per-pipeline storage on drop makes repeated create/drop of equal limits
/// slower than reusing one Pipeline, keep a Pipeline alive across requests
/// (as `# Giving up a message` recommends) rather than creating and
/// dropping one per short message.
///
/// Only the worker-facing action ring (on pools with workers), waker slot, and
/// monotonic completion lines (`PipeSlot`) are retained for reuse by later
/// Pipelines:
/// - **Multi-worker pools (`threads > 1`):** 24 bytes per action (at least
///   1,024 actions = 24 KiB) plus 128-byte completion lines sized to the
///   rounded power-of-two tier (`cap / 64` slot lines and
///   `clamp(cap / 64, 4, 256)` group lines), where `cap` rounds up
///   `actions` (`messages * 64` when `rooms == 0`, else
///   `messages * 64 + rooms + messages + 1 + clamp(messages, 4, 256)`).
/// - **One-thread pools (`threads == 1`):** zero ticket slots are allocated or
///   retained (`actions_len() == 0`), while waker and completion lines size to
///   the power-of-two tier of `(messages * 64).max(1024)` (independent of
///   `rooms`).
///
/// Because slots round to powers of two and match exact-tier first then
/// best-fit (`loan_completed.len() * 64 >= need`), ascending `Limits` keep
/// retained power-of-two tier units (action-ring tickets on worker pools and
/// `loan_completed` lines on all pools) below twice the largest tier per peak
/// overlapping slot acquisition (counting concurrent constructors/destructors
/// from cache lookup through return to the free list; `group_completed` caps
/// at 256 lines per slot and fixed per-slot headers scale linearly with the
/// number of distinct retained tiers), and varying `Limits.rooms` within a
/// power-of-two tier reuses the same slot. As before, no call of this crate
/// wipes freed memory or keys.
///
/// # Giving up a message
///
/// The contract is the caller's, and a server's peers must not be able to
/// break it for the server:
///
/// - A message whose bytes will not all come (its client went away) goes
///   to [`abort`](Pipeline::abort). The Pipeline forgets it, gives its
///   [`Event::Aborted`], and goes on with the others. A `Message` that is
///   dropped instead panics.
/// - A Pipeline is dropped only when it has nothing left to hash: every
///   message ended or aborted, and every message's event taken with
///   [`next_event`](Pipeline::next_event). Dropped while a worker may
///   still be reading its buffers, it stops the whole process. (Dropped
///   earlier than this rule allows at a moment when nothing it has handed
///   to the pool is unfinished, it drops what it holds, and what it had
///   not handed over is never hashed.)
///
/// So keep a Pipeline in a task that outlives its clients (one for a
/// thread's connections, not one a connection), and do not let a
/// time-out or a cancelled task drop it mid-message.
///
/// # Panics
///
/// Each call says what it refuses. When `owned`, `lent`, or `batch` panics
/// on a [`Message`] of this Pipeline (bytes given two ways, a batch of the
/// wrong shape, or an owner's `as_ref` panicking), the rejected message's
/// slot is aborted cleanly (releasing any Room credit, dropping any
/// unwritten owner, and queuing [`Event::Aborted`]) so the Pipeline stays
/// usable and later [`message`](Pipeline::message) calls do not hang.
/// A `Message` given by value to another Pipeline is refused before that
/// Pipeline touches its own slots (so the refusing Pipeline goes on as it
/// was, while the other Pipeline's slot remains open with no `Message` left
/// to name it, and that other Pipeline is good only for dropping).
/// ([`commit`](Pipeline::commit) borrows its `Message`: after its panic
/// the `Message` is still the program's, and its drop panics as any open
/// Message's does, unless the thread is unwinding already.)
/// A [`Waker`](core::task::Waker) that panics when it is cloned or dropped
/// may leave the Pipeline usable only for dropping; a waker that panics
/// when it is woken ends the process, on whichever thread it is woken: the
/// wake comes in the middle of other work, which a panic would leave half
/// done.
///
/// ```
/// # blake3_servil::initialize_multithreaded(None);
/// use blake3_servil::{Mode, convenience, throughput::{Event, Limits, Pipeline, block_on}};
/// // A client's next bytes, or the error of one that went away.
/// async fn read(client: u32, into: &mut [u8]) -> std::io::Result<usize> {
///     if client == 1 {
///         return Err(std::io::ErrorKind::ConnectionReset.into());
///     }
///     into[..5].copy_from_slice(b"hello");
///     Ok(5)
/// }
///
/// let mut pipeline: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 2, rooms: 2 });
/// block_on(async {
///     for client in [0u32, 1, 2] {
///         let mut message = pipeline.message(client, None).await;
///         let mut room = pipeline.room().await;
///         match read(client, room.bytes_mut()).await {
///             Ok(n) => {
///                 pipeline.commit(&mut message, &mut room, n);
///                 pipeline.end(message);
///             }
///             // Not `?`: the message goes back first.
///             Err(_) => pipeline.abort(message),
///         }
///     }
///     // Every event taken: the Pipeline may then be dropped.
///     let mut seen = Vec::new();
///     while seen.len() < 3 {
///         match pipeline.next_event() {
///             Some(Event::Hashed { tag, hash, .. }) => seen.push((tag, Some(hash))),
///             Some(Event::Aborted { tag, .. }) => seen.push((tag, None)),
///             Some(_) => unreachable!(),
///             None => pipeline.ready().await,
///         }
///     }
///     let hello = Some(convenience::hash(b"hello"));
///     assert_eq!(seen, [(0, hello), (1, None), (2, hello)]);
/// });
/// ```
///
/// # Trait implementations
///
/// - `Drop` stops the process (an abort) if work it has handed to the
///   pool is unfinished, whether a worker is hashing it or it still waits
///   for one; otherwise it drops quietly, with the messages not yet handed
///   over, the events not taken and their owners, frees its per-pipeline
///   storage (once any surviving [`Room`]s also drop), and returns its
///   worker-facing slot for reuse.
/// - `Send` lets a pipeline move between threads when its tags, owners, and
///   batches are `Send`, keeping the same messages and tokens.
pub struct Pipeline<T, B = (), P = OwnedBatch> {
    id: u64,
    limits: Limits,
    group_count: usize,
    source_slot: Option<usize>,
    pipe_slot: &'static PipeSlot,
    storage: *mut PipeStorage,
    slots: Box<[SlotMeta<T>]>,
    room_streams: Box<[RoomStream]>,
    owners: RawSlots<B>,
    batches: RawSlots<(P, Box<[[u8; OUT_LEN]]>)>,
    /// FIFO ring of free message slots: slots cycle around the full ring
    /// before reuse so worker-written cache lines cool before another worker writes them.
    free_slots: IndexRing,
    open_messages: usize,
    end_queue: IndexRing,
    events: EventRing<Event<T, B, P>>,
    /// FIFO ring of free rooms, refilled by a circular cursor scan over `rooms.refs`.
    local_free_rooms: IndexRing,
    room_cursor: usize,
    /// FIFO ring of free `PieceNode`s.
    free_pieces: IndexRing,
    /// Active slots with `room_streams[s].head_piece != NONE` (at most `m.min(p_cap)`),
    /// maintained in O(1) so `alloc_piece_node` drains only piece-bearing slots (#465).
    piece_slots: Vec<u32>,
    /// Monotonic circular cursor over `0..group_count` (`MemberGroup`s cycle in FIFO order).
    group_cursor: usize,
    open_group: Option<(u32, u64)>,
    local_count: usize,
    local_bytes: usize,
    local_batch: Option<(usize, usize)>,
    /// Mode of the open group (`Default`, `Plain`, or `Custom`). Valid
    /// whenever `open_group.is_some()`.
    local_group_mode: SlotMode,
    /// Override slot index in `PipeStorage::slot_trees` for the open group, or
    /// `NONE` when the open group uses `PipeStorage::tree` (default mode).
    local_custom_slot: u32,
    /// Count of registered split `Pipeline::batch` plans not yet reaped.
    /// When zero, `try_reap_one` skips `PipelineBufs::batch_plans`.
    batches_in_flight: u32,
    next_loan_epoch: u64,
    next_group_epoch: u64,
    assigned_group_epoch: Box<[u64]>,
    seen_group_epoch: Box<[u64]>,
    bufs: Box<PipelineBufs>,
}

// Sound: the Pipeline owns its tags, owners, and batches (hence
// `T: Send, B: Send, P: Send`); `storage` points to its owned `PipeStorage`
// (freed only once all tasks publish completion and all holders drop), and the
// other pointers reach buffers it holds.
unsafe impl<T: Send, B: Send, P: Send> Send for Pipeline<T, B, P> {}

/// Per-pipeline staging buffers kept out of line in one `Box<PipelineBufs>`
/// (with `batch_plans` boxed separately: two heap allocations instead of three)
/// so hot inline `Pipeline` fields stay compact (BLAKE3 #556).
struct PipelineBufs {
    local_members: [Member; MEMBERS],
    local_rooms: [u32; MEMBERS],
    local_slots: [u32; MEMBERS],
    action_buf: [u64; MAX_SLOT_PIECES],
    /// Per-slot adaptive locality plan for registered split `Pipeline::batch`
    /// submissions (learning covers `[TASK_LEN, places::FAR_LEN)`).
    batch_plans: Box<[Option<Plan>]>,
}

// `B: 'static`: the workers read an owner's bytes until its message is
// hashed, and a Pipeline can be forgotten (`core::mem::forget`) while they
// do, which no borrow outlives soundly. An owner that borrows nothing
// keeps its bytes for as long as the forgotten Pipeline holds it: for
// good (BLAKE3 #417: a `&[u8]` was an owner, and safe code could free the
// bytes under the workers). Borrowed bytes are [`Pipeline::lent`]'s, which
// is unsafe for that reason.
// `P: Prepared + 'static`: prepared batches passed to [`Pipeline::batch`]
// (`OwnedBatch` by default, or `Packed<16>`, `Packed<32>`, `Packed<64>`)
// must likewise outlive any forgotten pipeline.
impl<T, B: 'static, P: Prepared + 'static> Pipeline<T, B, P> {
    /// Create a pipeline in `mode` with fixed memory `limits`.
    ///
    /// Type parameters default to `B = ()` (rooms/loans only) and
    /// `P = OwnedBatch`. Specify `B` (e.g. `Pipeline::<T, Vec<u8>>::new`) to
    /// submit owned message buffers via [`Pipeline::owned`], and/or `P` (e.g.
    /// `Pipeline::<T, (), Packed<32>>::new`) to submit a specific [`Prepared`]
    /// batch type via [`Pipeline::batch`].
    ///
    /// ```
    /// use blake3_servil::{Mode, throughput::{Limits, Pipeline}};
    /// fn pipeline_of<B: AsRef<[u8]> + 'static>(_first: B) -> Pipeline<(), B> {
    ///     Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 0 })
    /// }
    /// # blake3_servil::initialize_multithreaded(None);
    /// let _ = pipeline_of(vec![0u8; 64]);
    /// ```
    ///
    /// A borrowed slice is no owner (the same code but for the borrow, so
    /// this fails for that reason):
    ///
    /// ```compile_fail
    /// use blake3_servil::{Mode, throughput::{Limits, Pipeline}};
    /// fn pipeline_of<'a>(_first: &'a [u8]) -> Pipeline<(), &'a [u8]> {
    ///     Pipeline::new(Mode::Plain, Limits { messages: 1, rooms: 0 })
    /// }
    /// ```
    ///
    /// # Panics
    ///
    /// If `limits.messages` is zero, or if `limits.messages` and
    /// `limits.rooms` together reach 2^29 - 1 (the Pipeline numbers its
    /// work in 29 bits). Before
    /// [`initialize_multithreaded`](crate::initialize_multithreaded), and
    /// in a child process forked after that call started the pool's
    /// threads.
    pub fn new(mode: Mode, limits: Limits) -> Self {
        Self::create(mode, limits)
    }
}

impl<T, B: AsRef<[u8]> + 'static, P> Pipeline<T, B, P> {
    /// Hash `owner`'s bytes in place and return `owner` in the message's
    /// [`Event::Hashed`].
    ///
    /// # Panics
    ///
    /// If `message` is another Pipeline's, or has had a commit from a
    /// Room already, even one of no bytes: a message's bytes come one way.
    #[inline]
    pub fn owned(&mut self, message: Message, owner: B) {
        let s = message.take_for(self.id) as usize;
        self.require_uncommitted(s);

        // Sound: the slot is open and has no owner yet (require_uncommitted);
        // the owner stays in the move-insensitive raw slot, where its bytes
        // cannot move or be retagged by moving `Pipeline`, until the slot's
        // event reads it out or the Pipeline's drop drops it.
        let slot: *mut B = unsafe { (*self.owners.slot(s)).write(owner) };
        let pipe: *mut Self = self;
        // `as_ref` is the program's code. Until the slice is submitted
        // nothing records that the slot holds an owner, so if `as_ref`
        // unwinds, drop the owner in place and abort slot `s` cleanly so
        // `open_messages` stays exact and the Pipeline remains usable (#465).
        // The pointer fields (`pipe`, `slot`) are raw pointers: an owner may
        // hold its bytes inside itself (`[u8; 8]`), and forgetting a guard
        // holding `&mut` would retag it after the bytes' pointer was taken
        // (Miri, November 20).
        struct Unrecorded<T, B, P> {
            pipe: *mut Pipeline<T, B, P>,
            slot: *mut B,
            s: usize,
        }
        impl<T, B, P> Drop for Unrecorded<T, B, P> {
            fn drop(&mut self) {
                // Sound: the owner was written just above and nothing else
                // holds or records it; `self.pipe` points to this live
                // Pipeline; this runs only while `as_ref` unwinds (the guard
                // is forgotten once `as_ref` returns).
                unsafe {
                    core::ptr::drop_in_place(self.slot);
                    (*self.pipe).abort_slot(self.s);
                }
            }
        }
        let unrecorded = Unrecorded { pipe, slot, s };
        // Sound: the owner just written, in its slot, read through a
        // shared borrow; nothing else names it.
        let bytes: &[u8] = unsafe { &*slot }.as_ref();
        let (ptr, len) = (bytes.as_ptr(), bytes.len());
        core::mem::forget(unrecorded);
        self.open_messages -= 1;
        self.submit_slice(s, ptr, len, true);
        self.end_queue.push_back(u32::try_from(s).expect("slot fits u32"));
    }
}

impl<T, B, P: Prepared + 'static> Pipeline<T, B, P> {
    /// Hash `batch` into `digests` and return both in [`Event::Batch`].
    ///
    /// Accepts any `'static` [`Prepared`] batch type `P` chosen when the
    /// pipeline was constructed ([`OwnedBatch`] by default, or
    /// [`Packed<N>`](crate::throughput::Packed) via [`Pipeline::new`]).
    ///
    /// # Panics
    ///
    /// If `message` is another Pipeline's, or has had a commit from a
    /// Room already (even one of no bytes); or if `digests` has not one place
    /// for each message of `batch`.
    pub fn batch(&mut self, message: Message, batch: P, digests: Box<[[u8; OUT_LEN]]>) {
        let s = message.take_for(self.id) as usize;
        self.require_uncommitted(s);
        struct AbortSlotOnUnwind<'a, T, B, P> {
            pipe: &'a mut Pipeline<T, B, P>,
            s: usize,
        }
        impl<T, B, P> Drop for AbortSlotOnUnwind<'_, T, B, P> {
            fn drop(&mut self) {
                self.pipe.abort_slot(self.s);
            }
        }
        let guard = AbortSlotOnUnwind { pipe: self, s };
        crate::assert_slots(batch.bytes(), batch.message_len(), batch.slot(), digests.len());
        core::mem::forget(guard);
        self.open_messages -= 1;

        // Sound: the slot is open and holds no batch (require_uncommitted); the
        // batch and digests stay in the move-insensitive raw slot until its
        // event reads them out or the Pipeline's drop drops them.
        let hold = unsafe { (*self.batches.slot(s)).write((batch, digests)) };
        let msg_len = hold.0.message_len();
        let slot_len = hold.0.slot();
        let bytes = hold.0.bytes();
        let count = hold.1.len();
        let digests_ptr = hold.1.as_mut_ptr();
        let work_slot = slot_len.max(crate::BLOCK_LEN);
        let work_bytes = count.saturating_mul(work_slot);

        if count == 0 {
            self.storage().slot_done[s].store(true, Ordering::Relaxed);
            self.slots[s].kind = SlotKind::WaitBatch { group: NONE, epoch: 0 };
        } else if work_bytes < TASK_LEN {
            let (group, epoch) = self.push_member(s, bytes.as_ptr(), bytes.len(), digests_ptr as *mut u8, NONE, Some((msg_len, slot_len)));
            self.slots[s].kind = SlotKind::WaitBatch { group, epoch };
        } else {
            self.slots[s].kind = SlotKind::WaitBatch { group: NONE, epoch: 0 };
            let per_part = (TASK_LEN / work_slot).max(1).max(count.div_ceil(MAX_SLOT_PIECES));
            let pieces = count.div_ceil(per_part);
            // Debug-only: `per_part` is chosen so `pieces <= MAX_SLOT_PIECES`.
            debug_assert!((1..=MAX_SLOT_PIECES).contains(&pieces));
            self.storage().slot_done[s].store(false, Ordering::Relaxed);
            self.storage().tasks_left[s].store(pieces, Ordering::Relaxed);
            let digests = core::ptr::NonNull::new(digests_ptr).expect("batch digest buffer is non-null");
            // Sound: no task of this slot is in flight (it was open), so its
            // description is the owner's to write before the dispatch below.
            unsafe {
                *self.storage().multi[s].get() =
                    MultiDesc { input: bytes.as_ptr(), pieces, kind: MultiKind::Batch { message_len: msg_len, slot_len, per_part, count, digests } }
            };
            self.fill_multi_actions(s, pieces, |p| {
                let first = p.saturating_mul(per_part);
                (count - first).min(per_part).saturating_mul(work_slot) >= SME2_MIN_LEN
            });
            let near = if self.source_slot.is_some() {
                let plan = Plan::new(PlaceKind::PipelineBatch, work_bytes, 1);
                let near = plan.near();
                self.record_batch_plan(s, plan);
                near
            } else {
                false
            };
            self.dispatch_many(pieces, near);
        }
        self.end_queue.push_back(u32::try_from(s).expect("slot fits u32"));
    }
}

/// Validate `Limits` and compute `(p_cap, g_cap, actions_cap)` without
/// allocating. Preserves the uniform public `Limits` contract (`messages > 0`
/// and `messages + rooms < (1 << 29) - 1`, matching 29-bit action indices in
/// `ActionArg`), including when `rooms == 0` allocates zero `PieceNode`s.
/// For roomless pipelines (`rooms == 0`), each message slot holds either a
/// split submission (at most `MAX_SLOT_PIECES = 64` actions) or a grouped
/// short message (at most 1 group ticket, never both), so `m * 64` actions
/// bound all unclaimed tickets without adding `g_cap`.
fn pipeline_capacities(limits: Limits) -> (usize, usize, usize) {
    assert!(limits.messages > 0, "Pipeline Limits.messages must be at least 1");
    let m = limits.messages;
    assert!(limits.messages.checked_add(limits.rooms).is_some_and(|sum| sum < (1 << 29) - 1), "Pipeline Limits beyond what an action can name");
    let g_cap = m.clamp(4, 256);
    let (p_cap, actions_cap) = if limits.rooms == 0 {
        (0, m * MAX_SLOT_PIECES)
    } else {
        let p_cap = limits.rooms + m + 1;
        (p_cap, m * MAX_SLOT_PIECES + p_cap + g_cap)
    };
    (p_cap, g_cap, actions_cap)
}

/// Non-generic initialization of caller-side `IndexRing`s so every
/// `Pipeline<T, B, P>::create` monomorphization shares one compiled helper.
#[inline(never)]
fn init_pipeline_rings(m: usize, rooms: usize, p_cap: usize) -> (IndexRing, IndexRing, IndexRing, IndexRing) {
    let filled = |cap: usize| {
        let mut ring = IndexRing::new(cap);
        for i in 0..cap {
            ring.push_back(u32::try_from(i).expect("ring index fits u32"));
        }
        ring
    };
    (filled(rooms), filled(m), filled(p_cap), IndexRing::new(m))
}

impl<T, B, P> Pipeline<T, B, P> {
    #[inline(always)]
    fn storage(&self) -> &PipeStorage {
        // Sound: this `Pipeline` holds a `PipeStorage::holders` reference
        // keeping `*self.storage` live until `Pipeline::drop`.
        unsafe { &*self.storage }
    }

    fn create(mode: Mode, limits: Limits) -> Self {
        crate::lanes::require();
        prepare_thread();
        let (p_cap, g_cap, actions_cap) = pipeline_capacities(limits);
        let tree = TreeHasher::new(mode);
        let m = limits.messages;
        // Reserve a non-wrapping identity before acquiring storage or a source
        // slot, and keep exhaustion sticky at u64::MAX so a later caller cannot
        // wrap back to previously issued IDs.
        let id = loop {
            let cur = NEXT_PIPELINE_ID.load(Ordering::Relaxed);
            assert!(cur < u64::MAX, "Pipeline ID counter exhausted");
            if NEXT_PIPELINE_ID.compare_exchange(cur, cur + 1, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                break cur;
            }
        };

        // Build all fallible caller-side arrays (including generic T/B/P slots)
        // BEFORE taking a PipeSlot lease, allocating PipeStorage, registering
        // the source, or bumping `sources::opened()`, so a layout panic in
        // caller-side construction cannot leak process resources.
        let (local_free_rooms, free_slots, free_pieces, end_queue) = init_pipeline_rings(m, limits.rooms, p_cap);
        let slots: Box<[SlotMeta<T>]> = (0..m).map(|_| SlotMeta { tag: None, kind: SlotKind::Free, mode: SlotMode::Default }).collect();
        let room_streams = vec![RoomStream::EMPTY; m].into_boxed_slice();
        let owners = RawSlots::new(m);
        let batches = RawSlots::new(m);
        let batch_plans = vec![None; m].into_boxed_slice();
        let events = EventRing::new(m);
        let piece_slots = Vec::with_capacity(if limits.rooms == 0 { 0 } else { m });
        let assigned_group_epoch = vec![0u64; g_cap].into_boxed_slice();
        let seen_group_epoch = vec![0u64; g_cap].into_boxed_slice();
        let bufs = Box::new(PipelineBufs {
            local_members: [Member { input: core::ptr::null(), len: 0, out: core::ptr::null_mut() }; MEMBERS],
            local_rooms: [NONE; MEMBERS],
            local_slots: [NONE; MEMBERS],
            action_buf: [0; MAX_SLOT_PIECES],
            batch_plans,
        });

        let (pipe_slot, next_group_epoch, next_loan_epoch) = PipeSlot::acquire(actions_cap, m);
        let storage = PipeStorage::alloc(pipe_slot, tree, m, limits.rooms, p_cap, g_cap);
        // A pool of one thread has no worker to take a published action,
        // and only this crate's block_on would run it: an outside executor
        // waited for ever. Unregistered, every action runs where it is
        // dispatched, as when no slot is free.
        let source_slot = if crate::lanes::pool_has_workers() { pipe_slot.source.register() } else { None };
        if source_slot.is_some() {
            crate::lanes::sources::opened();
        }

        Pipeline {
            id,
            limits,
            group_count: g_cap,
            source_slot,
            pipe_slot,
            storage,
            slots,
            room_streams,
            owners,
            batches,
            free_slots,
            open_messages: 0,
            end_queue,
            events,
            local_free_rooms,
            room_cursor: 0,
            free_pieces,
            piece_slots,
            group_cursor: 0,
            open_group: None,
            local_count: 0,
            local_bytes: 0,
            local_batch: None,
            local_group_mode: SlotMode::Default,
            local_custom_slot: NONE,
            batches_in_flight: 0,
            next_loan_epoch,
            next_group_epoch,
            assigned_group_epoch,
            seen_group_epoch,
            bufs,
        }
    }

    /// Wait for a free message slot and open a [`Message`] in this pipeline's
    /// default [`Mode`].
    ///
    /// `length_hint` is a scheduling hint (never part of the hash): when it
    /// equals `Some(ROOM_LEN as u64)` (64 KiB), a single full-room `commit`
    /// followed by `end` takes the direct one-shot group fast path (skipping
    /// multi-room `PieceNode` bookkeeping and producer-side root merging) while
    /// still promoting transparently to multi-room streaming if more rooms
    /// arrive.
    ///
    /// # Panics
    ///
    /// If no slot is free and waiting cannot free one: as many messages
    /// as `Limits.messages` are open, or as many events wait to be taken
    /// ([`next_event`](Pipeline::next_event)). Only this task could end
    /// one or take one, and it is here.
    #[inline(always)]
    pub fn message(&mut self, tag: T, length_hint: Option<u64>) -> impl Future<Output = Message> + '_ {
        WaitFut { pipe: self, state: MessageOpenState { pending: Some((tag, length_hint == Some(ROOM_LEN as u64))), mode: DefaultOpenMode }, registered: false }
    }

    /// Wait for a free message slot and open a [`Message`] hashed in `mode`,
    /// overriding this pipeline's default [`Mode`] for that message alone.
    ///
    /// `length_hint` is a scheduling hint (never part of the hash), used the
    /// same way as in [`Pipeline::message`].
    ///
    /// `mode` is prepared immediately, so the returned future does not borrow
    /// `mode`'s key or context string. Short messages opened with
    /// [`Pipeline::message`], `message_with(Mode::Plain, ..)`, or per-message
    /// keyed/derived modes batch strictly by public provenance (`Default`,
    /// `Plain`, or `Custom`); dispatch and independent-CV SIMD execution never
    /// compare or depend on secret key bytes.
    ///
    /// # Panics
    ///
    /// Same as [`Pipeline::message`].
    #[inline(always)]
    pub fn message_with<'p>(&'p mut self, mode: Mode<'_>, tag: T, length_hint: Option<u64>) -> impl Future<Output = Message> + use<'p, T, B, P> {
        let slot_mode = if matches!(mode, Mode::Plain) { SlotMode::Plain } else { SlotMode::Custom };
        WaitFut {
            pipe: self,
            state: MessageOpenState {
                pending: Some((tag, length_hint == Some(ROOM_LEN as u64))),
                mode: OverrideOpenMode(Some((TreeHasher::new(mode), slot_mode))),
            },
            registered: false,
        }
    }

    #[cfg(test)]
    fn poll_message(&mut self, cx: &mut Context<'_>) -> Poll<u32> {
        if let Some(slot) = self.free_slots.pop_front() {
            return Poll::Ready(slot);
        }
        self.poll_message_slow(cx)
    }

    /// Shared slow-path wait protocol preserving the Dekker waker handshake:
    /// run `prepare`, assist waiting actions while inside `block_on`, register
    /// the waker, re-check via `try_ready` (clearing on success), run
    /// `check_progress`, and nudge workers if a source slot is registered.
    fn poll_wait<R>(
        &mut self,
        cx: &mut Context<'_>,
        prepare: impl FnOnce(&mut Self) -> Option<R>,
        mut try_ready: impl FnMut(&mut Self) -> Option<R>,
        check_progress: impl Fn(&Self),
    ) -> Poll<R> {
        if let Some(r) = prepare(self) {
            return Poll::Ready(r);
        }
        if in_block_on() {
            while self.pipe_slot.source.run_waiting_action() {
                if let Some(r) = try_ready(self) {
                    return Poll::Ready(r);
                }
            }
        }
        self.pipe_slot.waker.register(cx);
        if let Some(r) = try_ready(self) {
            self.pipe_slot.waker.clear();
            return Poll::Ready(r);
        }
        check_progress(self);
        if self.source_slot.is_some() {
            self.pipe_slot.source.wake_for_waiting();
        }
        Poll::Pending
    }

    fn poll_message_slow(&mut self, cx: &mut Context<'_>) -> Poll<u32> {
        self.poll_wait(
            cx,
            |p| {
                p.reap();
                if let Some(slot) = p.free_slots.pop_front() {
                    return Some(slot);
                }
                p.assert_message_can_progress();
                if p.front_uses_open_group() {
                    p.publish_open();
                }
                None
            },
            |p| {
                p.reap();
                p.free_slots.pop_front()
            },
            Self::assert_message_can_progress,
        )
    }

    fn assert_message_can_progress(&self) {
        assert!(
            self.events.len() < self.limits.messages,
            "Pipeline::message cannot make progress: {} finished events wait to be pulled (call next_event)",
            self.limits.messages
        );
        assert!(
            self.open_messages < self.limits.messages,
            "Pipeline::message cannot make progress: all {} message slots are held open by the caller",
            self.limits.messages
        );
    }

    /// Wait for a [`Room`] of [`ROOM_LEN`] bytes.
    ///
    /// A Room is free again when it has been dropped, on any thread, and
    /// the bytes committed from it have been hashed. (A message's last
    /// commit of less than a whole Room may keep its Room until the
    /// message is ended or aborted, or until a wait here sends it on.) A
    /// program that keeps every Room alive waits here for ever.
    ///
    /// # Panics
    ///
    /// If the Pipeline has no Rooms (`Limits.rooms` is 0).
    #[inline(always)]
    pub fn room(&mut self) -> impl Future<Output = Room> + '_ {
        WaitFut { pipe: self, state: RoomState { done: false }, registered: false }
    }

    #[inline(always)]
    fn pop_cached_room(&mut self) -> Option<Room> {
        let idx = self.local_free_rooms.pop_front()?;
        self.room_cursor = (idx as usize + 1) % self.limits.rooms;
        self.storage().rooms.init_taken(idx);
        Some(self.make_room(idx))
    }

    #[inline]
    fn try_take_room(&mut self) -> Option<Room> {
        if self.local_free_rooms.is_empty() {
            // Sound: as `storage()`.
            let st = unsafe { &*self.storage };
            let count = st.rooms.count;
            let start = self.room_cursor;
            for step in 0..count {
                let i = (start + step) % count;
                if st.rooms.refs[i].load(Ordering::Acquire) == 0 {
                    self.local_free_rooms.push_back(u32::try_from(i).expect("room index fits u32"));
                }
            }
        }
        self.pop_cached_room()
    }

    fn poll_room(&mut self, cx: &mut Context<'_>) -> Poll<Room> {
        self.poll_wait(
            cx,
            |p| {
                if let Some(r) = p.try_take_room() {
                    return Some(r);
                }
                p.reap();
                p.flush_sealed_short_rooms();
                p.publish_open();
                if let Some(r) = p.try_take_room() {
                    return Some(r);
                }
                p.assert_room_can_progress();
                None
            },
            Self::try_take_room,
            Self::assert_room_can_progress,
        )
    }

    #[inline(always)]
    fn make_room(&self, index: u32) -> Room {
        // Sound: `self.storage` came from `Box::into_raw` and is non-null.
        let storage = unsafe { core::ptr::NonNull::new_unchecked(self.storage) };
        Room { pipeline_id: self.id, index, offset: 0, commits: 0, ptr: self.storage().rooms.room_ptr(index as usize), storage }
    }

    /// A Pipeline with no Rooms has none to wait for. One whose Rooms are
    /// all alive may be waited on: a Room is `Send`, and another thread's
    /// drop of one ends the wait (`Room::drop` wakes it).
    fn assert_room_can_progress(&self) {
        assert!(self.limits.rooms > 0, "Pipeline::room called on a Pipeline with Limits.rooms == 0");
    }

    /// Commit the first `written` bytes of `room` as `message`'s next bytes.
    ///
    /// `room` advances to the next 64-byte boundary. Every commit to a
    /// message except its last must be a whole room (`ROOM_LEN` bytes).
    ///
    /// # Panics
    ///
    /// If `message` or `room` is another Pipeline's; if `written` is more
    /// than `room` has left ([`Room::len`]); if an earlier commit to
    /// `message` was of less than a whole Room.
    #[inline(always)]
    pub fn commit(&mut self, message: &mut Message, room: &mut Room, written: usize) {
        assert_eq!(message.pipeline_id, self.id, "Message belongs to a different Pipeline");
        assert_eq!(room.pipeline_id, self.id, "Room belongs to a different Pipeline");
        assert!(written <= room.len(), "commit wrote {written} bytes into a Room with {} left", room.len());

        let s = message.slot as usize;
        if let SlotKind::OpenEmpty { hint_single_room } = self.slots[s].kind
            && (written < ROOM_LEN || (written == ROOM_LEN && hint_single_room))
        {
            let start_offset = room.offset;
            room.offset = u32::try_from(((start_offset as usize + written).div_ceil(64) * 64).min(ROOM_LEN)).expect("bounded by ROOM_LEN");
            room.take_credit();
            self.slots[s].kind = SlotKind::OpenShort { room: room.index, offset: start_offset, len: u32::try_from(written).expect("written <= ROOM_LEN") };
            return;
        }
        self.commit_multi(s, room, written);
    }

    #[inline(never)]
    fn commit_multi(&mut self, s: usize, room: &mut Room, written: usize) {
        let start_offset = room.offset;
        let room_idx = room.index;

        // If a caller hinted `Some(ROOM_LEN)` and committed a full first room
        // (held in `OpenShort`), then committed a second room, promote the
        // buffered first room seamlessly into `OpenRooms` (its room credit was
        // already taken on the first commit) before handling this commit.
        if let SlotKind::OpenShort { room: prev_room, offset: prev_off, len: prev_len } = self.slots[s].kind
            && prev_len as usize == ROOM_LEN
        {
            assert_eq!(prev_off, 0, "a full ROOM_LEN commit starts at offset 0");
            self.room_streams[s] = RoomStream::EMPTY;
            self.slots[s].kind = SlotKind::OpenRooms { sealed: false };
            self.dispatch_room_piece(s, prev_room, 0, ROOM_LEN);
        }

        match self.slots[s].kind {
            SlotKind::OpenEmpty { .. } => {
                // Debug-only: an `OpenEmpty` slot always starts at offset 0 and finishes a full `ROOM_LEN` fill.
                debug_assert_eq!(written, ROOM_LEN);
                debug_assert_eq!(start_offset, 0);
                room.offset = u32::try_from(ROOM_LEN).unwrap();
                self.room_streams[s] = RoomStream::EMPTY;
                self.slots[s].kind = SlotKind::OpenRooms { sealed: false };
            }
            SlotKind::OpenShort { .. } | SlotKind::OpenShortDispatched { .. } | SlotKind::OpenRooms { sealed: true } => {
                panic!("commit after a commit of less than ROOM_LEN: every commit to a message but its last is a whole room");
            }
            SlotKind::OpenRooms { ref mut sealed } => {
                if written == ROOM_LEN {
                    // Debug-only: writing a full `ROOM_LEN` is only possible when starting at offset 0.
                    debug_assert_eq!(start_offset, 0);
                    room.offset = u32::try_from(ROOM_LEN).unwrap();
                } else {
                    *sealed = true;
                    room.offset = u32::try_from(((start_offset as usize + written).div_ceil(64) * 64).min(ROOM_LEN)).expect("bounded by ROOM_LEN");
                    if written == 0 {
                        return;
                    }
                }
            }
            _ => unreachable!("Message token refers to a non-open slot"),
        }

        room.take_credit();
        self.dispatch_room_piece(s, room_idx, start_offset, written);
    }

    fn dispatch_room_piece(&mut self, s: usize, room_idx: u32, start_offset: u32, written: usize) {
        let rs = &mut self.room_streams[s];
        // The earlier commits all filled a whole room. A short one
        // seals the message, so there can be no commit after it.
        let index = rs.len / ROOM_LEN as u64;
        rs.len = rs.len.checked_add(written as u64).expect("a message fits in u64 bytes");

        self.drain_pieces(s, false);
        let pnode = self.alloc_piece_node(s);
        // Sound: as `storage()`. The node came off the free list, so no task
        // uses it: its fields are the owner's to write before the dispatch
        // below.
        let st = unsafe { &*self.storage };
        let node = &st.pieces[pnode as usize];
        unsafe {
            *node.slot.get() = u32::try_from(s).expect("slot fits u32");
            *node.room.get() = room_idx;
            *node.offset.get() = start_offset;
            *node.len.get() = u32::try_from(written).expect("written <= ROOM_LEN");
            *node.index.get() = index;
            *node.next.get() = NONE;
        }
        node.done.store(false, Ordering::Relaxed);

        let rs = &mut self.room_streams[s];
        if rs.tail_piece == NONE {
            rs.head_piece = pnode;
            rs.piece_slot_pos = u32::try_from(self.piece_slots.len()).expect("piece_slots length fits u32");
            self.piece_slots.push(u32::try_from(s).expect("slot fits u32"));
        } else {
            // Sound: `next` is the owner's alone (workers read a node's other
            // fields).
            unsafe { *st.pieces[rs.tail_piece as usize].next.get() = pnode };
        }
        rs.tail_piece = pnode;

        let arg = ActionArg::RoomPiece { pnode, exec: ActionExec::from_flags(self.slots[s].mode != SlotMode::Default, written >= SME2_MIN_LEN) }.encode();
        self.dispatch_one(arg);
    }

    fn alloc_piece_node(&mut self, current_slot: usize) -> u32 {
        if let Some(p) = self.free_pieces.pop_front() {
            return p;
        }
        loop {
            self.drain_pieces(current_slot, false);
            self.reap();
            if self.free_pieces.is_empty() {
                // Every node may be another open message's: its later
                // pieces finished while a worker was on an earlier one,
                // and only a commit to it or its end would fold them.
                // Scan only slots that currently hold pieces (`<= piece_cap`),
                // not all `self.slots.len()` slots (#465). `keep_last = true`
                // keeps at least one piece per slot, so `piece_slots` stays fixed.
                for idx in 0..self.piece_slots.len() {
                    let other = self.piece_slots[idx] as usize;
                    self.drain_pieces(other, true);
                }
            }
            if let Some(p) = self.free_pieces.pop_front() {
                return p;
            }
            crate::lanes::require();
            if !self.pipe_slot.source.run_waiting_action() {
                core::hint::spin_loop();
            }
        }
    }

    /// Finish `message` and queue its [`Event::Hashed`] in end order.
    ///
    /// # Panics
    ///
    /// If `message` is another Pipeline's.
    #[inline(always)]
    pub fn end(&mut self, message: Message) {
        let s32 = message.take_for(self.id);
        let s = s32 as usize;
        self.open_messages -= 1;

        match self.slots[s].kind {
            SlotKind::OpenShort { room: room_idx, offset, len } => {
                let (group, epoch) = self.push_short_room(s, room_idx, offset, len);
                self.slots[s].kind = SlotKind::WaitSingle { has_owner: false, group, epoch };
                self.end_queue.push_back(s32);
            }
            _ => self.end_slow(s),
        }
    }

    #[inline(never)]
    fn end_slow(&mut self, s: usize) {
        match self.slots[s].kind {
            SlotKind::OpenEmpty { .. } => {
                let empty_hash = self.storage().tree_for(s, self.slots[s].mode != SlotMode::Default).hash(&[]);
                // Sound: no task runs for an empty message, so the slot's hash
                // is the owner's to write.
                unsafe { *self.storage().hashes[s].get() = *empty_hash.as_bytes() };
                self.slots[s].kind = SlotKind::WaitSingle { has_owner: false, group: NONE, epoch: 0 };
            }
            SlotKind::OpenShortDispatched { group, epoch } => {
                self.slots[s].kind = SlotKind::WaitSingle { has_owner: false, group, epoch };
            }
            SlotKind::OpenRooms { .. } => {
                self.storage().slot_done[s].store(false, Ordering::Relaxed);
                self.slots[s].kind = SlotKind::WaitRoomMulti;
                self.drain_pieces(s, false);
            }
            _ => unreachable!(),
        }
        self.end_queue.push_back(u32::try_from(s).expect("slot fits u32"));
    }

    /// Abort `message` and queue its [`Event::Aborted`] in end order.
    ///
    /// # Panics
    ///
    /// If `message` is another Pipeline's.
    pub fn abort(&mut self, message: Message) {
        let s = message.take_for(self.id) as usize;
        self.abort_slot(s);
    }

    fn abort_slot(&mut self, s: usize) {
        self.open_messages -= 1;

        match self.slots[s].kind {
            SlotKind::OpenEmpty { .. } => {
                self.slots[s].kind = SlotKind::WaitAborted { group: NONE, epoch: 0 };
            }
            SlotKind::OpenShort { room: room_idx, .. } => {
                // The record first, whole, and the wake last: the wake runs
                // the program's waker in the middle of this call. (A waker
                // that panics ends the process, in the waker slot's wake.
                // Until it did, such a panic, caught, could leave a slot
                // that still said it held the room's credit, to be given
                // back a second time.)
                self.slots[s].kind = SlotKind::WaitAborted { group: NONE, epoch: 0 };
                self.end_queue.push_back(u32::try_from(s).expect("slot fits u32"));
                if self.storage().rooms.release_n(room_idx, 1) {
                    self.pipe_slot.waker.notify_after_seqcst();
                }
                return;
            }
            SlotKind::OpenShortDispatched { group, epoch } => {
                self.slots[s].kind = SlotKind::WaitAborted { group, epoch };
            }
            SlotKind::OpenRooms { .. } => {
                self.slots[s].kind = SlotKind::WaitAborted { group: NONE, epoch: 0 };
                self.drain_pieces(s, false);
            }
            _ => unreachable!(),
        }
        self.end_queue.push_back(u32::try_from(s).expect("slot fits u32"));
    }

    /// Hash `bytes` in place on loan, returning a [`Lent`] guard.
    ///
    /// # Safety
    /// The returned [`Lent`] guard must be dropped and never leaked
    /// (`core::mem::forget`, `Box::leak`, a reference cycle, or a leaked
    /// task holding it).
    ///
    /// # Panics
    ///
    /// If `message` is another Pipeline's, or has had a commit from a
    /// Room already, even one of no bytes: a message's bytes come one way.
    #[inline(always)]
    pub unsafe fn lent<'a>(&mut self, message: Message, bytes: &'a [u8]) -> Lent<'a> {
        let s = message.take_for(self.id) as usize;
        self.require_uncommitted(s);
        self.open_messages -= 1;

        let (completed, epoch): (&'static AtomicU64, u64) = if bytes.len() <= TASK_LEN {
            let out = self.storage().hashes[s].get() as *mut u8;
            let (group, epoch) = self.push_member(s, bytes.as_ptr(), bytes.len(), out, NONE, None);
            self.slots[s].kind = SlotKind::WaitSingle { has_owner: false, group, epoch };
            (&self.pipe_slot.group_completed[group as usize].0, epoch)
        } else {
            let epoch = self.next_loan_epoch;
            self.next_loan_epoch = epoch.checked_add(1).expect("Pipeline loan epoch counter exhausted");
            self.submit_multi_slice(s, bytes.as_ptr(), bytes.len(), false, epoch);
            (&self.pipe_slot.loan_completed[s].0, epoch)
        };
        self.end_queue.push_back(u32::try_from(s).expect("slot fits u32"));
        Lent { completed, epoch, _bytes: PhantomData }
    }

    /// Pull the next finished [`Event`], if one is ready.
    ///
    /// This takes what is finished and starts nothing. A message's work
    /// may wait for [`ready`](Pipeline::ready) (or another wait of this
    /// Pipeline) to hand it to the workers, so a loop that calls only
    /// this may never be given an event: where this gives `None`, await
    /// `ready`.
    #[inline(always)]
    pub fn next_event(&mut self) -> Option<Event<T, B, P>> {
        if let Some(ev) = self.events.pop_front() {
            return Some(ev);
        }
        self.try_reap_one()
    }

    /// Wait until [`Pipeline::next_event`] has an [`Event`] ready.
    ///
    /// # Panics
    ///
    /// If no message has been ended (or aborted, or handed over whole)
    /// whose event is still to come: nothing would end the wait.
    #[inline(always)]
    pub fn ready(&mut self) -> impl Future<Output = ()> + '_ {
        WaitFut { pipe: self, state: ReadyState, registered: false }
    }

    fn poll_ready(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        self.poll_wait(
            cx,
            |p| {
                p.reap();
                if !p.events.is_empty() {
                    return Some(());
                }
                assert!(!p.end_queue.is_empty(), "Pipeline::ready cannot make progress: no ended messages are in flight");
                if p.front_uses_open_group() {
                    p.publish_open();
                    p.reap();
                    if !p.events.is_empty() {
                        return Some(());
                    }
                }
                None
            },
            |p| {
                p.reap();
                (!p.events.is_empty()).then_some(())
            },
            |_| {},
        )
    }

    #[inline(always)]
    fn require_uncommitted(&mut self, s: usize) {
        match self.slots[s].kind {
            SlotKind::OpenEmpty { .. } => {}
            SlotKind::OpenShort { .. } | SlotKind::OpenShortDispatched { .. } | SlotKind::OpenRooms { .. } => {
                self.abort_slot(s);
                panic!("bytes given two ways: Message already has committed room bytes")
            }
            _ => unreachable!("Message token refers to a non-open slot"),
        }
    }

    #[inline(always)]
    fn fill_multi_actions(&mut self, s: usize, pieces: usize, sme2_for: impl Fn(usize) -> bool) {
        let s32 = u32::try_from(s).expect("slot fits u32");
        let custom = self.slots[s].mode != SlotMode::Default;
        for p in 0..pieces {
            self.bufs.action_buf[p] =
                ActionArg::Multi { slot: s32, piece: u32::try_from(p).expect("piece fits u32"), exec: ActionExec::from_flags(custom, sme2_for(p)) }.encode();
        }
    }

    #[inline(always)]
    fn push_short_room(&mut self, s: usize, room_idx: u32, offset: u32, len: u32) -> (u32, u64) {
        // Sound: `offset + len <= ROOM_LEN` was verified by `commit` against what
        // remained in the room, and slot `s`'s hash output is owned until dispatch.
        let ptr = unsafe { self.storage().rooms.room_ptr(room_idx as usize).add(offset as usize) };
        let out = self.storage().hashes[s].get() as *mut u8;
        self.push_member(s, ptr, len as usize, out, room_idx, None)
    }

    #[inline]
    fn submit_slice(&mut self, s: usize, ptr: *const u8, len: usize, has_owner: bool) {
        if len <= TASK_LEN {
            let out = self.storage().hashes[s].get() as *mut u8;
            let (group, epoch) = self.push_member(s, ptr, len, out, NONE, None);
            self.slots[s].kind = SlotKind::WaitSingle { has_owner, group, epoch };
            return;
        }
        self.submit_multi_slice(s, ptr, len, has_owner, 0);
    }

    #[inline(never)]
    fn submit_multi_slice(&mut self, s: usize, ptr: *const u8, len: usize, has_owner: bool, loan_epoch: u64) {
        let mut piece_len = TASK_LEN;
        while len.div_ceil(piece_len) > MAX_SLOT_PIECES {
            piece_len *= 2;
        }
        let pieces = len.div_ceil(piece_len);
        assert!((2..=MAX_SLOT_PIECES).contains(&pieces), "a split message fits its piece slots");
        self.storage().slot_done[s].store(false, Ordering::Relaxed);
        self.storage().tasks_left[s].store(pieces, Ordering::Relaxed);
        // Sound: as `batch`'s, above.
        unsafe {
            *self.storage().multi[s].get() =
                MultiDesc { input: ptr, pieces, kind: MultiKind::Slice { total_len: len, piece_level: level_of(piece_len as u64), loan_epoch } }
        };
        self.slots[s].kind = SlotKind::WaitMulti { has_owner };
        self.fill_multi_actions(s, pieces, |_| true);
        self.dispatch_many(pieces, false);
    }

    fn flush_sealed_short_rooms(&mut self) {
        for s in 0..self.slots.len() {
            if let SlotKind::OpenShort { room: room_idx, offset, len } = self.slots[s].kind {
                if len as usize == ROOM_LEN {
                    // Hinted single-room commit is still open and may receive a
                    // second commit if the hint was low: promote to `OpenRooms`
                    // so a worker hashes and releases the room safely.
                    self.room_streams[s] = RoomStream::EMPTY;
                    self.slots[s].kind = SlotKind::OpenRooms { sealed: false };
                    self.dispatch_room_piece(s, room_idx, offset, ROOM_LEN);
                } else {
                    let (group, epoch) = self.push_short_room(s, room_idx, offset, len);
                    self.slots[s].kind = SlotKind::OpenShortDispatched { group, epoch };
                }
            }
        }
    }

    /// Check whether `group_completed[g]` has reached `epoch`, eliding the
    /// Acquire load whenever the cached `seen_group_epoch[g]` already proves it.
    #[inline(always)]
    fn epoch_reached(&mut self, g: usize, epoch: u64) -> bool {
        if self.seen_group_epoch[g] >= epoch {
            return true;
        }
        let now = self.pipe_slot.group_completed[g].load(Ordering::Acquire);
        self.seen_group_epoch[g] = now;
        now >= epoch
    }

    /// Next free `MemberGroup` in FIFO ring order (`0, 1, ..., group_count - 1, 0, ...`),
    /// so a group completed on one worker CPU is not overwritten until a full lap later.
    fn acquire_free_group(&mut self) -> u32 {
        let count = self.group_count;
        loop {
            for _ in 0..count {
                let g = self.group_cursor;
                self.group_cursor = (g + 1) % count;
                let assigned = self.assigned_group_epoch[g];
                if assigned == 0 {
                    return u32::try_from(g).expect("group fits u32");
                }
                if self.epoch_reached(g, assigned) {
                    self.assigned_group_epoch[g] = 0;
                    return u32::try_from(g).expect("group fits u32");
                }
            }
            crate::lanes::require();
            if !self.pipe_slot.source.run_waiting_action() {
                core::hint::spin_loop();
            }
        }
    }

    #[inline(always)]
    fn push_member(&mut self, slot: usize, input: *const u8, len: usize, out: *mut u8, room: u32, batch: Option<(usize, usize)>) -> (u32, u64) {
        let slot_mode = self.slots[slot].mode;
        // Only AArch64 SME2 needs a solo full-room (`64 KiB`) group to carry
        // `ACTION_SME2`; on other targets the normal `bytes >= byte_limit`
        // flush below already dispatches immediately without an extra per-call
        // `room`/`len` check in the hot `ContinuousMessages` submit path (#660).
        #[cfg(target_arch = "aarch64")]
        let solo_sme2_room = room != NONE && len >= ROOM_LEN;
        #[cfg(not(target_arch = "aarch64"))]
        let solo_sme2_room = false;
        if self.open_group.is_some() && (self.local_batch != batch || self.local_group_mode != slot_mode || solo_sme2_room) {
            self.publish_open();
        }
        let (g, epoch) = match self.open_group {
            Some(pair) => pair,
            None => self.open_new_group(slot, slot_mode, batch),
        };
        let idx = self.local_count;
        assert!(slot_mode == self.local_group_mode, "open group mode must match member mode");
        self.bufs.local_members[idx] = Member { input, len, out };
        self.bufs.local_rooms[idx] = room;
        self.bufs.local_slots[idx] = if slot_mode == SlotMode::Custom { u32::try_from(slot).expect("slot fits u32") } else { NONE };
        let after = idx + 1;
        let work_len = match batch {
            Some((_, slot)) => (len / slot).saturating_mul(slot.max(crate::BLOCK_LEN)),
            None => len,
        };
        let bytes = self.local_bytes.saturating_add(work_len);
        self.local_count = after;
        self.local_bytes = bytes;
        let byte_limit = if batch.is_some() { TASK_LEN } else { TASK_LEN / 4 };
        if after == MEMBERS || bytes >= byte_limit || (slot_mode == SlotMode::Custom && batch.is_some()) {
            self.publish_open();
        }
        (g, epoch)
    }

    #[inline(never)]
    fn open_new_group(&mut self, slot: usize, slot_mode: SlotMode, batch: Option<(usize, usize)>) -> (u32, u64) {
        let g = self.acquire_free_group();
        let epoch = self.next_group_epoch;
        self.next_group_epoch = epoch.checked_add(1).expect("Pipeline group epoch counter exhausted");
        self.local_count = 0;
        self.local_bytes = 0;
        self.local_batch = batch;
        self.local_group_mode = slot_mode;
        self.local_custom_slot = if slot_mode == SlotMode::Default { NONE } else { u32::try_from(slot).expect("slot fits u32") };
        self.open_group = Some((g, epoch));
        (g, epoch)
    }

    #[inline]
    fn front_uses_open_group(&self) -> bool {
        let Some((open_g, _)) = self.open_group else { return false };
        let Some(&front) = self.end_queue.front() else { return false };
        match self.slots[front as usize].kind {
            SlotKind::WaitSingle { group, .. } | SlotKind::WaitBatch { group, .. } | SlotKind::WaitAborted { group, .. } => group == open_g,
            _ => false,
        }
    }

    #[inline(never)]
    fn publish_open(&mut self) {
        let Some((group_idx, epoch)) = self.open_group.take() else { return };
        let count = self.local_count;
        let group = &self.storage().groups[group_idx as usize];
        let custom_slot = self.local_custom_slot;
        let per_member_slots = self.local_group_mode == SlotMode::Custom;
        // Sound: the group is not in flight (acquire_free_group gave it), so
        // its task, metas, per-member slots, and epoch are the owner's to write
        // before the dispatch below.
        unsafe {
            let task = &mut *group.task.get();
            task.batch = self.local_batch;
            task.members = count;
            task.member[..count].copy_from_slice(&self.bufs.local_members[..count]);
            let rooms = &mut *group.rooms.get();
            rooms[..count].copy_from_slice(&self.bufs.local_rooms[..count]);
            *group.per_member_slots.get() = per_member_slots;
            if per_member_slots {
                let slots = &mut *group.slots.get();
                slots[..count].copy_from_slice(&self.bufs.local_slots[..count]);
            }
            *group.epoch.get() = epoch;
        }
        self.assigned_group_epoch[group_idx as usize] = epoch;
        let base = ActionArg::Group { group: group_idx, custom_slot }.encode();
        // Solo full-room (`64 KiB`) groups benefit from SME2 on Apple Silicon,
        // matching `RoomPiece`; `sme2_serve` reads and strips `ACTION_SME2`
        // before passing `use_sme2` to `run_action`. Other targets have no
        // SME2 worker path, so skip the extra `local_rooms[0]` load/branch (#660).
        #[cfg(target_arch = "aarch64")]
        let arg = if count == 1 && self.local_bytes >= ROOM_LEN && self.bufs.local_rooms[0] != NONE { base | ACTION_SME2 } else { base };
        #[cfg(not(target_arch = "aarch64"))]
        let arg = base;
        self.dispatch_one(arg);
    }

    #[inline]
    fn dispatch_one(&mut self, arg: u64) {
        dispatch_actions(self.pipe_slot, self.source_slot, self.storage, core::slice::from_ref(&arg), false);
    }

    fn dispatch_many(&mut self, count: usize, near: bool) {
        dispatch_actions(self.pipe_slot, self.source_slot, self.storage, &self.bufs.action_buf[..count], near);
    }

    #[inline(always)]
    fn group_ready(&mut self, group: u32, epoch: u64) -> bool {
        group == NONE || self.epoch_reached(group as usize, epoch)
    }

    /// Fold slot `s`'s finished pieces, in order, up to the first still
    /// being hashed. `keep_last` leaves the newest piece: an open
    /// message may end with it, and the last piece folds as the root.
    fn drain_pieces(&mut self, s: usize, keep_last: bool) {
        // Sound: as `storage()`.
        let st = unsafe { &*self.storage };
        let tree = st.tree_for(s, self.slots[s].mode != SlotMode::Default);
        let ended = matches!(self.slots[s].kind, SlotKind::WaitRoomMulti);
        let aborted = matches!(self.slots[s].kind, SlotKind::WaitAborted { .. });

        loop {
            let head = self.room_streams[s].head_piece;
            if head == NONE || (keep_last && head == self.room_streams[s].tail_piece) || !st.pieces[head as usize].done.load(Ordering::Acquire) {
                return;
            }
            // Sound: the piece is done (checked above), so its `next` and
            // `out` are the owner's again.
            let next = unsafe { *st.pieces[head as usize].next.get() };
            let out = unsafe { *st.pieces[head as usize].out.0.get() };
            self.free_pieces.push_back(head);

            let rs = &mut self.room_streams[s];
            rs.head_piece = next;
            if next == NONE {
                rs.tail_piece = NONE;
                let pos = rs.piece_slot_pos;
                rs.piece_slot_pos = NONE;
                let idx = pos as usize;
                self.piece_slots.swap_remove(idx);
                if let Some(&moved) = self.piece_slots.get(idx) {
                    self.room_streams[moved as usize].piece_slot_pos = pos;
                }
            }
            let rs = &mut self.room_streams[s];
            if aborted {
                continue;
            }

            // Sound: the caller alone writes a room message's stack
            // (workers write a slice message's slots, never both for one slot).
            let cvs = unsafe { &mut (*st.cvs[s].get()).whole };
            if ended && rs.merged_pieces + 1 == rs.len.div_ceil(ROOM_LEN as u64) {
                let root = match out {
                    RoomValue::First([left, right]) => tree.root_hash(&left, &right.into(), rs.len),
                    RoomValue::Whole(cv) => finish_pieces(tree, cvs, rs.stack_len, rs.merged_pieces, cv.into(), rs.len),
                    RoomValue::Last(last) => finish_pieces(tree, cvs, rs.stack_len, rs.merged_pieces, last, rs.len),
                };
                // Sound: the room message is done, with no other writer.
                unsafe { *st.hashes[s].get() = *root.as_bytes() };
                st.slot_done[s].store(true, Ordering::Relaxed);
                return;
            }
            let cv = match out {
                RoomValue::First([left, right]) => tree.parent_cv(&left, &right),
                RoomValue::Whole(cv) => cv,
                RoomValue::Last(_) => panic!("a short room is the last piece"),
            };
            push_piece(tree, cvs, &mut rs.stack_len, rs.merged_pieces, cv);
            rs.merged_pieces += 1;
        }
    }

    #[inline(always)]
    fn try_reap_one(&mut self) -> Option<Event<T, B, P>> {
        let &front = self.end_queue.front()?;
        let s = front as usize;

        let ready = match self.slots[s].kind {
            SlotKind::WaitSingle { group, epoch, .. } => self.group_ready(group, epoch),
            SlotKind::WaitMulti { .. } => self.storage().slot_done[s].load(Ordering::Acquire),
            SlotKind::WaitBatch { group, epoch } => {
                if group != NONE {
                    self.group_ready(group, epoch)
                } else {
                    self.storage().slot_done[s].load(Ordering::Acquire)
                }
            }
            SlotKind::WaitRoomMulti => {
                self.drain_pieces(s, false);
                self.storage().slot_done[s].load(Ordering::Acquire)
            }
            SlotKind::WaitAborted { group, epoch } => {
                self.drain_pieces(s, false);
                let rooms_done = self.room_streams[s].head_piece == NONE;
                rooms_done && self.group_ready(group, epoch)
            }
            SlotKind::Free | SlotKind::OpenEmpty { .. } | SlotKind::OpenShort { .. } | SlotKind::OpenShortDispatched { .. } | SlotKind::OpenRooms { .. } => {
                unreachable!()
            }
        };
        if !ready {
            return None;
        }

        self.end_queue.pop_front();
        let tag = self.slots[s].tag.take().expect("ended slot holds its tag");
        let kind = core::mem::replace(&mut self.slots[s].kind, SlotKind::Free);
        let event = match kind {
            SlotKind::WaitAborted { .. } => Event::Aborted { tag, owner: None },
            SlotKind::WaitSingle { has_owner, .. } | SlotKind::WaitMulti { has_owner } => {
                // Sound: the slot's work is done (`ready`), so its hash has no
                // writer; `has_owner` says the slot holds an owner, read out
                // here once (the slot is then Free).
                let hash = Hash::from_bytes(unsafe { *self.storage().hashes[s].get() });
                let owner = if has_owner { Some(unsafe { (*self.owners.slot(s)).assume_init_read() }) } else { None };
                Event::Hashed { tag, hash, owner }
            }
            SlotKind::WaitRoomMulti => {
                // Sound: as above.
                let hash = Hash::from_bytes(unsafe { *self.storage().hashes[s].get() });
                Event::Hashed { tag, hash, owner: None }
            }
            SlotKind::WaitBatch { .. } => {
                if self.batches_in_flight != 0 {
                    self.finish_batch_plan(s);
                }
                // Sound: a WaitBatch slot holds its batch and digests (batch
                // wrote them), read out here once.
                let (batch, digests) = unsafe { (*self.batches.slot(s)).assume_init_read() };
                Event::Batch { tag, batch, digests }
            }
            _ => unreachable!(),
        };
        self.free_slots.push_back(front);
        return Some(event);
    }

    #[cold]
    #[inline(never)]
    fn record_batch_plan(&mut self, s: usize, mut plan: Plan) {
        self.batches_in_flight += 1;
        plan.in_flight = self.batches_in_flight as usize;
        self.bufs.batch_plans[s] = Some(plan);
    }

    #[cold]
    #[inline(never)]
    fn finish_batch_plan(&mut self, s: usize) {
        if let Some(plan) = self.bufs.batch_plans[s].take() {
            self.batches_in_flight -= 1;
            plan.done();
        }
    }

    fn reap(&mut self) {
        while self.events.len() < self.limits.messages {
            let Some(ev) = self.try_reap_one() else { break };
            self.events.push_back(ev);
        }
    }

    fn has_in_flight_work(&self) -> bool {
        let st = self.storage();
        let slot = self.pipe_slot;
        for g in 0..self.group_count {
            let assigned = self.assigned_group_epoch[g];
            if assigned != 0 && slot.group_completed[g].load(Ordering::Acquire) < assigned {
                return true;
            }
        }
        for p in &st.pieces {
            if !p.done.load(Ordering::Acquire) {
                return true;
            }
        }
        for s in 0..self.slots.len() {
            match self.slots[s].kind {
                SlotKind::WaitMulti { .. } | SlotKind::WaitBatch { group: NONE, .. } => {
                    if !st.slot_done[s].load(Ordering::Acquire) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }
}

impl<T, B, P> Drop for Pipeline<T, B, P> {
    fn drop(&mut self) {
        if self.has_in_flight_work() {
            stop_process("blake3-servil: Pipeline dropped while worker tasks are still in flight\n");
        }
        // Release any credits held on uncommitted short rooms sitting in un-ended slots
        // (e.g. during panic unwind after a precondition check failed with zero workers running).
        for s in 0..self.slots.len() {
            if let SlotKind::OpenShort { room: room_idx, .. } = self.slots[s].kind {
                self.storage().rooms.release_n(room_idx, 1);
            }
        }
        if self.open_group.take().is_some() {
            for &r in &self.bufs.local_rooms[..self.local_count] {
                if r != NONE {
                    self.storage().rooms.release_n(r, 1);
                }
            }
        }
        if let Some(slot) = self.source_slot {
            Source::unregister(slot);
            crate::lanes::sources::closed();
        }
        let storage_ptr = self.storage;
        let storage = self.storage();
        let pipe_slot = self.pipe_slot;
        // Pre-reserve one hold per room slot before stamping ROOM_CLOSING_BIT so
        // any surviving Room dropped concurrently on another thread cannot drop
        // `storage.holders` to 0 while this loop is still running.
        let room_count = storage.rooms.count;
        storage.holders.fetch_add(room_count, Ordering::Relaxed);
        let mut survivors = 0usize;
        for r in &storage.rooms.refs {
            let prev = r.fetch_or(ROOM_CLOSING_BIT, Ordering::SeqCst);
            if prev != 0 {
                survivors += 1;
            }
        }
        let release_holds = (room_count - survivors) + 1;
        let next_group_epoch = self.next_group_epoch;
        let next_loan_epoch = self.next_loan_epoch;
        struct ReleaseStorage {
            storage: *mut PipeStorage,
            holds: usize,
            slot: &'static PipeSlot,
            next_group_epoch: u64,
            next_loan_epoch: u64,
        }
        impl Drop for ReleaseStorage {
            fn drop(&mut self) {
                PipeSlot::release(self.slot, self.next_group_epoch, self.next_loan_epoch);
                // Sound: `Pipeline::drop` verified zero outstanding worker work,
                // returned local room credits, reserved `room_count` holds before
                // stamping `ROOM_CLOSING_BIT`, and surrenders
                // `release_holds = (room_count - survivors) + 1` unique holds
                // (all non-surviving rooms plus the Pipeline's initial hold).
                unsafe { PipeStorage::release_n(self.storage, self.holds) };
            }
        }
        struct DrainPending<'a, T, B, P>(&'a mut Pipeline<T, B, P>);
        impl<T, B, P> Drop for DrainPending<'_, T, B, P> {
            fn drop(&mut self) {
                while let Some(s_idx) = self.0.end_queue.pop_front() {
                    let s = s_idx as usize;
                    match core::mem::replace(&mut self.0.slots[s].kind, SlotKind::Free) {
                        SlotKind::WaitSingle { has_owner: true, .. } | SlotKind::WaitMulti { has_owner: true } => {
                            let ptr = self.0.owners.slot(s);
                            let _rest = DrainPending(&mut *self.0);
                            // Sound: a slot waiting with `has_owner` holds an owner no
                            // event took.
                            unsafe { (*ptr).assume_init_drop() };
                            core::mem::forget(_rest);
                        }
                        SlotKind::WaitBatch { .. } => {
                            let ptr = self.0.batches.slot(s);
                            let _rest = DrainPending(&mut *self.0);
                            // Sound: a WaitBatch slot holds its batch and digests.
                            unsafe { (*ptr).assume_init_drop() };
                            core::mem::forget(_rest);
                        }
                        _ => {}
                    }
                }
            }
        }
        // Guards run in LIFO order (`_drain` then `_release`), so even if
        // dropping the saved waker or one owner unwinds, every remaining owner
        // and batch still drops, `PipeSlot` returns to `FREE_PIPE_SLOTS`, and
        // `PipeStorage` is released cleanly.
        let _release = ReleaseStorage { storage: storage_ptr, holds: release_holds, slot: pipe_slot, next_group_epoch, next_loan_epoch };
        let _drain = DrainPending(self);
        pipe_slot.waker.clear();
    }
}

trait OpenSlotMode {
    fn install(&mut self, storage: &PipeStorage, slot: usize) -> SlotMode;
}

struct DefaultOpenMode;
impl OpenSlotMode for DefaultOpenMode {
    #[inline(always)]
    fn install(&mut self, _storage: &PipeStorage, _slot: usize) -> SlotMode {
        SlotMode::Default
    }
}

struct OverrideOpenMode(Option<(TreeHasher, SlotMode)>);
impl OpenSlotMode for OverrideOpenMode {
    #[inline(always)]
    fn install(&mut self, storage: &PipeStorage, slot: usize) -> SlotMode {
        let (tree, slot_mode) = self.0.take().expect("message_with tree present before completion");
        // Sound: `slot` just came off `free_slots`, so no worker task reads
        // `slot_trees[slot]` until work is dispatched for `slot`.
        unsafe { *storage.slot_trees[slot].get() = tree };
        slot_mode
    }
}

#[inline]
fn dispatch_actions(pipe_slot: &'static PipeSlot, source_slot: Option<usize>, storage: *const PipeStorage, args: &[u64], near: bool) {
    let ctx = storage as *const ();
    match source_slot {
        // Sound: this Pipeline exclusively publishes to its `PipeSlot`'s
        // source (whose runner is `PipeStorage::run_action`), and
        // `*storage` stays live until every published action finishes.
        Some(_) => unsafe { pipe_slot.source.publish_actions(ctx, args, near) },
        None => {
            for &arg in args {
                // Sound: `ctx` is this Pipeline's live `PipeStorage`, as `run_action` requires.
                unsafe { PipeStorage::run_action(ctx, arg, false) };
            }
        }
    }
}

trait WaitKind<T, B, P> {
    type Output;
    fn poll_kind(&mut self, pipe: &mut Pipeline<T, B, P>, cx: &mut Context<'_>) -> Poll<Self::Output>;
}

struct WaitFut<'a, T, B, P, S> {
    pipe: &'a mut Pipeline<T, B, P>,
    state: S,
    registered: bool,
}

impl<T, B, P, S> Unpin for WaitFut<'_, T, B, P, S> {}

impl<T, B, P, S> Drop for WaitFut<'_, T, B, P, S> {
    fn drop(&mut self) {
        if self.registered {
            self.pipe.pipe_slot.waker.clear();
        }
    }
}

impl<T, B, P, S: WaitKind<T, B, P>> Future for WaitFut<'_, T, B, P, S> {
    type Output = S::Output;

    #[inline(always)]
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = &mut *self;
        match this.state.poll_kind(this.pipe, cx) {
            Poll::Ready(out) => {
                if this.registered {
                    this.pipe.pipe_slot.waker.clear();
                    this.registered = false;
                }
                Poll::Ready(out)
            }
            Poll::Pending => {
                this.registered = true;
                Poll::Pending
            }
        }
    }
}

struct MessageOpenState<T, M: OpenSlotMode> {
    // Tag and single-room hint are consumed together. With a unit tag,
    // the hint and completion state fit in one byte.
    pending: Option<(T, bool)>,
    mode: M,
}

impl<T, B, P, M: OpenSlotMode> WaitKind<T, B, P> for MessageOpenState<T, M> {
    type Output = Message;

    #[inline(always)]
    fn poll_kind(&mut self, pipe: &mut Pipeline<T, B, P>, cx: &mut Context<'_>) -> Poll<Message> {
        let Some((_, hint_single_room)) = self.pending else {
            panic!("Pipeline::message future polled after completion");
        };
        let slot = match pipe.free_slots.pop_front() {
            Some(s) => s,
            None => match pipe.poll_message_slow(cx) {
                Poll::Ready(s) => s,
                Poll::Pending => return Poll::Pending,
            },
        };
        let mode = self.mode.install(pipe.storage(), slot as usize);
        let sm = &mut pipe.slots[slot as usize];
        sm.tag = self.pending.take().map(|(tag, _)| tag);
        sm.kind = SlotKind::OpenEmpty { hint_single_room };
        sm.mode = mode;
        pipe.open_messages += 1;
        Poll::Ready(Message { pipeline_id: pipe.id, slot })
    }
}

struct RoomState {
    done: bool,
}

impl<T, B, P> WaitKind<T, B, P> for RoomState {
    type Output = Room;

    #[inline(always)]
    fn poll_kind(&mut self, pipe: &mut Pipeline<T, B, P>, cx: &mut Context<'_>) -> Poll<Room> {
        assert!(!self.done, "Pipeline::room future polled after completion");
        if let Some(r) = pipe.pop_cached_room() {
            self.done = true;
            return Poll::Ready(r);
        }
        match pipe.poll_room(cx) {
            Poll::Ready(r) => {
                self.done = true;
                Poll::Ready(r)
            }
            Poll::Pending => Poll::Pending,
        }
    }
}

struct ReadyState;

impl<T, B, P> WaitKind<T, B, P> for ReadyState {
    type Output = ();

    #[inline(always)]
    fn poll_kind(&mut self, pipe: &mut Pipeline<T, B, P>, cx: &mut Context<'_>) -> Poll<()> {
        if !pipe.events.is_empty() {
            return Poll::Ready(());
        }
        pipe.poll_ready(cx)
    }
}

/// `block_on`'s waker: it wakes its thread, and remembers that it did.
struct ThreadPark {
    thread: thread::Thread,
    /// Set by a wake; taken by `block_on` before it sleeps. The thread's
    /// park token alone would not do: another wait on the same thread (a
    /// `block_on` inside a poll, a blocking receive) takes the token, and
    /// the wake with it.
    woken: AtomicBool,
}

impl std::task::Wake for ThreadPark {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }
    fn wake_by_ref(self: &Arc<Self>) {
        self.woken.store(true, Ordering::Release);
        self.thread.unpark();
    }
}

crate::pipeline_sync::thread_local! {
    static BLOCK_ON_PARK: Arc<ThreadPark> = Arc::new(ThreadPark { thread: thread::current(), woken: AtomicBool::new(false) });
    static BLOCK_ON_WAKER: Waker = BLOCK_ON_PARK.with(|park| Waker::from(Arc::clone(park)));
    static IN_BLOCK_ON: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

#[inline(always)]
fn in_block_on() -> bool {
    IN_BLOCK_ON.try_with(core::cell::Cell::get).unwrap_or(false)
}

fn prepare_thread() {
    let _ = BLOCK_ON_WAKER.try_with(|_| {});
}

/// Drive `future` to completion on the current thread, parking between polls.
///
/// A `block_on` may run inside a poll of another on the same thread (a
/// future whose poll calls a helper built on this function). The two
/// share the thread's waker, and the inner one may take a wake that was
/// the outer one's: so when the inner one has taken a wake (whether it
/// slept for it or found it noted already), the outer future is polled
/// once more before it sleeps, whether or not the wake was its own. A
/// future whose every poll runs a `block_on` that takes a wake is
/// therefore polled again after each, with no wake of its own.
///
/// # Panics
///
/// On a thread that is ending, once its thread-local values are being
/// destroyed: `block_on` keeps its waker and its state in thread-local
/// storage, and a call from the destructor of another thread-local value
/// may find them gone (the standard library's panic for that).
///
/// # Examples
///
/// Two messages open at once, fed in turns, with `Pipeline` called again while
/// handling a completed event:
/// ```
/// # blake3_servil::initialize_multithreaded(None);
/// use blake3_servil::{Mode, convenience, throughput::{Event, Limits, Pipeline, block_on}};
///
/// let mut pipeline: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 4, rooms: 4 });
/// block_on(async {
///     let mut a = pipeline.message("A", None).await;
///     let mut b = pipeline.message("B", None).await;
///     let mut room = pipeline.room().await;
///     room.bytes_mut()[..3].copy_from_slice(b"foo");
///     pipeline.commit(&mut a, &mut room, 3);
///     room.bytes_mut()[..4].copy_from_slice(b"quux");
///     pipeline.commit(&mut b, &mut room, 4);
///     drop(room);
///     pipeline.end(a);
///     pipeline.end(b);
///     pipeline.ready().await;
///     let mut seen = Vec::new();
///     while seen.len() < 2 {
///         if let Some(Event::Hashed { tag, hash, .. }) = pipeline.next_event() {
///             seen.push((tag, hash));
///             if tag == "A" {
///                 let follow = pipeline.message("C", None).await;
///                 pipeline.end(follow);
///             }
///         } else {
///             pipeline.ready().await;
///         }
///     }
///     assert_eq!(seen[0], ("A", convenience::hash(b"foo")));
///     assert_eq!(seen[1], ("B", convenience::hash(b"quux")));
///     while pipeline.next_event().is_none() {
///         pipeline.ready().await;
///     }
/// });
/// ```
///
/// A task holding a `Pipeline`, `Message`, and `Room` across `.await` is `Send`
/// and `'static` (what `tokio::spawn` requires):
/// ```
/// # blake3_servil::initialize_multithreaded(None);
/// use blake3_servil::{Mode, throughput::{Limits, Pipeline, block_on}};
/// fn assert_send_static<F: core::future::Future + Send + 'static>(f: F) -> F { f }
/// async fn read(into: &mut [u8]) -> usize { into[..5].copy_from_slice(b"hello"); 5 }
///
/// let task = assert_send_static(async {
///     let mut pipeline = Pipeline::<u64, Vec<u8>>::new(Mode::Plain, Limits { messages: 2, rooms: 4 });
///     let mut m = pipeline.message(7, None).await;
///     let mut room = pipeline.room().await;
///     let n = read(room.bytes_mut()).await;
///     pipeline.commit(&mut m, &mut room, n);
///     drop(room);
///     pipeline.end(m);
///     let whole = pipeline.message(8, None).await;
///     pipeline.owned(whole, vec![1, 2, 3]);
///     let mut got = 0;
///     while got < 2 {
///         if pipeline.next_event().is_some() { got += 1; } else { pipeline.ready().await; }
///     }
/// });
/// block_on(task);
/// ```
///
/// A message used after `end` is refused by the compiler:
/// ```compile_fail,E0382
/// use blake3_servil::throughput::{Pipeline, Room};
/// async fn bad(pipeline: &mut Pipeline<u64>, room: &mut Room) {
///     let mut m = pipeline.message(1, None).await;
///     pipeline.end(m);
///     pipeline.commit(&mut m, room, 1);
/// }
/// ```
///
/// A lent buffer cannot be freed while its [`Lent`] guard lives:
/// ```compile_fail,E0505
/// use blake3_servil::throughput::Pipeline;
/// async fn bad(pipeline: &mut Pipeline<u64>) {
///     let buffer = vec![0u8; 1024];
///     let m = pipeline.message(1, None).await;
///     let guard = unsafe { pipeline.lent(m, &buffer) };
///     drop(buffer);
///     pipeline.ready().await;
///     drop(guard);
/// }
/// ```
///
/// nor mutated while its [`Lent`] guard lives:
/// ```compile_fail,E0502
/// use blake3_servil::throughput::Pipeline;
/// async fn bad(pipeline: &mut Pipeline<u64>) {
///     let mut buffer = vec![0u8; 1024];
///     let m = pipeline.message(1, None).await;
///     let guard = unsafe { pipeline.lent(m, &buffer) };
///     buffer[0] = 1;
///     pipeline.ready().await;
///     drop(guard);
/// }
/// ```
///
/// Held until the event exists, `lent` compiles and drops cleanly before the buffer:
/// ```
/// # blake3_servil::initialize_multithreaded(None);
/// use blake3_servil::{Mode, convenience, throughput::{Event, Limits, Pipeline, block_on}};
/// let mut pipeline: Pipeline<_> = Pipeline::new(Mode::Plain, Limits { messages: 2, rooms: 0 });
/// block_on(async {
///     let buffer = vec![9u8; 1 << 20];
///     let m = pipeline.message(1u64, None).await;
///     let _guard = unsafe { pipeline.lent(m, &buffer) };
///     pipeline.ready().await;
/// });
/// match pipeline.next_event() {
///     Some(Event::Hashed { hash, .. }) => assert_eq!(hash, convenience::hash(&vec![9u8; 1 << 20])),
///     _ => panic!("expected Hashed"),
/// }
/// ```
///
/// `Pipeline::new` (without owner type) exposes no `owned` method:
/// ```compile_fail,E0599
/// use blake3_servil::throughput::Pipeline;
/// async fn bad(pipeline: &mut Pipeline<u64>) {
///     let m = pipeline.message(1, None).await;
///     pipeline.owned(m, ());
/// }
/// ```
///
/// A batch over borrowed blocks is refused on the default pipeline (`OwnedBatch` required):
/// ```compile_fail,E0308
/// use blake3_servil::throughput::{Batch, Block, Pipeline};
/// async fn bad(pipeline: &mut Pipeline<u64>, blocks: &[Block]) {
///     let batch = Batch::from_blocks(blocks, 64);
///     let m = pipeline.message(1, None).await;
///     pipeline.batch(m, batch, Box::new([]));
/// }
/// ```
///
/// Even a `Batch<'static>` pipeline refuses non-`'static` borrowed blocks:
/// ```compile_fail,E0521
/// use blake3_servil::throughput::{Batch, Block, Pipeline};
/// async fn bad(pipeline: &mut Pipeline<u64, (), Batch<'static>>, blocks: &[Block]) {
///     let batch = Batch::from_blocks(blocks, 64);
///     let m = pipeline.message(1, None).await;
///     pipeline.batch(m, batch, Box::new([]));
/// }
/// ```
///
/// Two concurrent waits on one pipeline are refused (`&mut Pipeline`):
/// ```compile_fail,E0499
/// use blake3_servil::throughput::Pipeline;
/// async fn bad(pipeline: &mut Pipeline<u64>) {
///     let slot = pipeline.message(1, None);
///     let ev = pipeline.ready();
///     let _ = (slot.await, ev.await);
/// }
/// ```
pub fn block_on<F: Future>(future: F) -> F::Output {
    /// Whether this `block_on` runs inside another, and whether it took a wake.
    struct Guard(bool, bool);
    impl Drop for Guard {
        fn drop(&mut self) {
            IN_BLOCK_ON.with(|f| f.set(self.0));
            if self.0 && self.1 {
                // This `block_on` ran inside a poll of another, on the one
                // waker the two share: a wake it took may have been the
                // other's, which polls once more before it sleeps. Only
                // where it took one: an outer future that runs a
                // `block_on` in each poll would otherwise never sleep.
                BLOCK_ON_PARK.with(|park| park.woken.store(true, Ordering::Release));
            }
        }
    }
    let prev = IN_BLOCK_ON.with(|f| f.replace(true));
    let mut guard = Guard(prev, false);
    let mut future = core::pin::pin!(future);
    BLOCK_ON_PARK.with(|park| {
        BLOCK_ON_WAKER.with(|waker| {
            let mut cx = Context::from_waker(waker);
            if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
                return output;
            }
            let started = crate::lanes::now();
            let mut yielded = started;
            loop {
                crate::lanes::poll_pause(&mut yielded);
                let may_park = crate::lanes::now() - started >= crate::lanes::SPIN_BEFORE_SLEEP;
                if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
                    return output;
                }
                if may_park {
                    // Asleep until a wake, one that came during the poll
                    // included, whoever took the thread's park token since.
                    while !park.woken.swap(false, Ordering::Acquire) {
                        thread::park();
                    }
                    guard.1 = true;
                }
            }
        })
    })
}

// The standard library's tests alone: under Shuttle
// (tests/shuttle_pipeline.rs) this file is compiled without them.
#[cfg(all(test, not(shuttle)))]
#[path = "../tests/unit/pipeline.rs"]
mod test;
