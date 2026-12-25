//! Producer-side FIFO rings (`IndexRing`, `EventRing`) and typed 64-bit
//! action / room-refword encodings (`RoomRefword`, `ActionExec`, `ActionArg`)
//! shared by [`crate::pipeline`] (standard library and Shuttle model alike).

pub(crate) use crate::lanes::sources::ACTION_SME2;

const _: () = assert!(ACTION_SME2 == 1 << 63);

/// High bit stamped onto `Rooms::refs[i]` by `Pipeline::drop` after all worker
/// tasks have finished, marking any still-live [`Room`] that outlives its
/// `Pipeline` so `Room::drop` releases `PipeStorage::holders` only in that rare
/// case and `make_room`/`Room::drop` pay zero `holders` atomics while the
/// `Pipeline` is alive (#494).
pub(crate) const ROOM_CLOSING_BIT: usize = 1usize << (usize::BITS - 1);

/// High bit of `ActionArg::Multi`'s 32-bit `b` payload: selects `PipeStorage::slot_trees[slot]`
/// instead of `PipeStorage::tree` without a worker-visible per-slot mode table.
pub(crate) const MULTI_CUSTOM_BIT: u32 = 1u32 << 31;

/// Compact fixed-capacity FIFO ring of `u32` indices over `Box<[u32]>`
/// (24 B inline on 64-bit, exact capacity, branchless wraparound, no pop write-back, zero `unsafe`).
pub(crate) struct IndexRing {
    buf: Box<[u32]>,
    head: u32,
    len: u32,
}

impl IndexRing {
    pub(crate) fn new(cap: usize) -> Self {
        assert!(cap <= (u32::MAX / 2) as usize, "IndexRing capacity fits u32 half-range");
        IndexRing { buf: vec![0u32; cap].into_boxed_slice(), head: 0, len: 0 }
    }

    #[inline(always)]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cfg(test)]
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.len as usize
    }

    #[cfg(test)]
    pub(crate) fn capacity(&self) -> usize {
        self.buf.len()
    }

    #[inline(always)]
    pub(crate) fn front(&self) -> Option<&u32> {
        if self.len == 0 { None } else { Some(&self.buf[self.head as usize]) }
    }

    #[inline(always)]
    pub(crate) fn push_back(&mut self, item: u32) {
        let cap = self.buf.len();
        let len = self.len as usize;
        assert!(len < cap, "IndexRing capacity exceeded");
        let mut idx = self.head as usize + len;
        if idx >= cap {
            idx -= cap;
        }
        self.buf[idx] = item;
        self.len += 1;
    }

    #[inline(always)]
    pub(crate) fn pop_front(&mut self) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        let item = self.buf[self.head as usize];
        let next = self.head + 1;
        self.head = if next as usize == self.buf.len() { 0 } else { next };
        self.len -= 1;
        Some(item)
    }
}

/// Fixed-capacity FIFO event queue over pre-allocated `VecDeque<X>` (32 B inline
/// on 64-bit, zero `unsafe`); `Pipeline::reap` enforces the logical `limits.messages`
/// bound while `push_back` asserts backing capacity so `VecDeque::grow` never runs.
pub(crate) struct EventRing<X>(std::collections::VecDeque<X>);

// Moving the `VecDeque` handle never moves its heap buffer and `EventRing` exposes
// no pinned element projection, preserving `Pipeline<T, B, P>: Unpin` even for
// `!Unpin` tags or owners.
impl<X> Unpin for EventRing<X> {}

impl<X> EventRing<X> {
    pub(crate) fn new(cap: usize) -> Self {
        assert!(core::mem::size_of::<X>() > 0, "EventRing requires non-ZST elements");
        let inner = std::collections::VecDeque::with_capacity(cap);
        assert!(inner.capacity() >= cap, "EventRing backing capacity");
        EventRing(inner)
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    #[cfg(test)]
    pub(crate) fn capacity(&self) -> usize {
        self.0.capacity()
    }

    #[inline(always)]
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline(always)]
    pub(crate) fn push_back(&mut self, item: X) {
        // In every build: hold callers to the pre-allocated backing buffer so the
        // queue never reallocates on the hot path; asserting `len != capacity`
        // proves `!is_full()` to LLVM at inline call sites, eliding `VecDeque::grow`.
        assert!(self.0.len() != self.0.capacity(), "EventRing backing capacity full");
        self.0.push_back(item);
    }

    #[inline(always)]
    pub(crate) fn pop_front(&mut self) -> Option<X> {
        self.0.pop_front()
    }
}

/// Typed view of a `Rooms::refs[i]` atomic word, encapsulating the high
/// `ROOM_CLOSING_BIT` flag and the remaining live credit count so callers
/// never mix raw bitmasks with credit arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RoomRefword(usize);

impl RoomRefword {
    #[inline(always)]
    pub(crate) const fn from_raw(raw: usize) -> Self {
        Self(raw)
    }

    #[inline(always)]
    pub(crate) const fn is_closing(self) -> bool {
        (self.0 & ROOM_CLOSING_BIT) != 0
    }

    #[inline(always)]
    pub(crate) const fn credits(self) -> usize {
        self.0 & !ROOM_CLOSING_BIT
    }
}

/// Correlated execution-mode flags carried by [`ActionArg::RoomPiece`] and
/// [`ActionArg::Multi`], replacing two separate booleans (`custom`, `sme2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ActionExec {
    Default,
    Custom,
    Sme2Default,
    Sme2Custom,
}

impl ActionExec {
    #[inline(always)]
    pub(crate) const fn from_flags(custom: bool, sme2: bool) -> Self {
        match (custom, sme2) {
            (false, false) => Self::Default,
            (true, false) => Self::Custom,
            (false, true) => Self::Sme2Default,
            (true, true) => Self::Sme2Custom,
        }
    }

    #[inline(always)]
    pub(crate) const fn is_custom(self) -> bool {
        matches!(self, Self::Custom | Self::Sme2Custom)
    }

    #[inline(always)]
    pub(crate) const fn is_sme2(self) -> bool {
        matches!(self, Self::Sme2Default | Self::Sme2Custom)
    }
}

/// Typed representation of a 64-bit action ticket payload carried through
/// `Source::publish_actions`. Makes invalid kind tags unwriteable and enforces
/// bitfield bounds in every build (release included).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ActionArg {
    Group { group: u32, custom_slot: u32 },
    RoomPiece { pnode: u32, exec: ActionExec },
    Multi { slot: u32, piece: u32, exec: ActionExec },
}

impl ActionArg {
    pub(crate) const MAX_A: u32 = (1 << 29) - 1;

    #[inline(always)]
    pub(crate) fn encode(self) -> u64 {
        let (kind, a, b, sme2): (u64, u32, u32, bool) = match self {
            ActionArg::Group { group, custom_slot } => (0, group, custom_slot, false),
            ActionArg::RoomPiece { pnode, exec } => (1, pnode, u32::from(exec.is_custom()), exec.is_sme2()),
            ActionArg::Multi { slot, piece, exec } => {
                assert!(piece < MULTI_CUSTOM_BIT, "multi piece index overlaps custom flag");
                let custom_bit = if exec.is_custom() { MULTI_CUSTOM_BIT } else { 0 };
                (2, slot, custom_bit + piece, exec.is_sme2())
            }
        };
        assert!(a <= Self::MAX_A, "action index exceeds 29-bit field");
        // Put the SME2 flag bit (bit 63) first so every `+` has a distinct
        // non-zero right operand (avoiding `x + (1<<63) == x - (1<<63)`).
        let sme2_bit = if sme2 { ACTION_SME2 } else { 0 };
        sme2_bit + ((kind << 61) + ((a as u64) << 32) + (b as u64))
    }

    #[inline(always)]
    pub(crate) fn decode(arg: u64) -> Self {
        let sme2 = (arg & ACTION_SME2) != 0;
        let clean = arg & !ACTION_SME2;
        let kind = clean >> 61;
        let a = u32::try_from((clean >> 32) & u64::from(Self::MAX_A)).expect("29-bit field fits u32");
        let b = u32::from_le_bytes(clean.to_le_bytes()[..4].try_into().unwrap());
        match kind {
            0 => ActionArg::Group { group: a, custom_slot: b },
            1 => ActionArg::RoomPiece { pnode: a, exec: ActionExec::from_flags(b != 0, sme2) },
            2 => ActionArg::Multi { slot: a, piece: b & !MULTI_CUSTOM_BIT, exec: ActionExec::from_flags((b & MULTI_CUSTOM_BIT) != 0, sme2) },
            _ => unreachable!("invalid ActionArg kind tag"),
        }
    }
}
