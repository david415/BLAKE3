module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/-- Uninitialized storage carries no value. On x86 the generated `Padded`
    field already needs this model when the types are elaborated. -/
abbrev actual_api.core.mem.maybe_uninit.MaybeUninit (T : Type u) := Option T

/-- Value model of the forward mutable iterator. Like the prelude's
    IterMut, retain the slice for writebacks and advance a cursor. -/
structure actual_api.core.slice.iter.ChunksExactMut (T : Type) where
  buf : Slice T
  width : Nat
  offset : Nat

/-- One static cell of each type, identified by its initializer. Loads
    are service replies. No memory layout or concurrency model. -/
abbrev actual_api.core.sync.atomic.private.Align1 (T : Type) := T
abbrev actual_api.core.sync.atomic.private.Align2 (T : Type) := T
abbrev actual_api.core.sync.atomic.private.Align8 (T : Type) := T
structure actual_api.core.sync.atomic.Atomic (T _storage : Type) where
  initial : T
