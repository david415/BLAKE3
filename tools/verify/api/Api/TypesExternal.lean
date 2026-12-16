module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/-- Value model of the forward mutable iterator. Like the prelude's
    IterMut, retain the slice for writebacks and advance a cursor. -/
structure actual_api.core.slice.iter.ChunksExactMut (T : Type) where
  buf : Slice T
  width : Nat
  offset : Nat

/-- Identity of the single static cell by initializer; loads are independent
    services, not projections of this value. No layout or memory model. -/
abbrev actual_api.core.sync.atomic.private.Align1 (T : Type) := T
structure actual_api.core.sync.atomic.Atomic (T _storage : Type) where
  initial : T
