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
