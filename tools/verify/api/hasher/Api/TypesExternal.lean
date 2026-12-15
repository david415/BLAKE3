module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

namespace hasher_api

/-- Model of `core::slice::iter::ChunksExactMut<T>` (used by `hasher::le_bytes`). -/
structure core.slice.iter.ChunksExactMut (T : Type _) where
  buf : Slice T
  width : Nat
  offset : Nat

/-- Abstract value carrier for `blake3_servil_core::hasher::CvStack` (lazy Merkle-tree CV stack). -/
abbrev hasher.CvStack := List (Std.Array U8 32#usize)

/-- Abstract value carrier for `blake3_servil_core::incremental::stage::Stage` (staged byte count). -/
structure incremental.stage.Stage where
  staged_len : Usize

end hasher_api
