module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace tree_api

/-- Abstract value carrier for `blake3_servil_core::incremental::Hasher`. -/
structure incremental.Hasher where
  key : Std.Array U32 8#usize
  flags : U8
  absorbed : List U8

/-- Abstract platform selector (`Platform::detect`, `Platform::own_core`, or SME2-granted). -/
inductive platform.Platform where
  | detected
  | ownCore
  | sme2
  deriving DecidableEq

/-- Abstract value carrier for `blake3_servil_core::platform::Sme2Turn`. -/
structure platform.Sme2Turn where
  plat : platform.Platform
  granted_sme2 : Bool
  deriving DecidableEq

end tree_api
