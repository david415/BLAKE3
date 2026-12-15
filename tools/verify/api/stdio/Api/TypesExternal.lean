module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace threads_std

/-- Value carrier for `std::io::Error` (distinguishing `Interrupted` retries
    from other I/O errors with an arbitrary payload tag). -/
structure core.io.error.Error where
  is_interrupted : Bool
  code : Nat
  deriving DecidableEq

/-- Exact representation of `blake3_servil_core::block::Block` (64-byte block). -/
abbrev blake3_servil_core.block.Block := Std.Array U8 64#usize

/-- Exact representation of `blake3_servil_core::Hash` (32-byte digest). -/
abbrev blake3_servil_core.Hash := Std.Array U8 32#usize

/-- Representation of `blake3_servil_core::Mode`. -/
inductive blake3_servil_core.Mode where
  | Plain
  | Keyed : Std.Array U8 32#usize → blake3_servil_core.Mode
  | DeriveKey : Str → blake3_servil_core.Mode
  | DeriveKeyWith : Std.Array U8 32#usize → blake3_servil_core.Mode

/-- Value carrier for `blake3_servil_core::OutputReader` (XOF stream + 64-bit cursor). -/
structure blake3_servil_core.OutputReader where
  stream : Nat → UInt8
  pos : U64

/-- Value carrier for `blake3_servil_core::incremental::Hasher`. -/
structure blake3_servil_core.incremental.Hasher where
  key : Std.Array U32 8#usize
  flags : U8
  absorbed : List U8
  -- Effective heap capacity reported by the core, not the raw user hint.
  hint : Option U64
  poisoned : Bool

end threads_std
