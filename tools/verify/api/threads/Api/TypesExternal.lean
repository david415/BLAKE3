module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace threads_api

/-- Opaque representation of `blake3_servil_core::Hash` (32-byte digest). -/
abbrev blake3_servil_core.Hash := Std.Array U8 32#usize

/-- Opaque representation of `blake3_servil_core::ContextKey` (32-byte key). -/
abbrev blake3_servil_core.ContextKey := Std.Array U8 32#usize

/-- Representation of `blake3_servil_core::throughput::Cv` (32-byte CV + packed coordinate). -/
structure blake3_servil_core.throughput.Cv where
  value : Std.Array U8 32#usize
  place : U64
  deriving DecidableEq

/-- Representation of `blake3_servil_core::throughput::LastCv` (right-edge CV + range). -/
structure blake3_servil_core.throughput.LastCv where
  value : Std.Array U8 32#usize
  first_chunk : U64
  len : U64
  deriving DecidableEq

/-- Representation of `blake3_servil_core::throughput::TreeHasher` (key words + mode flags). -/
structure blake3_servil_core.throughput.TreeHasher where
  key : Std.Array U32 8#usize
  flags : U8
  on_this_core : Bool

/-- Value carrier for `blake3_servil_core::OutputReader` (byte stream + 64-bit cursor). -/
structure blake3_servil_core.OutputReader where
  stream : Nat → UInt8
  pos : U64

end threads_api
