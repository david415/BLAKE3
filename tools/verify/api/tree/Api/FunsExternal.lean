module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace tree_api

/-- Abstract runtime boundary for opaque domain derivation (`Domain::from_mode`,
    proved in `extra/`), platform/SME2 turn selectors, AArch64 NEON/parent
    kernels, subtree leaf/half kernels, and `incremental::Hasher` XOF hooks. -/
class TreeRuntime where
  domain_from_mode : Mode → Result domain.Domain
  platform_detect : Result platform.Platform
  platform_own_core : Result platform.Platform
  sme2_turn_take : platform.Platform → Bool → Result platform.Sme2Turn
  sme2_turn_platform : platform.Sme2Turn → Result platform.Platform
  aarch64_parent_compress :
    Std.Array U32 8#usize → U8 → Std.Array U8 32#usize → Std.Array U8 32#usize →
      Result (Std.Array U8 32#usize)
  cv_on :
    throughput.TreeHasher → platform.Platform → U64 → Slice U8 →
      Result (Std.Array U8 32#usize)
  halves_on :
    throughput.TreeHasher → platform.Platform → U64 → Slice U8 →
      Result (Std.Array (Std.Array U8 32#usize) 2#usize)
  hash_one_block_root : Slice U8 → Std.Array U32 8#usize → U8 → Result Hash
  hash_chunk_slice_unrolled :
    Slice U8 → Std.Array U32 8#usize → U64 → U8 → U8 → Std.Array U8 32#usize →
      Result (Std.Array U8 32#usize)
  hash_two_chunks_unrolled :
    Slice U8 → Std.Array U32 8#usize → U64 → U8 →
      Result (Std.Array (Std.Array U8 32#usize) 2#usize)
  hash_serial_on :
    Slice U8 → Std.Array U32 8#usize → U8 → platform.Platform → Result Hash
  hasher_new : Mode → Option U64 → Result incremental.Hasher
  hasher_update :
    incremental.Hasher → Slice U8 →
      Result (incremental.Hasher × (incremental.Hasher → incremental.Hasher))
  hasher_finalize_xof : incremental.Hasher → Result OutputReader

/-- UTF-8 byte-slice conversion for string literals inside `tree_api`, avoiding `by decide`
    string-literal reduction proofs in Lean 4.36 `leanchecker --from-export`. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

def core.num.U64.trailing_zeros (n : U64) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

def core.fmt.num.imp.DisplayUsize.fmt (_ : Usize) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.fmt.num.imp.DisplayU32.fmt (_ : U32) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.fmt.num.imp.DisplayU64.fmt (_ : U64) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def dummyFmtArg : core.fmt.rt.Argument := ()
def dummyFmtArgs : core.fmt.Arguments := ()

def core.fmt.rt.Argument.new_display {T : Type _} (_ : core.fmt.Display T) (_ : T) :
    Result core.fmt.rt.Argument := ok dummyFmtArg

def core.fmt.rt.Argument.new_debug {T : Type _} (_ : core.fmt.Debug T) (_ : T) :
    Result core.fmt.rt.Argument := ok dummyFmtArg

def core.fmt.Arguments.new {n m : Usize}
    (_ : Std.Array U8 n) (_ : Std.Array core.fmt.rt.Argument m) :
    Result core.fmt.Arguments := ok dummyFmtArgs

def core.fmt.Arguments.from_str (_ : Str) : Result core.fmt.Arguments :=
  ok dummyFmtArgs

def core.fmt.Formatter.write_fmt (f : core.fmt.Formatter) (_ : core.fmt.Arguments) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def domain.Domain.from_mode [rt : TreeRuntime] := rt.domain_from_mode
def platform.Platform.detect [rt : TreeRuntime] := rt.platform_detect
def platform.Platform.own_core [rt : TreeRuntime] := rt.platform_own_core
def platform.Sme2Turn.take [rt : TreeRuntime] := rt.sme2_turn_take
def platform.Sme2Turn.platform [rt : TreeRuntime] := rt.sme2_turn_platform
def throughput.aarch64_parent_compress [rt : TreeRuntime] := rt.aarch64_parent_compress
def throughput.TreeHasher.cv_on [rt : TreeRuntime] := rt.cv_on
def throughput.TreeHasher.halves_on [rt : TreeRuntime] := rt.halves_on
def hash_one_block_root [rt : TreeRuntime] := rt.hash_one_block_root
def neon_hybrid.hash_chunk_slice_unrolled [rt : TreeRuntime] := rt.hash_chunk_slice_unrolled
def neon_hybrid.hash_two_chunks_unrolled [rt : TreeRuntime] := rt.hash_two_chunks_unrolled
def hash_serial_on [rt : TreeRuntime] := rt.hash_serial_on
def incremental.Hasher.new [rt : TreeRuntime] := rt.hasher_new
def incremental.Hasher.update [rt : TreeRuntime] := rt.hasher_update
def incremental.Hasher.finalize_xof [rt : TreeRuntime] := rt.hasher_finalize_xof

end tree_api
