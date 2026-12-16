module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace threads_std

/-- Abstract boundary for the `blake3-servil-core` `Hasher` and `OutputReader`
    calls invoked by `blake3-servil`'s `std::io` wrappers. `StdioContract`
    specifies the assumptions on these calls; this suite does not link the
    separate core proofs to the wrappers. -/
class StdioRuntime where
  hasher_new :
    blake3_servil_core.Mode → Option U64 → Result blake3_servil_core.incremental.Hasher
  hasher_update :
    blake3_servil_core.incremental.Hasher → Slice U8 →
      Result (blake3_servil_core.incremental.Hasher ×
        (blake3_servil_core.incremental.Hasher → blake3_servil_core.incremental.Hasher))
  hasher_finalize :
    blake3_servil_core.incremental.Hasher → Result blake3_servil_core.Hash
  hasher_finalize_xof :
    blake3_servil_core.incremental.Hasher → Result blake3_servil_core.OutputReader
  hasher_length_hint :
    blake3_servil_core.incremental.Hasher → Result (Option U64)
  xof_fill :
    blake3_servil_core.OutputReader → Slice U8 →
      Result (blake3_servil_core.OutputReader × Slice U8)
  xof_position :
    blake3_servil_core.OutputReader → Result U64
  xof_set_position :
    blake3_servil_core.OutputReader → U64 → Result blake3_servil_core.OutputReader
  -- Assume allocation succeeds; no assumption about the error token.
  io_error : core.io.error.ErrorKind → Str → core.io.error.Error

/-- UTF-8 byte-slice conversion avoiding `by decide` string-literal proofs in `leanchecker`. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

/-- The concrete stdlib conversion at the seek boundary. Neither a
    negative operand nor one past `u64::MAX` can convert successfully. -/
def U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from (x : I128) :
    Result (core.result.Result U64 core.num.error.TryFromIntError) :=
  if 0 ≤ x.val ∧ x.val < 2^64 then ok (.Ok (IScalar.hcast .U64 x)) else ok (.Err ())

def alloc.io.error.Error.new [rt : StdioRuntime] (k : core.io.error.ErrorKind) (msg : Str) :=
  ok (rt.io_error k msg)

def core.io.error.Error.kind (e : core.io.error.Error) : Result core.io.error.ErrorKind :=
  ok (if e.is_interrupted then .Interrupted else .Other)

def core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq
    (a b : core.io.error.ErrorKind) : Result Bool :=
  ok (match a, b with
      | .Interrupted, .Interrupted => true
      | .Other, .Other => true
      | _, _ => false)

def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.num.Usize.checked_next_multiple_of (self rhs : Usize) : Result (Option Usize) :=
  if rhs.val = 0 then ok none
  else
    let r := self.val % rhs.val
    let add := if r = 0 then 0 else rhs.val - r
    if h : self.val + add ≤ UScalar.max .Usize then
      ok (some (UScalar.ofNatCore (self.val + add) (by
        have := Nat.two_pow_pos UScalarTy.Usize.numBits; rw [UScalar.max] at h; omega)))
    else ok none

def core.option.Option.and_then {T U F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U))
    (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => inst.call_once f x

/-- `?` returning `Result<&mut Hasher, Error>` asks for a second component
    even on the residual branch. The error carries no mutable hasher borrow;
    the generated call discards that component. Preserve the prelude's entire
    conversion and supply only the unused field. -/
def fromResidualBorrow (T : Type) (conv : core.convert.From core.io.error.Error core.io.error.Error)
    (residual : core.result.Result Never core.io.error.Error) :
    Result (core.result.Result T core.io.error.Error × Unit) := do
  let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T conv residual
  ok (err, ())

def core.result.Result.is_err {T E : Type _} : core.result.Result T E → Result Bool
  | .Ok _ => ok false
  | .Err _ => ok true

def alloc.io.read.Read.read.default {Self : Type _} (inst : alloc.io.read.Read Self)
    (self : Self) (buf : Slice U8) :=
  inst.read self buf

def blake3_servil_core.BLOCK_LEN : Result Usize := ok 64#usize

def blake3_servil_core.block.Block.ZERO : Result blake3_servil_core.block.Block :=
  ok (Std.Array.repeat 64#usize 0#u8)

def blake3_servil_core.block.Block.Insts.CoreCloneClone.clone
    (b : blake3_servil_core.block.Block) : Result blake3_servil_core.block.Block := ok b

/-- Exact `blake3_servil_core::__private::blocks_per` (verified in `batch/BlockSlots.lean`). -/
def blake3_servil_core.__private.blocks_per (message_len : Usize) : Result Usize := do
  let i ← core.num.Usize.div_ceil message_len 64#usize
  ok (core.cmp.impls.OrdUsize.max i 1#usize)

def blake3_servil_core.incremental.Hasher.Insts.CoreCloneClone.clone
    (h : blake3_servil_core.incremental.Hasher) := ok h
def blake3_servil_core.OutputReader.Insts.CoreCloneClone.clone
    (r : blake3_servil_core.OutputReader) := ok r

def core.fmt.num.imp.DisplayUsize.fmt (_ : Usize) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def blake3_servil_core.incremental.Hasher.Insts.CoreFmtDebug.fmt
    (_ : blake3_servil_core.incremental.Hasher) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def blake3_servil_core.OutputReader.Insts.CoreFmtDebug.fmt
    (_ : blake3_servil_core.OutputReader) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def dummyFmtArg : core.fmt.rt.Argument := ()
def dummyFmtArgs : core.fmt.Arguments := ()
def core.fmt.rt.Argument.new_display {T : Type _} (_ : core.fmt.Display T) (_ : T) :
    Result core.fmt.rt.Argument := ok dummyFmtArg
def core.fmt.Arguments.new {n m : Usize}
    (_ : Std.Array U8 n) (_ : Std.Array core.fmt.rt.Argument m) :
    Result core.fmt.Arguments := ok dummyFmtArgs

def blake3_servil_core.incremental.Hasher.new [rt : StdioRuntime] := rt.hasher_new
def blake3_servil_core.incremental.Hasher.update [rt : StdioRuntime] := rt.hasher_update
def blake3_servil_core.incremental.Hasher.finalize [rt : StdioRuntime] := rt.hasher_finalize
def blake3_servil_core.incremental.Hasher.finalize_xof [rt : StdioRuntime] := rt.hasher_finalize_xof
def blake3_servil_core.__private.hasher_length_hint [rt : StdioRuntime] := rt.hasher_length_hint
def blake3_servil_core.OutputReader.fill [rt : StdioRuntime] := rt.xof_fill
def blake3_servil_core.OutputReader.position [rt : StdioRuntime] := rt.xof_position
def blake3_servil_core.OutputReader.set_position [rt : StdioRuntime] := rt.xof_set_position

end threads_std
