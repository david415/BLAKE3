module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace extra_api

/-- Abstract runtime boundary for opaque constant-time assembly (`ct::eq_32`),
    one-shot `hash_serial`, key word loading (`platform::words_from_le_bytes_32`,
    separately proved in `Key.lean`), and `TreeHasher::bare_parent_cv`. -/
class ExtraRuntime where
  ct_eq_32 : Std.Array U8 32#usize → Std.Array U8 32#usize → Result Bool
  hash_serial : Slice U8 → Std.Array U32 8#usize → U8 → Result Hash
  words_from_le_bytes_32 : Std.Array U8 32#usize → Result (Std.Array U32 8#usize)
  bare_parent_cv :
    throughput.TreeHasher → Std.Array U8 32#usize → Std.Array U8 32#usize →
      Result (Std.Array U8 32#usize)

/-- UTF-8 byte-slice conversion for string literals inside `extra_api`, avoiding `by decide`
    string-literal reduction proofs in Lean 4.36 `leanchecker --from-export`. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U64 x

def core.num.U64.trailing_zeros (n : U64) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

def core.result.Result.ok {T E : Type _} (r : core.result.Result T E) : Aeneas.Std.Result (Option T) :=
  match r with
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

def core.option.Option.and_then {T U F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U))
    (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => inst.call_once f x

def core.str.Str.as_bytes (s : Str) : Result (Slice U8) :=
  ok s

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

def ct.eq_32 [rt : ExtraRuntime] := rt.ct_eq_32
def hash_serial [rt : ExtraRuntime] := rt.hash_serial
def platform.words_from_le_bytes_32 [rt : ExtraRuntime] := rt.words_from_le_bytes_32
def throughput.TreeHasher.bare_parent_cv [rt : ExtraRuntime] := rt.bare_parent_cv

end extra_api
