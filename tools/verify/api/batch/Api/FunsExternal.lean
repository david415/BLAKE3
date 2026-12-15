module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace batch_api

/-- UTF-8 byte-slice conversion for string literals inside `batch_api`, avoiding `by decide`
    string-literal reduction proofs in Lean 4.36 `leanchecker --from-export`. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

/-- Exact Rust `usize::checked_next_multiple_of` semantics. -/
def core.num.Usize.checked_next_multiple_of (self rhs : Usize) : Result (Option Usize) :=
  if rhs.val = 0 then ok none
  else
    let r := self.val % rhs.val
    let add := if r = 0 then 0 else rhs.val - r
    if h : self.val + add ≤ UScalar.max .Usize then
      ok (some (UScalar.ofNatCore (self.val + add) (by
        have := Nat.two_pow_pos UScalarTy.Usize.numBits; rw [UScalar.max] at h; omega)))
    else ok none

/-- Exact Rust `RangeInclusive::contains` semantics. -/
def core.ops.range.RangeInclusive.contains
    {Idx : Type _} {U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx)
    (le1 : core.cmp.PartialOrd Idx U)
    (le2 : core.cmp.PartialOrd U Idx)
    (r : core.ops.range.RangeInclusive Idx) (item : U) : Result Bool := do
  if r.exhausted then ok false
  else
    let a ← le1.le r.start item
    if a then le2.le item r.«end» else ok false

/-- Exact Rust `PartialEq` for `Option<T>`. -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
    {T : Type _} (peq : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => ok true
  | some a, some b => peq.eq a b
  | _, _ => ok false

/-- Structural `Iterator::all` over a remaining list of elements for `slice::Iter`. -/
def sliceIterAllLoop {T F : Type _}
    (fnMut : core.ops.function.FnMut F T Bool)
    (s : Slice T) (idx : Nat) (f : F) : List T → Result (Bool × core.slice.iter.Iter T)
  | [] => ok (true, { slice := s, i := idx })
  | x :: xs => do
    let (b, f') ← fnMut.call_mut f x
    if b then sliceIterAllLoop fnMut s (idx + 1) f' xs
    else ok (false, { slice := s, i := idx + 1 })

/-- Exact Rust `slice::Iter::all` semantics. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    {T F : Type _}
    (fnMut : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) :=
  sliceIterAllLoop fnMut it.slice it.i f (it.slice.val.drop it.i)

/-- Exact Rust `Iterator::all` default method semantics via monadic `partial_fixpoint`. -/
def core.iter.traits.iterator.Iterator.all.default
    {Self F Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (fnMut : core.ops.function.FnMut F Clause0_Item Bool)
    (it : Self) (f : F) : Result (Bool × Self) := do
  let (opt, it') ← IteratorInst.next it
  match opt with
  | none => ok (true, it')
  | some x =>
    let (b, f') ← fnMut.call_mut f x
    if b then core.iter.traits.iterator.Iterator.all.default IteratorInst fnMut it' f'
    else ok (false, it')
partial_fixpoint

def core.fmt.num.imp.DisplayUsize.fmt (_ : Usize) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.ops.range.Range.Insts.CoreFmtDebug.fmt
    {Idx : Type _} (_ : core.fmt.Debug Idx)
    (_ : core.ops.range.Range Idx) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.option.Option.Insts.CoreFmtDebug.fmt
    {T : Type _} (_ : core.fmt.Debug T)
    (_ : Option T) (f : core.fmt.Formatter) :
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

def core.fmt.Arguments.from_str (_ : Str) : Result core.fmt.Arguments := ok dummyFmtArgs

end batch_api
