module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace hasher_api

/-- Abstract runtime boundary for opaque platform kernels, `CvStack` storage primitives,
    `Stage::len`, `Hasher::assert_not_poisoned`, and `hash_serial_cold`. -/
class HasherRuntime where
  hash_serial_cold : Slice U8 → Std.Array U32 8#usize → U8 → Result Hash
  cv_stack_push : hasher.CvStack → Std.Array U8 32#usize → Result hasher.CvStack
  cv_stack_merge : ∀ {H : Type _}, hasher.Hooks H → hasher.CvStack → hasher.Kernels H → Usize → Result hasher.CvStack
  compress_in_place :
    platform.Platform → Std.Array U32 8#usize → Std.Array U8 64#usize → U8 → U64 → U8 → Result (Std.Array U32 8#usize)
  compress_blocks :
    platform.Platform → Std.Array U32 8#usize → Slice U8 → Usize → U64 → U8 → U8 → Result (Std.Array U32 8#usize)
  stage_len : incremental.stage.Stage → Result Usize
  assert_not_poisoned : incremental.Hasher → Result Unit

/-- UTF-8 byte-slice conversion for string literals inside `hasher_api`, avoiding `by decide`
    string-literal reduction proofs in Lean 4.36 `leanchecker --from-export`. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

def U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .U8 x

def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U8 x

def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .panic

def Usize.Insts.CoreFmtDisplay.fmt (_ : Usize) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def U64.Insts.CoreFmtDisplay.fmt (_ : U64) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.fmt.rt.Argument.new_display {T : Type _} (_ : core.fmt.Display T) (_ : T) :
    Result core.fmt.rt.Argument := ok ()

def core.fmt.Arguments.new {n m : Usize}
    (_ : Std.Array U8 n) (_ : Std.Array core.fmt.rt.Argument m) :
    Result core.fmt.Arguments := ok ()

def core.num.U64.count_ones (x : U64) : Result U32 :=
  ok (UScalar.ofNatCore ((List.range 64).countP fun i => x.bv.getLsbD i) (by
    have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
    rw [List.length_range] at h
    rw [UScalarTy.U32_numBits_eq]
    omega))

def core.slice.Slice.chunks_exact_mut {T : Type _} (s : Slice T) (w : Usize) :
    Result (core.slice.iter.ChunksExactMut T × (core.slice.iter.ChunksExactMut T → Slice T)) :=
  if w.val = 0 then fail .panic else ok (⟨s, w.val, 0⟩, fun it => it.buf)

namespace Chunks
def view {T : Type _} (s : Slice T) (i w : Nat) : Slice T :=
  .from ((s.val.drop i).take w) (by
    rw [List.length_take, List.length_drop]
    exact le_trans (Nat.min_le_right ..) (le_trans (Nat.sub_le ..) s.property))
end Chunks

def core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
    {T : Type _} (it : core.slice.iter.ChunksExactMut T) :
    Result (Option (Slice T) × core.slice.iter.ChunksExactMut T ×
      (core.slice.iter.ChunksExactMut T → Option (Slice T) → core.slice.iter.ChunksExactMut T)) :=
  if it.offset + it.width ≤ it.buf.val.length then
    let back (rest : core.slice.iter.ChunksExactMut T) (value : Option (Slice T)) :=
      match value with
      | none => rest
      | some chunk => { rest with buf := rest.buf.setSlice! it.offset chunk.val }
    ok (some (Chunks.view it.buf it.offset it.width), { it with offset := it.offset + it.width }, back)
  else ok (none, it, fun rest _ => rest)

namespace core.iter
open Aeneas.Std.core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))

@[trait_default] def traits.iterator.Iterator.zip.trait_default {I T J U X : Type _}
    (_ : traits.iterator.Iterator I T) (d : Aeneas.Std.core.iter.traits.collect.IntoIterator X U J)
    (it : I) (s : X) : Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → I)) := do
  let jt ← d.into_iter s
  ok (⟨it, jt⟩, fun z => z.fst)

def adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next {I T J U : Type _}
    (l : traits.iterator.Iterator I T) (r : Aeneas.Std.core.iter.traits.iterator.Iterator J U)
    (s : adapters.zip.Zip I J) : Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J)) := do
  let (a, i, f) ← l.next s.fst
  let back := fun (z : adapters.zip.Zip I J) (v : Option (T × U)) =>
    { z with fst := f z.fst (v.map Prod.fst) }
  match a with
  | none => ok (none, ⟨i, s.snd⟩, back)
  | some x =>
    let (b, j) ← r.next s.snd
    match b with
    | none => ok (none, ⟨i, j⟩, back)
    | some y => ok (some (x, y), ⟨i, j⟩, back)
end core.iter

def hash_serial_cold [rt : HasherRuntime] := rt.hash_serial_cold
def hasher.CvStack.push [rt : HasherRuntime] := rt.cv_stack_push
def hasher.CvStack.merge [rt : HasherRuntime] {H : Type _} (h : hasher.Hooks H) := rt.cv_stack_merge h
def platform.Platform.compress_in_place [rt : HasherRuntime] := rt.compress_in_place
def platform.Platform.compress_blocks [rt : HasherRuntime] := rt.compress_blocks
def incremental.stage.Stage.len [rt : HasherRuntime] := rt.stage_len
def incremental.Hasher.assert_not_poisoned [rt : HasherRuntime] := rt.assert_not_poisoned

end hasher_api
