module
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

abbrev CV := Std.Array U32 8#usize
abbrev Block := Std.Array U8 64#usize
abbrev Key := Std.Array U8 32#usize
abbrev maxDegree : Usize := 128#usize
abbrev twiceMaxDegree : Usize := 256#usize
theorem maxDegree_le : maxDegree.val ≤ 128 := by decide
theorem twiceMaxDegree_eq : twiceMaxDegree.val = 2 * maxDegree.val := by decide

abbrev Order := core.sync.atomic.Ordering
abbrev Detected := core.sync.atomic.Atomic U16 (core.sync.atomic.private.Align2 U16)
abbrev Barrier := core.sync.atomic.Atomic U64 (core.sync.atomic.private.Align8 U64)
abbrev Exchange (T : Type) := T → T → Order → Order → Result (core.result.Result T T)

/-- Atomic and OS observations and the six-case self-test worker. No
    replacement for initialize, the startup barrier, publication or detect. -/
structure Startup where
  read : Detected → Order → Result U16
  record : Detected → Exchange U16
  enter : Barrier → Exchange U64
  finish : Barrier → U64 → Order → Result Unit
  pid : Result I32
  wait : U32 → Result I32
  checks : Result (platform.Platform × Usize)

class Runtime where
  kernel : Bool → CV → Block → U64 → U64 → Result CV
  short : (OUT : Usize) → Slice U8 → U64 → CV → U8 → Result (Std.Array U8 OUT)
  startup : Startup
  prefetch : Usize → platform.Platform → Bool → Result Unit

variable [host : Runtime]
abbrev neon_hybrid.call_in_place := host.kernel
abbrev ffi_packed.compress_one_at_le32 := host.short
abbrev prefetch_cold := host.prefetch

/- Additional conversion not yet specialized in the pinned prelude. -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U8 x

namespace Chunks

def item {T : Type u} (n : Usize) (s : Slice T) (i : Fin (s.val.length / n.val)) : Std.Array T n :=
  .from ((s.val.drop (i.val * n.val)).take n.val) (by
    have h := Nat.mul_le_mul_right n.val i.isLt
    have h' := Nat.div_mul_le_self s.val.length n.val
    rw [Nat.succ_mul] at h
    simp only [List.length_take, List.length_drop]; omega)

def full {T : Type u} (n : Usize) (s : Slice T) : Slice (Std.Array T n) :=
  .from (List.ofFn (item n s)) (by
    rw [List.length_ofFn]; exact Nat.le_trans (Nat.div_le_self ..) s.property)

def tail {T : Type u} (n : Usize) (s : Slice T) : Slice T :=
  .from (s.val.drop (s.val.length / n.val * n.val)) (by
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) s.property)
end Chunks

def core.slice.Slice.as_chunks {T : Type u} (n : Usize) (s : Slice T) :
    Result (Slice (Std.Array T n) × Slice T) :=
  if n.val = 0 then fail .panic else ok (Chunks.full n s, Chunks.tail n s)

/- Only complete chunks are yielded. The unvisited tail stays in the slice.
   Each loan writes its own range back to the slice returned by later loans.
   `Encode.lean` proves the actual writes have width 4 and fit. -/
def core.slice.Slice.chunks_exact_mut {T : Type} (s : Slice T) (w : Usize) :
    Result (core.slice.iter.ChunksExactMut T × (core.slice.iter.ChunksExactMut T → Slice T)) :=
  if w.val = 0 then fail .panic else ok (⟨s,w.val,0⟩,fun it => it.buf)

def Chunks.view {T : Type} (s : Slice T) (i w : Nat) : Slice T :=
  .from ((s.val.drop i).take w) (by
    rw [List.length_take,List.length_drop]
    exact le_trans (Nat.min_le_right ..) (le_trans (Nat.sub_le ..) s.property))

def core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
    {T : Type} (it : core.slice.iter.ChunksExactMut T) :
    Result (Option (Slice T) × core.slice.iter.ChunksExactMut T ×
      (core.slice.iter.ChunksExactMut T → Option (Slice T) → core.slice.iter.ChunksExactMut T)) :=
  if it.offset + it.width ≤ it.buf.val.length then
    let back (rest : core.slice.iter.ChunksExactMut T) (value : Option (Slice T)) :=
      match value with
      | none => rest
      | some chunk => { rest with buf := rest.buf.setSlice! it.offset chunk.val }
    ok (some (Chunks.view it.buf it.offset it.width), {it with offset := it.offset + it.width}, back)
  else ok (none,it,fun rest _ => rest)

/- Mixed zip: borrow only the left operand mutably. Both loops exhaust
   the left side first (or both together); keep its mutable writeback. -/
namespace core.iter
open Aeneas.Std.core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))

@[trait_default] def traits.iterator.Iterator.zip.trait_default {I T J U X : Type _}
    (_ : traits.iterator.Iterator I T) (d : Aeneas.Std.core.iter.traits.collect.IntoIterator X U J)
    (it : I) (s : X) : Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → I)) := do
  let jt ← d.into_iter s
  ok (⟨it,jt⟩,fun z => z.fst)

def adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next {I T J U : Type _}
    (l : traits.iterator.Iterator I T) (r : Aeneas.Std.core.iter.traits.iterator.Iterator J U)
    (s : adapters.zip.Zip I J) : Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J)) := do
  let (a,i,f) ← l.next s.fst
  let back := fun (z : adapters.zip.Zip I J) (v : Option (T × U)) =>
    { z with fst := f z.fst (v.map Prod.fst) }
  match a with
  | none => ok (none,⟨i,s.snd⟩,back)
  | some x =>
    let (b,j) ← r.next s.snd
    match b with
    | none => ok (none,⟨i,j⟩,back)
    | some y => ok (some (x,y),⟨i,j⟩,back)
end core.iter
end actual_api
