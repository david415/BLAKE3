import Bytes

/-! The other direction: loading all 8 little-endian words of a key. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api
namespace OneBlock.KeyLoad
abbrev Pair := core.iter.adapters.zip.Zip (core.slice.iter.IterMut U32) (core.slice.iter.Iter Four)

def split (p : Key) : S Four := Chunks.full 4#usize p.to_slice

theorem eight (p : Key) : (split p).val.length = 8 := by simp [split,Chunks.full]

def cv (p : Key) : CV := .from ((split p).val.map core.num.U32.from_le_bytes)
  (by rw [List.length_map,eight]; rfl)

private def it (s : S U32) (p : Key) (k : Nat) : Pair := ⟨⟨s,k⟩,⟨split p,k⟩⟩
private def store (k : Nat) (x : U32) (e : Pair) : Pair :=
  { e with fst := { e.fst with slice := e.fst.slice.setAtNat k x } }

private theorem body (s : S U32) (p : Key) (l : s.val.length = 8) (k : Nat) (h : k < 8) (back : Pair → Pair) :
    platform.words_from_le_bytes_32_loop.body (it s p k) back =
      ok (cont (it s p (k+1),fun e => back (store k (elt (cv p) ⟨k,h⟩) e))) := by
  have h0 : k < s.len.val := by simp [l,h]
  have h1 : k < (split p).len.val := by simp [eight,h]
  simp only [platform.words_from_le_bytes_32_loop.body,it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,core.slice.iter.IteratorSliceIter.next,h0,h1,↓reduceDIte,
    uncurry_apply_pair,bind_ok,Std.lift,Option.map_some,store,elt,cv,Std.Array.from_val,List.getElem_map]
  rfl

private theorem last (s : S U32) (p : Key) (l : s.val.length = 8) (back : Pair → Pair) :
    platform.words_from_le_bytes_32_loop.body (it s p 8) back = ok (done (back (it s p 8))) := by
  have h0 : ¬ 8 < s.len.val := by simp [l]
  simp only [platform.words_from_le_bytes_32_loop.body,it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,h0,↓reduceDIte,uncurry_apply_pair,bind_ok]

/-- Both sides advance exactly eight times. The pending writebacks fill
    the suffix starting at k, even when the original slice is all zeroes. -/
private theorem completed (s : S U32) (p : Key) (l : s.val.length = 8) (rem k : Nat) (h : k+rem = 8)
    (back : Pair → Pair) :
    ∃ e, platform.words_from_le_bytes_32_loop (it s p k) back = ok (back e) ∧
      e.fst.slice.val.length = 8 ∧ ∀ i : Fin 8, k ≤ i.val → e.fst.slice.val[i.val]? = some (elt (cv p) i) := by
  induction rem generalizing k back with
  | zero =>
    have : k = 8 := by omega
    subst k
    refine ⟨it s p 8,?_,l,by intro i;omega⟩
    unfold platform.words_from_le_bytes_32_loop
    rw [loop.eq_1]; simp only [last _ _ l,bind_ok]
  | succ rem ih =>
    let x := elt (cv p) ⟨k,by change k < 8;omega⟩
    obtain ⟨e,he,le,post⟩ := ih (k+1) (by omega) (fun e => back (store k x e))
    refine ⟨store k x e,?_,?_,?_⟩
    · unfold platform.words_from_le_bytes_32_loop
      rw [loop.eq_1]; simp only [body s p l k (by omega),bind_ok]; exact he
    · simp [store,Slice.setAtNat,le]
    · intro i hi
      by_cases eq : k = i.val
      · subst k; simp [store,Slice.setAtNat,le,x,i.isLt]
      · simpa [store,Slice.setAtNat,List.getElem?_set,eq,Ne.symm eq] using post i (by omega)

theorem load (p : Key) : platform.words_from_le_bytes_32 p = ok (cv p) := by
  let init := Std.Array.repeat 8#usize 0#u32
  have read : core.slice.Slice.as_chunks 4#usize p.to_slice = ok (split p,Chunks.tail 4#usize p.to_slice) := by
    simp [core.slice.Slice.as_chunks,split]
  obtain ⟨e,he,l,post⟩ := completed init.to_slice p (by simp [init]) 8 0 rfl id
  have hw : init.from_slice e.fst.slice = cv p := by
    apply Std.Array.ext
    rw [Std.Array.from_slice_val _ _ l]
    apply List.ext_getElem (by simp [l])
    intro i hi _
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (post ⟨i,by omega⟩ (Nat.zero_le _)))
  change platform.words_from_le_bytes_32_loop ⟨⟨init.to_slice,0⟩,⟨split p,0⟩⟩ (fun z => z) = ok e at he
  simp only [platform.words_from_le_bytes_32,Std.lift,Std.Array.to_slice_mut,bind_ok,uncurry_apply_pair,
    core.slice.Slice.iter_mut,read,actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [he,bind_ok]
  exact congrArg ok hw

theorem layout (p : Key) : words (cv p) = Blake3.wordsLE (bytes p.val) 0 8 := by
  apply Vector.ext; intro i hi
  simp only [words,Vector.getElem_ofFn,elt,cv,Std.Array.from_val,List.getElem_map]
  apply decode _ p ⟨i,hi⟩
  simp only [split,Chunks.full,Slice.from_val,List.getElem_ofFn,Chunks.item,Std.Array.from_val,
    Std.Array.val_to_slice]; rfl
end OneBlock.KeyLoad
