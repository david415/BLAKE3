import Bytes

/-! `out.chunks_exact_mut(4).zip(cv.iter())` in the actual Rust helper.
    Prove each borrowed chunk has length four, the writebacks cover the
    output in order, and the shorter (16-byte) output stops the zip early. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api Checked
namespace OneBlock.Encode
abbrev Pair := core.iter.adapters.zip.Zip (core.slice.iter.ChunksExactMut U8) (core.slice.iter.Iter U32)

private def it (out : S U8) (cv : CV) (k : Nat) : Pair := ⟨⟨out,4,4*k⟩,⟨cv.to_slice,k⟩⟩
private def put (k : Nat) (w : U32) (z : Pair) : Pair :=
  { z with fst := { z.fst with buf := z.fst.buf.setSlice! (4*k) (core.num.U32.to_le_bytes w).val } }

private theorem step (out : S U8) (cv : CV) (k : Nat) (hk : k < cv.val.length)
    (space : 4*k+4 ≤ out.val.length) (back : Pair → Pair) :
    ffi_packed.cv_prefix_loop.body (it out cv k) back =
      ok (cont (it out cv (k+1),fun z => back (put k cv.val[k] z))) := by
  have hi : k < cv.to_slice.len.val := by simpa using hk
  have cp := copy (Chunks.view out (4*k) 4) (core.num.U32.to_le_bytes (cv.to_slice[k]'hi)).to_slice
    (by simp [Chunks.view]; omega)
  simp only [ffi_packed.cv_prefix_loop.body,it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    space,↓reduceIte,core.slice.iter.IteratorSliceIter.next,hi,↓reduceDIte,bind_ok,
    uncurry_apply_pair,Std.lift,Option.map_some]
  erw [cp,bind_ok,Slice.getElem_Nat_eq cv.to_slice k hi]
  simp only [put,Nat.mul_succ,Std.Array.val_to_slice]

private theorem last (out : S U8) (cv : CV) (k : Nat) (h : out.val.length = 4*k) (back : Pair → Pair) :
    ffi_packed.cv_prefix_loop.body (it out cv k) back = ok (done (back (it out cv k))) := by
  have no : ¬ 4*k+4 ≤ out.val.length := by omega
  simp only [ffi_packed.cv_prefix_loop.body,it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    no,↓reduceIte,bind_ok,uncurry_apply_pair]

private theorem write (s : S U8) (i : Nat) (x : Four) (h : i+4 ≤ s.val.length) :
    (s.setSlice! i x.val).val.drop i = x.val ++ s.val.drop (i+4) := by
  rw [Slice.setSlice!_val,List.setSlice!,x.property,lit,Nat.min_eq_left (by omega),
      List.take_of_length_le (show x.val.length ≤ 4 by simp),List.append_assoc,
      List.drop_left' (by rw [List.length_take]; omega)]

/-- At step k, the remaining loans write exactly the suffix starting at
    byte 4*k. All earlier loans (back) retain their own slots. -/
private theorem loopFrom (out : S U8) (cv : CV) (cnt : Nat) (len : out.val.length = 4*cnt)
    (limit : cnt ≤ 8) (r k : Nat) (h : k+r = cnt) (back : Pair → Pair) :
    ∃ z, ffi_packed.cv_prefix_loop (it out cv k) back = ok (back z) ∧
      z.fst.buf.val.length = 4*cnt ∧ (z.fst.buf.val.drop (4*k)).map byte =
        (((cv.val.drop k).take r).map as32).flatMap octets := by
  induction r generalizing k back with
  | zero =>
    have : k = cnt := by omega
    subst k
    refine ⟨it out cv cnt,?_,len,?_⟩
    · unfold ffi_packed.cv_prefix_loop
      rw [loop.eq_1]; simp only [last _ _ _ len,bind_ok]
    · simp [it,List.drop_eq_nil_of_le (Nat.le_of_eq len)]
  | succ r ih =>
    have hk : k < cv.val.length := by simp; omega
    obtain ⟨z,run,l,post⟩ := ih (k+1) (by omega) (fun e => back (put k cv.val[k] e))
    refine ⟨put k cv.val[k] z,?_,?_,?_⟩
    · unfold ffi_packed.cv_prefix_loop
      rw [loop.eq_1]; simp only [step out cv k hk (by omega),bind_ok]; exact run
    · simp [put,l]
    · rw [Nat.mul_succ] at post
      simp only [put,write z.fst.buf (4*k) (core.num.U32.to_le_bytes cv.val[k]) (by omega),
        List.map_append,encode,post,
        List.drop_eq_getElem_cons hk,List.take_succ_cons,List.map_cons,List.flatMap_cons]

/-- The const assertion now sits next to the operation it guards. Rust
    rejects these instantiations; the extraction models an assertion. -/
theorem invalid_width (cv : CV) (n : Usize) (a : n ≠ 16#usize) (b : n ≠ 32#usize) :
    ffi_packed.cv_prefix n cv = fail .assertionFailure := by
  simp [ffi_packed.cv_prefix,massert,a,b]

theorem output (cv : CV) (n : Usize) (shape : n = 16#usize ∨ n = 32#usize) :
    ∃ o, ffi_packed.cv_prefix n cv = ok o ∧
      o.val.map byte = (Blake3.bytesLE (words cv).toList).data.toList.take n.val := by
  have width : ((n = 16#usize) || (n = 32#usize)) = true := by simp [shape]
  let cnt := n.val / 4
  let init := Std.Array.repeat n 0#u8
  have hw : n.val = 4*cnt := by rcases shape with rfl|rfl <;> rfl
  have lim : cnt ≤ 8 := by rcases shape with rfl|rfl <;> decide
  obtain ⟨z,run,l,post⟩ := loopFrom init.to_slice cv cnt (by simpa using hw) lim cnt 0 (by omega) id
  refine ⟨init.from_slice z.fst.buf, ?_, ?_⟩
  · change ffi_packed.cv_prefix_loop ⟨⟨init.to_slice,4,0⟩,⟨cv.to_slice,0⟩⟩ (fun z => z) = ok z at run
    simp only [ffi_packed.cv_prefix,massert,width,Std.lift,Std.Array.to_slice_mut,core.slice.Slice.chunks_exact_mut,
      lit,show ¬(4:Nat) = 0 by decide,↓reduceIte,bind_ok,uncurry_apply_pair,
      actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,core.slice.Slice.iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter]
    rw [show init = Std.Array.repeat n 0#u8 from rfl] at run
    rw [run,bind_ok]
  · simp only [Nat.mul_zero,List.drop_zero] at post
    rw [Std.Array.from_slice_val _ _ (l.trans hw.symm),post,Blake3.bytesLE,List.toList_toArray,words_list]
    change _ = ((cv.val.map as32).flatMap octets).take n.val
    conv => rhs; arg 2; arg 2; arg 2; rw [← List.take_append_drop cnt cv.val]
    rw [List.map_append,List.flatMap_append,List.take_left' (by rw [encodedLength]; simp; omega)]
end OneBlock.Encode
