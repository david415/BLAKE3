import Walk.Contract

/-! Shared total-execution facts for the actual checked and wrapping
    operations. None is conditional on the translated code returning. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Walk

theorem small {n : Nat} (h : n < 2^32) : n < 2^UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with e|e <;> rw [UScalarTy.Usize_numBits_eq,e] <;> omega

theorem size64 (n : Usize) : n.val < 2^64 := by
  have := n.hBounds
  rcases System.Platform.numBits_eq with e|e <;> rw [UScalarTy.Usize_numBits_eq,e] at this <;> omega

theorem limit (d : Usize) (h : d.val ≤ maxDegree.val) :
    ∃ z, (d * CHUNK_LEN = ok z ∧ Usize.wrapping_mul d CHUNK_LEN = z) ∧ z.val = d.val*1024 := by
  have h128 : d.val ≤ 128 := le_trans h maxDegree_le
  obtain ⟨z,run,v⟩ := succeeds (UScalar.mul_spec (x := d) (y := CHUNK_LEN) (by
    rw [CHUNK_LEN,lit,UScalar.max]; have := small (show d.val*1024 < 2^32 by omega); omega))
  refine ⟨z, ⟨run, ?_⟩, ?_⟩
  · apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_mul_val_eq,← v,UScalar.size,Nat.mod_eq_of_lt z.hBounds]
  · rw [v,CHUNK_LEN,lit]

theorem plus (x y : Usize) (h : x.val+y.val < 2^UScalarTy.Usize.numBits) :
    ∃ z, (x + y = ok z ∧ Usize.wrapping_add x y = z) ∧ z.val = x.val+y.val := by
  obtain ⟨z,run,v⟩ := succeeds (UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max]; omega))
  refine ⟨z,⟨run,?_⟩,v⟩
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq,v,UScalar.size,Nat.mod_eq_of_lt h]

/-- A left half contains a whole number of chunks. Advance by that number,
    not a byte count, and never wrap even at the last representable chunk. -/
theorem advance (t : U64) (l : Usize) (n : Nat) (hl : l.val = 1024*n) (h : t.val+n < 2^64) :
    ∃ q z, l / CHUNK_LEN = ok q ∧
      (t + UScalar.cast .U64 q = ok z ∧ U64.wrapping_add t (UScalar.cast .U64 q) = z) ∧ z.val = t.val+n := by
  obtain ⟨q,div,e⟩ := UScalar.div_spec l (by rw [CHUNK_LEN,lit]; decide : CHUNK_LEN.val ≠ 0)
  rw [hl,CHUNK_LEN,lit,Nat.mul_div_cancel_left _ (by decide : 0 < 1024)] at e
  have fit : (UScalar.cast .U64 q).val = n := by
    rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,e,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨z,run,v⟩ := succeeds (UScalar.add_spec (x:=t) (y:=UScalar.cast .U64 q)
    (by rw [UScalar.max,UScalarTy.U64_numBits_eq,fit]; omega))
  refine ⟨q,z,div,⟨run,?_⟩,by rw [v,fit]⟩
  apply UScalar.eq_of_val_eq
  rw [U64.wrapping_add_val_eq,← v,UScalar.size,Nat.mod_eq_of_lt z.hBounds]

private theorem contains (w n : Usize) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize ⟨1#usize,w,false⟩ n = ok (decide (1 ≤ n.val ∧ n.val ≤ w.val)) := by
  by_cases pos : 1 ≤ n.val <;>
    simp [core.ops.range.RangeInclusive.contains,liftFun2,core.cmp.impls.PartialOrdUsize.le,pos]

/-- The checks the Rust code actually makes, independently of Laws. On a
    non-power-of-two input even a one-slot shortcut passes these checks.
    A correct callback must do more for the walk to return two children. -/
theorem shortcut {K : Type} {ops : tree.Kernels K} {k : K} {w m : Usize}
    {x : Input} {ahead : Usize} {t : U64} {out buf : Row}
    (degree : ops.degree k = ok w) (valid : Degree w.val) (long : w.val < count x)
    (run : ops.subtree k x ahead t out = ok (some m,buf)) :
    tree.wide ops k x ahead t out =
      if 1 ≤ m.val ∧ m.val ≤ w.val then
        if x.val.length.isPowerOfTwo ∧ m ≠ w then fail .panic else ok (m,buf)
      else fail .assertionFailure := by
  have lo := valid.lo
  obtain ⟨n,mul,v⟩ := limit w valid.hi
  have len : x.len.val = x.val.length := by simp
  by_cases short : x.len ≤ n
  · have := (UScalar.le_equiv ..).mp short
    unfold count at long
    omega
  rw [tree.wide.eq_1]
  simp only [degree,Std.lift,bind_ok,mul,short,↓reduceIte,run,uncurry_apply_pair,
    core.ops.range.RangeInclusive.new,contains,massert,decide_eq_true_eq,
    core.num.Usize.is_power_of_two,UScalar.is_power_of_two,len,core.fmt.Arguments.from_str,core.fmt.Arguments]
  split
  · simp only [bind_ok]
    split
    · rename_i whole
      by_cases mw : m = w
      · rw [ite_eq_left mw,ite_eq_right (fun h => h.2 mw)]
      · rw [ite_eq_right mw,ite_eq_left ⟨whole,mw⟩]
    · rename_i partialLen; simp only [partialLen,false_and,↓reduceIte]
  · rw [bind_fail]

abbrev RangeTo := core.slice.index.SliceIndexRangeToUsizeSlice Digest

theorem takeRow (x : Row) (k : Usize) (h : k.val ≤ x.val.length) :
    ∃ y, core.slice.index.Slice.index RangeTo x ⟨k⟩ = ok y ∧
      y.val = x.val.take k.val ∧ y.val.length = k.val := by
  obtain ⟨y,r,v,l⟩ := succeeds (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨k⟩ x h)
  exact ⟨y,r,by simpa [List.slice] using v,l⟩

def zeroes (n : Usize) := Std.Array.repeat n (Std.Array.repeat 32#usize 0#u8)

/-- Recover both halves of the actual split-at-mut loan before reading
    the parent input. Only their initialized prefixes may be consumed. -/
theorem scratch (w : Usize) (hw : w.val ≤ maxDegree.val) :
    ∃ (lo hi : Row) (back : Row × Row → Row),
      core.slice.Slice.split_at_mut (zeroes twiceMaxDegree).to_slice w = ok ((lo,hi),back) ∧
      lo.val.length = w.val ∧ hi.val.length = twiceMaxDegree.val-w.val ∧
      ∀ {xs ys : List Words} {l r : Row} {n : Usize}, Filled lo l xs → Filled hi r ys →
        xs.length = w.val → n.val = xs.length+ys.length →
        ∃ s, core.array.Array.index (core.ops.index.IndexSlice RangeTo)
          ((zeroes twiceMaxDegree).from_slice (back (l,r))) ⟨n⟩ = ok s ∧ s.val = (xs++ys).map pack := by
  let init := zeroes twiceMaxDegree
  have h2 := twiceMaxDegree_eq
  have size : init.to_slice.val.length = twiceMaxDegree.val := by rw [Std.Array.val_to_slice,init.property]
  obtain ⟨⟨⟨lo,hi⟩,back⟩,run,ll,lh,_,_,post⟩ := succeeds
    (core.slice.Slice.split_at_mut.spec init.to_slice w (show w.val ≤ init.to_slice.val.length by omega))
  change hi.val.length = init.to_slice.val.length-w.val at lh
  change lo.val.length = w.val at ll
  refine ⟨lo,hi,back,run,ll,by omega,?_⟩
  intro xs ys l r n left right full sum
  obtain ⟨join,sz⟩ := post l r (left.extent.trans ll) (right.extent.trans lh)
  have ln := left.extent.trans ll
  have rn := right.extent.trans lh
  change (back (l,r)).val.length = init.to_slice.val.length at sz
  let buf := init.from_slice (back (l,r))
  have eq : buf.val = l.val ++ r.val := by
    unfold buf
    rw [Std.Array.from_slice_val init _ (by rw [sz,size]),join]
  have cap : n.val ≤ buf.to_slice.val.length := by
    rw [Std.Array.val_to_slice,eq,List.length_append]; have := right.fits; omega
  obtain ⟨s,read,sv,_⟩ := takeRow buf.to_slice n cap
  refine ⟨s,read,?_⟩
  have pref := left.values
  rw [List.take_of_length_le (by omega)] at pref
  rw [sv,Std.Array.val_to_slice,eq,sum,List.take_add,List.take_left' (by omega),
      List.drop_left' (by omega),right.values,pref,List.map_append]
end Walk
