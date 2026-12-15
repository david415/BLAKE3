import Api.Funs
import Checked

/-! The extracted AArch64 16/11-lane dispatch ladder. Its callers supply
    three callbacks. Correctness of a lane can be any predicate on its
    index and value, in particular equality to a reference digest. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Dispatch

abbrev Lane (w : Usize) := Std.Array U8 w
abbrev Row (w : Usize) := Slice (Lane w)
abbrev Sme (w : Usize) (S : Type) := FnMutWithRow w S (Row w × Usize) Bool
abbrev Neon (w : Usize) (N : Type) := FnMutWithRow w N (Row w × Usize × Usize) Unit
abbrev Pad (w : Usize) (P : Type) := FnMutWithRow w P (Row w) Unit

variable {w : Usize} {S N P : Type}

def Prefix (good : Nat → Lane w → Prop) (row : Row w) (count : Nat) :=
  ∀ i : Nat, i < count → ∃ y, row.val[i]? = some y ∧ good i y

def Returns {α : Type} (r : Result α) (post : α → Prop) : Prop :=
  ∃ x, r = ok x ∧ post x

private theorem through {α β : Type} {x : Result α} {f : α → Result β} {post : β → Prop}
    (pre : α → Prop) (first : Returns x pre) (rest : ∀ a, pre a → Returns (f a) post) :
    Returns (Std.bind x f) post := by
  obtain ⟨a,rfl,ha⟩ := first
  rw [bind_ok]; exact rest a ha

/-- Sufficient callback laws. A declined SME2 attempt owes length only.
    NEON can be called again with its updated state, on an overlapping range.
    The caller must establish each callback's nonempty, in-bounds extent. -/
structure Laws (good : Nat → Lane w → Prop) (total : Nat) (threshold : Usize)
    (arch : platform.Platform) (sme : Sme w S) (neon : Neon w N) (pad : Pad w P) (s : S) (p : P) (valid : N → Prop) : Prop where
  wide : arch = platform.Platform.SME2 → ∀ (row : Row w) (q : Usize), row.val.length = total →
    0 < q.val → 16 * q.val ≤ total →
    Returns (sme.call_mut s (row,q)) (fun r =>
      r.2.2.val.length = total ∧ (r.1 = true → Prefix good r.2.2 (16 * q.val)))
  groups : ∀ (state : N) (row : Row w) (start q : Usize), valid state → row.val.length = total →
    0 < q.val → start.val + 11 * q.val ≤ total → Prefix good row start.val →
    Returns (neon.call_mut state (row,start,q)) (fun r =>
      valid r.2.1 ∧ r.2.2.val.length = total ∧ Prefix good r.2.2 (start.val + 11 * q.val))
  padded : ∀ row : Row w, row.val.length = total → threshold.val ≤ total → total < 11 →
    Returns (pad.call_mut p row) (fun r => r.2.2.val.length = total ∧ Prefix good r.2.2 total)

/-- A concrete model for arbitrary reference bytes. It can accept or decline
    SME2, and may fill more lanes than promised. This witnesses consistency,
    not that a native callback supplies the reference bytes. -/
theorem realized (ref : Row w) (threshold : Usize) (arch : platform.Platform) (accept : Bool) :
    let sme : Sme w Unit := ⟨fun _ a => ok (accept, (), if accept then ref else a.1)⟩
    let neon : Neon w Unit := ⟨fun _ _ => ok ((), (), ref)⟩
    let pad : Pad w Unit := ⟨fun _ _ => ok ((), (), ref)⟩
    Laws (fun i y => ref.val[i]? = some y) ref.val.length threshold arch
      sme neon pad () () (fun _ => True) := by
  have pref (k : Nat) (hk : k ≤ ref.val.length) :
      Prefix (fun i y => ref.val[i]? = some y) ref k := by
    intro i hi
    have h := List.getElem?_eq_getElem (lt_of_lt_of_le hi hk)
    exact ⟨_,h,h⟩
  constructor
  · intro _ row q len _ fits
    cases accept
    · exact ⟨(false,(),row),rfl,len,fun h => by cases h⟩
    · exact ⟨(true,(),ref),rfl,rfl,fun _ => pref _ fits⟩
  · intro _ _ _ _ _ _ _ fits _
    exact ⟨((),(),ref),rfl,trivial,rfl,pref _ fits⟩
  · intro _ _ _ _
    exact ⟨((),(),ref),rfl,rfl,pref _ (le_refl _)⟩

private theorem add (a b : Usize) (bound : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a + b = ok c ∧ Usize.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  obtain ⟨c,h,e⟩ := succeeds (UScalar.add_spec (x := a) (y := b) bound)
  refine ⟨c,⟨h,?_,rfl⟩,e⟩
  apply UScalar.eq_of_val_eq
  change (UScalar.wrapping_add a b).val = c.val
  rw [UScalar.wrapping_add_val_eq, ← e, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

private theorem sub (a b : Usize) (bound : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Usize.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c,h,e,_⟩ := succeeds (UScalar.sub_spec (x := a) (y := b) bound)
  exact ⟨c,⟨h,wrapSub a b c bound e,rfl⟩,e⟩

private theorem mul (a b : Usize) (bound : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a * b = ok c ∧ Usize.wrapping_mul a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val * b.val := by
  obtain ⟨c,h,e⟩ := succeeds (UScalar.mul_spec (x := a) (y := b) bound)
  refine ⟨c,⟨h,?_,rfl⟩,e⟩
  apply UScalar.eq_of_val_eq
  change (UScalar.wrapping_mul a b).val = c.val
  rw [UScalar.wrapping_mul_val_eq, ← e, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

private theorem noLanes (good : Nat → Lane w → Prop) (row : Row w) : Prefix good row 0 :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

/-- If padding starts at `threshold`, fewer than `threshold` lanes remain.
    A callback may be used only with an in-bounds range, even on a retry. -/
theorem coverage (good : Nat → Lane w → Prop) (row : Row w) (platform : platform.Platform)
    (threshold : Usize) (positive : 0 < threshold.val) (sme : Sme w S) (neon : Neon w N)
    (pad : Pad w P) (s : S) (n : N) (p : P) (valid : N → Prop) (init : valid n)
    (laws : Laws good row.val.length threshold platform sme neon pad s p valid) :
    Returns (ffi_packed.run_packed_aarch64 sme neon pad row platform threshold s n p) (fun r =>
      r.2.val.length = row.val.length ∧ r.1.val ≤ row.val.length ∧
      row.val.length - r.1.val < threshold.val ∧ Prefix good r.2 r.1.val) := by
  have bound : row.val.length ≤ UScalar.max .Usize := by
    have h := row.property; rw [Usize.max, Usize.numBits] at h; rw [UScalar.max]; exact h
  unfold ffi_packed.run_packed_aarch64
  refine through (fun b => b = true → platform = actual_api.platform.Platform.SME2) ?_ ?_
  · cases platform
    · exact ⟨false,rfl,fun h => by cases h⟩
    · exact ⟨true,rfl,fun _ => rfl⟩
  intro enabled ready
  refine through (fun r : Row w × Usize => r.1.val.length = row.val.length ∧
    r.2.val ≤ row.val.length ∧ (r.2.val = 0 ∨ 16 ≤ r.2.val) ∧ Prefix good r.1 r.2.val) ?_ ?_
  · cases enabled
    · exact ⟨(row,0#usize),rfl,rfl,Nat.zero_le _,Or.inl rfl,noLanes good row⟩
    · obtain ⟨q,hq,qv⟩ := UScalar.div_spec row.len (y := 16#usize) (by decide)
      change q.val = row.val.length / 16 at qv
      simp only [↓reduceIte,hq,bind_ok]
      split
      · rename_i more
        have pos : 0 < q.val := (UScalar.lt_equiv ..).mp more
        obtain ⟨⟨b,state,z⟩,run,len,pref⟩ := laws.wide (ready rfl) row q rfl pos (by omega)
        simp only [run,uncurry_apply_pair,bind_ok]
        cases b
        · exact ⟨(z,0#usize),by simp only [Bool.false_eq_true,↓reduceIte,bind_ok],
            len,Nat.zero_le _,Or.inl rfl,noLanes good z⟩
        · obtain ⟨size,mulOk,sz⟩ := mul q 16#usize (by rw [lit]; omega)
          rw [lit] at sz
          obtain ⟨k,addOk,kv⟩ := add 0#usize size (by rw [lit]; omega)
          rw [lit] at kv
          refine ⟨(z,k),?_,len,by dsimp only; omega,Or.inr (by dsimp only; omega),?_⟩
          · simp only [↓reduceIte,mulOk,addOk,bind_ok]
          · rw [show k.val = 16 * q.val by omega]; exact pref rfl
      · exact ⟨(row,0#usize),rfl,rfl,Nat.zero_le _,Or.inl rfl,noLanes good row⟩
  rintro ⟨r1,d1⟩ ⟨len1,lim1,gap1,pre1⟩
  dsimp only at len1 lim1 gap1 pre1
  obtain ⟨rem1,sub1,rv1⟩ := sub row.len d1 lim1
  change rem1.val = row.val.length - d1.val at rv1
  obtain ⟨q,divq,qv⟩ := UScalar.div_spec rem1 (y := 11#usize) (by decide)
  rw [lit] at qv
  simp only [uncurry_apply_pair,sub1,divq,bind_ok]
  refine through (fun r : Row w × N × Usize => r.1.val.length = row.val.length ∧ valid r.2.1 ∧
    r.2.2.val ≤ row.val.length ∧ row.val.length - r.2.2.val < 11 ∧
    (r.2.2.val = 0 ∨ 11 ≤ r.2.2.val) ∧ Prefix good r.1 r.2.2.val) ?_ ?_
  · split
    · rename_i more
      have pos : 0 < q.val := (UScalar.lt_equiv ..).mp more
      obtain ⟨⟨_,n2,r2⟩,run,inv,len,pref⟩ := laws.groups n r1 d1 q init len1 pos (by omega) pre1
      obtain ⟨size,mulOk,sz⟩ := mul q 11#usize (by rw [lit]; omega)
      rw [lit] at sz
      obtain ⟨k,addOk,kv⟩ := add d1 size (by omega)
      refine ⟨(r2,n2,k),?_,len,inv,by dsimp only; omega,by dsimp only; omega,
        Or.inr (by dsimp only; omega),?_⟩
      · simp only [run,uncurry_apply_pair,bind_ok,mulOk,addOk]
      · rw [show k.val = d1.val + 11 * q.val by omega]; exact pref
    · rename_i small
      have zero : q.val = 0 := by
        have : ¬ (0 < q.val) := fun h => small ((UScalar.lt_equiv ..).mpr h)
        omega
      exact ⟨(r1,n,d1),rfl,len1,init,lim1,by dsimp only; omega,by dsimp only; omega,pre1⟩
  rintro ⟨r2,n2,d2⟩ ⟨len2,inv,lim2,small,gap2,pre2⟩
  dsimp only at len2 inv lim2 small gap2 pre2
  obtain ⟨rem2,sub2,rv2⟩ := sub row.len d2 lim2
  change rem2.val = row.val.length - d2.val at rv2
  simp only [uncurry_apply_pair,sub2,bind_ok]
  split
  · rename_i enough
    have ge : threshold.val ≤ rem2.val := (UScalar.le_equiv ..).mp enough
    refine through (fun z : Row w => z.val.length = row.val.length ∧ Prefix good z row.val.length) ?_ ?_
    · split
      · rename_i started
        have pos : 0 < d2.val := (UScalar.lt_equiv ..).mp started
        obtain ⟨start,subOk,sv⟩ := sub row.len 11#usize (by change 11 ≤ row.val.length; omega)
        change start.val = row.val.length - 11 at sv
        have kept : Prefix good r2 start.val := fun i hi => pre2 i (by omega)
        obtain ⟨⟨_,_,z⟩,run,_,len,pref⟩ := laws.groups n2 r2 start 1#usize inv len2
          (by decide) (by rw [lit]; omega) kept
        simp only [Returns,subOk,bind_ok,run,uncurry_apply_pair]
        rw [lit,show start.val + 11 * 1 = row.val.length by omega] at pref
        exact ⟨z,rfl,len,pref⟩
      · rename_i noGroups
        have zero : ¬ (0 < d2.val) := fun h => noGroups ((UScalar.lt_equiv ..).mpr h)
        obtain ⟨⟨_,_,z⟩,run,len,pref⟩ := laws.padded r2 len2 (by omega) (by omega)
        exact ⟨z,by simp only [run,uncurry_apply_pair,bind_ok],len,pref⟩
    · rintro z ⟨len,pref⟩
      obtain ⟨k,addOk,kv⟩ := add d2 rem2 (by omega)
      refine ⟨(k,z),?_,len,by dsimp only; omega,by dsimp only; omega,?_⟩
      · simp only [addOk,bind_ok]
      · rw [show k.val = row.val.length by omega]; exact pref
  · rename_i short
    have lt : ¬ threshold.val ≤ rem2.val := mt (UScalar.le_equiv ..).mpr short
    exact ⟨(d2,r2),rfl,len2,lim2,by dsimp only; omega,pre2⟩

end Dispatch
