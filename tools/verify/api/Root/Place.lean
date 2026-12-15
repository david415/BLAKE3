import Walk.Steps

/-! The public whole-subtree constructor. Its coordinates are mathematical
    integers in these statements: no wrapping in the specification. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked
namespace Top

theorem largest : core.num.U64.MAX.val = 2^64-1 := rfl

theorem chunkSize : CHUNK = ok 1024#u64 := by
  rw [CHUNK,CHUNK_LEN]; congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,lit,lit]; rfl

theorem add (x y : U64) (h : x.val+y.val < 2^64) :
    ∃ z, (x+y = ok z ∧ U64.wrapping_add x y = z) ∧ z.val = x.val+y.val := by
  obtain ⟨z,run,v⟩ := Checked.succeeds (UScalar.add_spec (x:=x) (y:=y)
    (by rw [UScalar.max,UScalarTy.U64_numBits_eq]; omega))
  refine ⟨z,⟨run,?_⟩,v⟩
  apply UScalar.eq_of_val_eq
  rw [U64.wrapping_add_val_eq,← v,UScalar.size,Nat.mod_eq_of_lt z.hBounds]

theorem shl (x : U64) (s : U32) (b : s.val < 64) (h : x.val * 2^s.val < 2^64) :
    ∃ z, (x <<< s = ok z ∧ U64.wrapping_shl x s = z) ∧ z.val = x.val * 2^s.val := by
  obtain ⟨z,run,val,bv⟩ := succeeds (UScalar.ShiftLeft_spec x s _ b rfl)
  exact ⟨z,⟨run,wrapShift x s z b bv⟩,by rw [val,Nat.shiftLeft_eq,UScalar.size,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt h]⟩

private theorem shr (x : U64) (s : U32) (b : s.val < 64) :
    ∃ z, (x >>> s = ok z ∧ U64.wrapping_shr x s = z) ∧ z.val = x.val / 2^s.val := by
  obtain ⟨z,run,val,bv⟩ := succeeds (UScalar.ShiftRight_spec x s b)
  refine ⟨z,⟨run,?_⟩,by rw [val,Nat.shiftRight_eq_div_pow]⟩
  apply UScalar.eq_of_val_eq
  change (U64.bv _).toNat = z.bv.toNat
  rw [U64.wrapping_shr_bv_eq,Nat.mod_eq_of_lt b,bv]; rfl

private theorem shift : LEVEL_SHIFT.val = 56 := by rw [LEVEL_SHIFT,lit]

private theorem mask : ∃ v, INDEX_MASK = ok v ∧ v.val = 2^56-1 := by
  obtain ⟨z,⟨run,_⟩,v⟩ := shl 1#u64 LEVEL_SHIFT (by rw [shift]; decide) (by rw [lit,shift]; decide)
  rw [lit,Nat.one_mul,shift] at v
  obtain ⟨m,r,e,_⟩ := succeeds (UScalar.sub_spec (x:=z) (y:=1#u64) (by rw [lit]; omega))
  exact ⟨m,by rw [INDEX_MASK,run,bind_ok]; exact r,by rw [e,v,lit]⟩

/-- Round trip for any valid coordinates, not just the leftmost CV.
    Bits 56 and above encode level+1: zero-filled storage is never set. -/
private theorem readPlace (c : Cv) (l : U32) (i : U64) (height : l.val ≤ 53)
    (index : i.val < 2^56) (encoded : c.place.val = 2^56*(l.val+1) + i.val) :
    c.level = ok l ∧ c.index = ok i := by
  have nz : (c.place != UNSET) = true := by
    have neq : c.place ≠ UNSET := by rw [ne_eq,UScalar.eq_equiv,UNSET,lit]; omega
    simp [neq]
  have start : c.set = ok c.place := by simp only [Cv.set,nz,massert,↓reduceIte,bind_ok]
  obtain ⟨v,ls,vv⟩ := shr c.place LEVEL_SHIFT (by rw [shift]; decide)
  rw [encoded,shift,Nat.mul_add_div (by decide),Nat.div_eq_of_lt index,Nat.add_zero] at vv
  have cv : (UScalar.cast .U32 v).val = l.val + 1 := by
    rw [UScalar.cast_val_eq,vv,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k,minus,vk,hs⟩ := succeeds
    (UScalar.sub_spec (x:=UScalar.cast .U32 v) (y:=1#u32) (by rw [lit]; omega))
  have sub : _ ∧ U32.wrapping_sub (UScalar.cast .U32 v) 1#u32 = k :=
    ⟨minus,wrapSub _ _ _ hs vk⟩
  have kl : k = l := UScalar.eq_of_val_eq (by rw [vk,cv,lit]; omega)
  obtain ⟨m,run,mv⟩ := mask
  constructor
  · simp only [Cv.level,start,ls,Std.lift,bind_ok,sub]; rw [kl]
  · rw [Cv.index,start,bind_ok,run,bind_ok]
    apply congrArg ok; apply UScalar.eq_of_val_eq
    rw [UScalar.val_and,mv,Nat.and_two_pow_sub_one_eq_mod,encoded,Nat.mul_add_mod,Nat.mod_eq_of_lt index]

private theorem limit (l : U32) (height : l.val ≤ 53) :
    ∃ a b, (l + 10#u32 = ok a ∧ U32.wrapping_add l 10#u32 = a) ∧
      (core.num.U64.MAX >>> a = ok b ∧ U64.wrapping_shr core.num.U64.MAX a = b) ∧
      b.val = (2^64-1) / 2^(l.val+10) := by
  obtain ⟨a,plus,av⟩ := Checked.succeeds (UScalar.add_spec (x:=l) (y:=10#u32)
    (by rw [UScalar.max,lit,UScalarTy.U32_numBits_eq]; omega))
  rw [lit] at av
  obtain ⟨b,bound,cap⟩ := shr core.num.U64.MAX a (by omega)
  refine ⟨a,b,⟨plus,UScalar.eq_of_val_eq ?_⟩,bound,by rw [cap,av,largest]⟩
  rw [U32.wrapping_add_val_eq,lit,← av,UScalar.size,Nat.mod_eq_of_lt a.hBounds]

private theorem fits (l : U32) (i maxIdx : U64) (cap : maxIdx.val = (2^64-1) / 2^(l.val+10)) :
    i < maxIdx ↔ (i.val+1)*2^(l.val+10) < 2^64 := by
  rw [UScalar.lt_equiv,cap,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  omega

set_option maxHeartbeats 650000 in
theorem place (l : U32) (i : U64) (v : Walk.Digest) (height : l.val ≤ 53)
    (endByte : (i.val+1)*2^(l.val+10) < 2^64) :
    ∃ c, Cv.at l i v = ok c ∧ c.value = v ∧ c.level = ok l ∧ c.index = ok i := by
  have h : l ≤ MAX_LEVEL := (UScalar.le_equiv ..).mpr (by rw [MAX_LEVEL,lit]; exact height)
  have small : i.val < 2^56 := by
    have low := Nat.mul_le_mul_left (i.val+1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ l.val+10))
    omega
  obtain ⟨a,maxIdx,both,bound,cap⟩ := limit l height
  have hi := (fits l i maxIdx cap).mpr endByte
  have lv : (UScalar.cast .U64 l).val = l.val := by
    rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨b,inc,bv⟩ := add (UScalar.cast .U64 l) 1#u64 (by rw [lit]; omega)
  rw [lv,lit] at bv
  obtain ⟨p,high,pv⟩ := shl b LEVEL_SHIFT (by rw [shift]; decide) (by rw [shift]; omega)
  rw [shift,bv,Nat.mul_comm] at pv
  obtain ⟨q,combine,qv⟩ := add p i (by omega)
  rw [pv] at qv
  refine ⟨⟨v,q⟩,?_,rfl,readPlace _ l i height small qv⟩
  simp only [Cv.at,throughput.place,h,massert,↓reduceIte,bind_ok,Std.lift,both,bound,hi,inc,high,combine]

-- Dev binds a checked operation; release lifts a wrapping one.
theorem lifted {α : Type} {op : Result α} {wrapped z : α} (h : op = ok z ∧ wrapped = z) :
    op = ok z ∧ Std.lift wrapped = ok z := ⟨h.1,by rw [h.2]; rfl⟩

/-- The checks in Cv::at also reject *all* invalid whole coordinates. -/
theorem invalid (l : U32) (i : U64) (v : Walk.Digest)
    (h : 53 < l.val ∨ 2^64 ≤ (i.val+1)*2^(l.val+10)) : Cv.at l i v = fail .assertionFailure := by
  by_cases okLevel : l ≤ MAX_LEVEL
  · have height := (UScalar.le_equiv ..).mp okLevel
    rw [MAX_LEVEL,lit] at height
    obtain ⟨a,maxIdx,both,bound,cap⟩ := limit l height
    have bad : ¬ i < maxIdx := mt (fits l i maxIdx cap).mp (by omega)
    simp only [Cv.at,throughput.place,okLevel,massert,↓reduceIte,bind_ok,
      lifted both,lifted bound,bad,bind_fail]
  · simp only [Cv.at,throughput.place,okLevel,massert,↓reduceIte,bind_fail]
end Top
