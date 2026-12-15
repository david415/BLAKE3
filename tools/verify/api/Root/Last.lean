import Root.Place

/-! On the right of the root the first chunk number is a power of two.
    At level 53 a full second half would not fit in u64: the maximum is
    2^63 - 1 bytes there, rather than 2^63. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked
namespace Top

theorem capacity (l : U32) (height : l.val ≤ 53) : 2^l.val ≤ 2^53 :=
  Nat.pow_le_pow_right (by decide) height

private theorem zeros (l : U32) (i : U64) (hi : i.val = 2^l.val) (pos : 0 < i.val) :
    core.num.U64.trailing_zeros i = ok l := by
  have nz : i.bv ≠ 0 := by
    intro e; change 0 < i.bv.toNat at pos; rw [e] at pos; exact Nat.lt_irrefl _ pos
  have one := BitVec.getLsbD_true_ctz_of_ne_zero nz
  change i.val.testBit i.bv.ctz.toNat = true at one
  rw [hi,Nat.testBit_two_pow,decide_eq_true_eq] at one
  unfold core.num.U64.trailing_zeros
  apply congrArg ok; apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ i.bv.ctz.toNat).toNat = _
  rw [← one,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l.hBounds]

/-- Both limiting checks for this family of starting positions. -/
theorem lastBound (l : U32) (i : U64) (height : l.val ≤ 53) (hi : i.val = 2^l.val) :
    ∃ m, last_max i = ok m ∧ m.val = min (1024*i.val) (2^64-1-1024*i.val) := by
  have pos : 0 < i.val := hi ▸ Nat.two_pow_pos _
  have nz : i ≠ 0#u64 := by rw [ne_eq,UScalar.eq_equiv,lit]; omega
  have size := capacity l height
  obtain ⟨max,div,cap⟩ := UScalar.div_spec core.num.U64.MAX (by decide : (1024#u64).val ≠ 0)
  have fits : i ≤ max := (UScalar.le_equiv ..).mpr (by rw [cap,largest,lit]; omega)
  obtain ⟨p,run,pv⟩ := Checked.succeeds
    (UScalar.mul_spec (x:=i) (y:=1024#u64) (by rw [UScalar.max,UScalarTy.U64_numBits_eq,lit]; omega))
  have mul := And.intro run (wrapMul i 1024#u64 p pv)
  rw [lit,Nat.mul_comm] at pv
  obtain ⟨r,diff,rv,b⟩ := Checked.succeeds
    (UScalar.sub_spec (x:=core.num.U64.MAX) (y:=p) (by rw [largest]; omega))
  have sub : _ ∧ U64.wrapping_sub core.num.U64.MAX p = r := ⟨diff,wrapSub _ _ _ b rv⟩
  rw [largest,pv] at rv
  obtain ⟨full,shift,fv⟩ := shl 1024#u64 l (by omega) (by rw [lit]; omega)
  simp only [last_max,chunkSize,bind_ok,div,fits,massert,↓reduceIte,lifted mul,lifted sub,nz,
    zeros l i hi pos,lifted shift]
  rw [lit,← hi] at fv
  split
  · rename_i lt; have := (UScalar.lt_equiv ..).mp lt
    exact ⟨full,rfl,by omega⟩
  · rename_i ge; have := mt (UScalar.lt_equiv ..).mpr ge
    exact ⟨r,rfl,by omega⟩

/-- At root-aligned positions `LastCv::at` accepts *exactly* the nonempty
    right lengths that fit the left and the remaining message space. -/
theorem last (l : U32) (i len : U64) (x : Walk.Digest) (height : l.val ≤ 53) (hi : i.val = 2^l.val) :
    LastCv.at i len x = if 0 < len.val ∧ len.val ≤ 1024*i.val ∧ 1024*i.val + len.val < 2^64
      then ok ⟨x,i,len⟩ else fail .assertionFailure := by
  obtain ⟨m,run,mv⟩ := lastBound l i height hi
  simp only [LastCv.at,massert,ge_iff_le,UScalar.le_equiv,lit]
  have := capacity l height
  split
  · simp only [bind_ok,run]; split
    · rw [bind_ok,ite_eq_left (by omega)]
    · rw [bind_fail,ite_eq_right (by omega)]
  · rw [bind_fail,ite_eq_right (by omega)]
end Top
