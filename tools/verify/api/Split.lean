import Api.Funs
import Checked
import Theorems

/-! The public byte split and the walk's usize adapter, with no native
    compression or initialization premise. Specification lengths are Nat. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Split

def Correct (n left : Nat) : Prop :=
  left = 1024 * Blake3.leftCount (max 1 ((n+1023)/1024)) ∧
  0 < left ∧ left < n ∧ n - left ≤ left

private theorem leading (x : U64) (h : 0 < x.val) :
    (core.num.U64.leading_zeros x).val = 63 - x.val.log2 := by
  have nz : x.bv ≠ 0 := by
    intro z; change 0 < x.bv.toNat at h; rw [z] at h; exact (Nat.lt_irrefl 0) h
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat,Aeneas.Std.BitVec.leadingZeros,ite_eq_right nz,← Nat.log2_eq_log_two]
  change (64 - x.val.log2 - 1) % 2^32 = _; omega

private theorem unitSize : (UScalar.cast .U64 CHUNK_LEN).val = 1024 := by
  rw [UScalar.cast_val_eq,CHUNK_LEN,lit]; rfl

/-- Public split for every splittable u64 byte length. In particular,
    the Rust `len - 1` does not implement a ceiling addition in u64. -/
theorem left_len (x : U64) (h : 1024 < x.val) :
    ∃ left, throughput.left_len x = ok left ∧ Correct x.val left.val := by
  let n := max 1 ((x.val+1023)/1024)
  have hn : 2 ≤ n := by unfold n; omega
  have cut : 1024 * Blake3.leftCount n < x.val := by
    have lt := Blake3.leftCount_lt n hn; unfold n at *; omega
  have check : x > UScalar.cast .U64 CHUNK_LEN := (UScalar.lt_equiv ..).mpr (by rw [unitSize]; exact h)
  obtain ⟨y,sub,hy,hs⟩ := succeeds (UScalar.sub_spec (x := x) (y := 1#u64) (by rw [lit]; omega))
  have wrap1 : U64.wrapping_sub x 1#u64 = y := wrapSub _ _ _ hs hy
  obtain ⟨c,div,hc⟩ := UScalar.div_spec y (by rw [unitSize]; decide : (UScalar.cast .U64 CHUNK_LEN).val ≠ 0)
  rw [unitSize,hy,lit] at hc
  have cn : c.val = n - 1 := by unfold n; omega
  have hz : 0 < c.val := by omega
  have hc64 : c.val.log2 < 64 := (Nat.log2_lt (by omega)).mpr c.hBounds
  obtain ⟨i,off,hi,ho⟩ := succeeds (UScalar.sub_spec (x := 63#u32) (y := core.num.U64.leading_zeros c)
    (by rw [leading c hz,lit]; omega))
  have wrap2 : U32.wrapping_sub 63#u32 (core.num.U64.leading_zeros c) = i := wrapSub _ _ _ ho hi
  rw [leading c hz,lit,show 63-(63-c.val.log2) = c.val.log2 by omega] at hi
  obtain ⟨v,shift,hv,bv⟩ := succeeds (UScalar.ShiftLeft_spec 1#u64 i _ (by rw [hi]; exact hc64) rfl)
  have wrap3 := wrapShift 1#u64 i v (by omega) bv
  have hv' : v.val = Blake3.leftCount n := by
    have p : 2^c.val.log2 < 2^64 := lt_of_le_of_lt (Nat.log2_self_le (by omega)) c.hBounds
    rw [hv,lit,hi,Nat.one_shiftLeft,UScalar.size,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt p,cn]; rfl
  obtain ⟨left,mul,hl⟩ := succeeds (UScalar.mul_spec (x := v) (y := UScalar.cast .U64 CHUNK_LEN)
    (by rw [unitSize,hv',UScalar.max]; have := x.hBounds; omega))
  have wrap4 := wrapMul v (UScalar.cast .U64 CHUNK_LEN) left hl
  rw [hv',unitSize,Nat.mul_comm] at hl
  refine ⟨left,?_,hl,?_,by omega,?_⟩
  · have bits : (core.num.U64.BITS - 1#u32 : Result U32) = ok 63#u32 := by rfl
    have low : U32.wrapping_sub core.num.U64.BITS 1#u32 = 63#u32 := by rfl
    -- Each pair gives the checked and wrapping forms at the same operands.
    simp only [throughput.left_len,Std.lift,bind_ok,massert,check,↓reduceIte,div,
      And.intro sub wrap1,And.intro bits low,And.intro off wrap2,
      And.intro shift wrap3,And.intro mul wrap4]
  · have := Blake3.leftCount_pos n; omega
  · have large := Blake3.left_big n hn; unfold n at *; omega

private theorem widen (len : Usize) : (UScalar.cast .U64 len).val = len.val := by
  have h : len.val < 2^64 := by
    have := len.hBounds
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq,e] at this <;> omega
  rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt h]

/-- Same cut for the internal walk, including `try_from` and `expect`. -/
theorem walk (x : Usize) (h : 1024 < x.val) :
    ∃ left, tree.left_len x = ok left ∧ Correct x.val left.val := by
  obtain ⟨y,run,post⟩ := left_len (UScalar.cast .U64 x) (by rw [widen]; exact h)
  rw [widen] at post
  have bound : y.val < 2^UScalarTy.Usize.numBits := lt_trans post.2.2.1 x.hBounds
  have fit : y.val ≤ UScalar.max .Usize := by rw [UScalar.max]; omega
  refine ⟨UScalar.cast .Usize y,?_,?_⟩
  · simp only [tree.left_len,Std.lift,bind_ok,run,Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      core.num.tryFromUScalar,fit,↓reduceIte,core.result.Result.expect]
  · rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt bound]; exact post

/-- These are Aeneas assertion failures, not claims about the printed panic text. -/
theorem refused :
    (∀ x : U64, x.val ≤ 1024 → throughput.left_len x = fail .assertionFailure) ∧
    (∀ x : Usize, x.val ≤ 1024 → tree.left_len x = fail .assertionFailure) := by
  have small (x : U64) (h : x.val ≤ 1024) : throughput.left_len x = fail .assertionFailure := by
    have no : ¬ x > UScalar.cast .U64 CHUNK_LEN := by
      intro gt; have := (UScalar.lt_equiv ..).mp gt; rw [unitSize] at this; omega
    simp only [throughput.left_len,Std.lift,bind_ok,massert,no,↓reduceIte,bind_fail]
  exact ⟨small, fun x h => by rw [tree.left_len,Std.lift,bind_ok,small _ (by rw [widen]; exact h),bind_fail]⟩
end Split
