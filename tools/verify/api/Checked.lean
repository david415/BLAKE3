import Aeneas

/-! Small reusable total-execution rules for the Aeneas prelude operations. -/
open Aeneas Aeneas.Std Result
namespace Checked

theorem lit {t : UScalarTy} (n : Nat) h : (@UScalar.ofNat t n h).val = n := UScalar.ofNatCore_val_eq _

theorem succeeds {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ a, r = .ok a ∧ p a := by
  cases r <;> simp_all only [WP.spec_div, WP.spec_vis, WP.spec_ok, Result.ok.injEq, exists_eq_left']

/- Release MIR uses wrapping arithmetic. The same proofs first establish
   exact, in-range results of checked arithmetic for both profiles. -/
theorem wrapShift (x : U64) (s : U32) (z : U64) (h : s.val < 64) (v : z.bv = x.bv <<< s.val) :
    U64.wrapping_shl x s = z := by
  apply UScalar.eq_of_val_eq
  change (U64.bv _).toNat = (U64.bv _).toNat
  rw [U64.wrapping_shl_bv_eq,Nat.mod_eq_of_lt h,v]
  rfl

theorem wrapSub {t} (x y z : UScalar t) (h : y.val ≤ x.val) (v : z.val = x.val - y.val) :
    UScalar.wrapping_sub x y = z := by
  apply UScalar.eq_of_val_eq
  have b : x.val < UScalar.size t := by rw [UScalar.size]; exact x.hBounds
  rw [UScalar.wrapping_sub_val_eq,v,
      show x.val + (UScalar.size t - y.val) = x.val - y.val + UScalar.size t by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem wrapMul (x y z : U64) (v : z.val = x.val*y.val) : U64.wrapping_mul x y = z := by
  apply UScalar.eq_of_val_eq
  rw [U64.wrapping_mul_val_eq,← v,UScalar.size,Nat.mod_eq_of_lt z.hBounds]
end Checked
