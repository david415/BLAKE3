import Api.Funs
import Blake3
import Theorems
import Checked

/-! Universal proofs of the shared tree-geometry helpers `tree::left_chunks`
    and `throughput::level_of` against C2SP `Blake3.leftCount` and exact
    power-of-two subtree sizes, valid in both `dev` and `release`. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Helpers

private theorem leading_usize (x : Usize) (h : 0 < x.val) :
    (core.num.Usize.leading_zeros x).val = UScalarTy.Usize.numBits - 1 - x.val.log2 := by
  have nz : x.bv ≠ 0 := by
    intro z; change 0 < x.bv.toNat at h; rw [z] at h; exact (Nat.lt_irrefl 0) h
  have hnb : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] <;> simp
  have hlog : x.val.log2 < UScalarTy.Usize.numBits := (Nat.log2_lt (by omega)).mpr x.hBounds
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros, ite_eq_right nz, ← Nat.log2_eq_log_two]
  change (UScalarTy.Usize.numBits - x.val.log2 - 1) % 2^32 = _
  omega

/-- `tree::left_chunks(n)` returns `Blake3.leftCount n` for EVERY representable
    `n ≥ 2` and refuses `n < 2`. -/
theorem left_chunks_spec (n : Usize) :
    if 2 ≤ n.val then
      ∃ r : Usize, tree.left_chunks n = ok r ∧ r.val = Blake3.leftCount n.val ∧
        0 < r.val ∧ r.val < n.val ∧ n.val - r.val ≤ r.val
    else
      tree.left_chunks n = fail .assertionFailure := by
  by_cases h2 : 2 ≤ n.val
  · have hge : n ≥ 2#usize := (UScalar.le_equiv 2#usize n).mpr (by simpa [lit] using h2)
    have hnb : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
      rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] <;> simp
    have hbits : (core.num.Usize.BITS : U32).val = UScalarTy.Usize.numBits := by
      unfold core.num.Usize.BITS; rw [UScalar.ofNatCore_val_eq]
    obtain ⟨bm1, hbm1, hbm1v, hbm1s⟩ := succeeds (UScalar.sub_spec (x := core.num.Usize.BITS) (y := 1#u32)
      (by rw [hbits, lit]; omega))
    have wbm1 : U32.wrapping_sub core.num.Usize.BITS 1#u32 = bm1 := wrapSub _ _ _ hbm1s hbm1v
    rw [hbits, lit] at hbm1v
    obtain ⟨nm1, hnm1, hnm1v, hnm1s⟩ := succeeds (UScalar.sub_spec (x := n) (y := 1#usize) (by rw [lit]; omega))
    have wnm1 : Usize.wrapping_sub n 1#usize = nm1 := wrapSub _ _ _ hnm1s hnm1v
    rw [lit] at hnm1v
    have hnm1_pos : 0 < nm1.val := by omega
    have hlog_lt : nm1.val.log2 < UScalarTy.Usize.numBits := (Nat.log2_lt (by omega)).mpr nm1.hBounds
    have hlz := leading_usize nm1 hnm1_pos
    obtain ⟨sh, hsh, hshv, hshs⟩ := succeeds (UScalar.sub_spec (x := bm1) (y := core.num.Usize.leading_zeros nm1)
      (by rw [hbm1v, hlz]; omega))
    have wsh : U32.wrapping_sub bm1 (core.num.Usize.leading_zeros nm1) = sh := wrapSub _ _ _ hshs hshv
    have hsh_eq : sh.val = nm1.val.log2 := by rw [hshv, hbm1v, hlz]; omega
    obtain ⟨r, hr, hrv, hrbv⟩ := succeeds (UScalar.ShiftLeft_spec 1#usize sh _ (by rw [hsh_eq]; exact hlog_lt) rfl)
    have wr : Usize.wrapping_shl 1#usize sh = r := by
      apply UScalar.eq_of_val_eq
      change (Usize.bv (Usize.wrapping_shl 1#usize sh)).toNat = (Usize.bv r).toNat
      rw [Usize.wrapping_shl_bv_eq, Nat.mod_eq_of_lt (by rw [hsh_eq]; exact hlog_lt)]
      exact congrArg BitVec.toNat hrbv.symm
    have hrv' : r.val = Blake3.leftCount n.val := by
      have hp : 2 ^ nm1.val.log2 < 2 ^ UScalarTy.Usize.numBits :=
        lt_of_le_of_lt (Nat.log2_self_le (by omega)) nm1.hBounds
      rw [hrv, lit, hsh_eq, Nat.one_shiftLeft, UScalar.size, Nat.mod_eq_of_lt hp, hnm1v]; rfl
    rw [ite_eq_left h2]
    refine ⟨r, ?_, hrv', ?_, ?_, ?_⟩
    · simp only [tree.left_chunks, massert, hge, ↓reduceIte, Std.lift, bind_ok,
        And.intro hbm1 wbm1, And.intro hnm1 wnm1, And.intro hsh wsh, And.intro hr wr]
    · rw [hrv']; exact Blake3.leftCount_pos n.val
    · rw [hrv']; exact Blake3.leftCount_lt n.val h2
    · rw [hrv']; exact Blake3.left_big n.val h2
  · rw [ite_eq_right h2]
    have hng : ¬ (n ≥ 2#usize) := fun g => h2 (by simpa [UScalar.le_equiv, lit] using g)
    simp [tree.left_chunks, massert, hng]

private theorem pow2_iff (q : U64) :
    (core.num.U64.is_power_of_two q = ok true ↔ ∃ k : Nat, k < 64 ∧ q.val = 2^k) ∧
    (core.num.U64.is_power_of_two q = ok false ↔ ¬ ∃ k : Nat, k < 64 ∧ q.val = 2^k) := by
  have heq : core.num.U64.is_power_of_two q = ok (decide q.val.isPowerOfTwo) := by
    simp [core.num.U64.is_power_of_two, UScalar.is_power_of_two]
  have hiff : q.val.isPowerOfTwo ↔ ∃ k : Nat, k < 64 ∧ q.val = 2^k := by
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := hp
      refine ⟨k, ?_, hk⟩
      have hlt : 2^k < 2^64 := hk ▸ q.hBounds
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  rw [heq]
  constructor
  · simp [hiff]
  · simp [hiff]

private theorem clzAuxRec_single {w k : Nat} (hk : k < w) (x : BitVec w)
    (hx : ∀ j : Nat, j < w → x.getLsbD j = decide (j = w - 1 - k)) :
    ∀ i : Nat, w - 1 - k ≤ i → i < w → x.clzAuxRec i = BitVec.ofNat w k := by
  intro i
  induction i with
  | zero =>
    intro hle hlt
    have heq : w - 1 - k = 0 := by omega
    have hk' : k = w - 1 := by omega
    rw [BitVec.clzAuxRec, hx 0 hlt, heq, decide_eq_true rfl, ite_eq_left rfl, hk']
  | succ n ih =>
    intro hle hlt
    rw [BitVec.clzAuxRec]
    by_cases he : n + 1 = w - 1 - k
    · have h1 : w - 1 - (n + 1) = k := by omega
      rw [hx (n + 1) hlt, decide_eq_true he, ite_eq_left rfl, h1]
    · have hne : decide (n + 1 = w - 1 - k) = false := decide_eq_false he
      simp [hx (n + 1) hlt, hne, ih (by omega) (by omega)]

private theorem ctz_pow2_nat (k : Nat) (hk : k < 64) :
    (BitVec.ofNat 64 (2^k)).ctz.toNat = k := by
  have hx : ∀ j : Nat, j < 64 → (BitVec.ofNat 64 (2^k)).reverse.getLsbD j = decide (j = 64 - 1 - k) := by
    intro j hj
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD, BitVec.getLsbD_ofNat]
    simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow,
      show 64 - 1 - j < 64 by omega]
    by_cases e : k = 64 - 1 - j
    · have e2 : j = 64 - 1 - k := by omega
      rw [decide_eq_true e, decide_eq_true e2]
    · have e2 : j ≠ 64 - 1 - k := by omega
      rw [decide_eq_false e, decide_eq_false e2]
  have hclz := clzAuxRec_single hk (BitVec.ofNat 64 (2^k)).reverse hx 63 (by omega) (by decide)
  change ((BitVec.ofNat 64 (2^k)).reverse.clzAuxRec 63).toNat = k
  rw [hclz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ctz_pow2 (q : U64) (k : Nat) (hk : k < 64) (hq : q.val = 2^k) :
    (core.num.U64.trailing_zeros q) = ok (⟨BitVec.ofNat 32 k⟩ : U32) := by
  unfold core.num.U64.trailing_zeros
  apply congrArg ok; apply UScalar.eq_of_val_eq
  have hbv : q.bv = BitVec.ofNat 64 (2^k) := by
    apply BitVec.eq_of_toNat_eq; change q.val = (2^k) % 2^64
    rw [hq, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)]
  rw [hbv, ctz_pow2_nat k hk]; rfl

private theorem hchunk : throughput.CHUNK = ok 1024#u64 := by
  unfold throughput.CHUNK CHUNK_LEN; apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; rfl

-- Three complete chunks are not a power-of-two subtree. Removing the
-- guard must expose a success path, not just a stuck simplification.
example : throughput.level_of 3072#u64 = fail .assertionFailure := by
  have rem : 3072#u64 % 1024#u64 = ok 0#u64 := by rfl'
  have div : 3072#u64 / 1024#u64 = ok 3#u64 := by rfl'
  have ge : 3072#u64 ≥ 1024#u64 := by decide
  have check : core.num.U64.is_power_of_two 3#u64 = ok false := by rfl'
  simp only [throughput.level_of, hchunk, bind_ok, massert, ge, ↓reduceIte, rem, div, check, Bool.false_eq_true, bind_fail]

/-- `throughput::level_of(len)` succeeds with `k` if and only if
    `len = 1024 * 2^k` (for `k ≤ 53`), and refuses every other `u64`. -/
theorem level_of_spec (len : U64) :
    (∀ k : Nat, k ≤ 53 → len.val = 1024 * 2^k →
      ∃ r : U32, throughput.level_of len = ok r ∧ r.val = k) ∧
    ((¬ ∃ k : Nat, k ≤ 53 ∧ len.val = 1024 * 2^k) →
      throughput.level_of len = fail .assertionFailure) := by
  have h1024_ne : (1024#u64).val ≠ 0 := by decide
  obtain ⟨rem, hrem, hremv⟩ := succeeds (UScalar.rem_spec (x := len) (y := 1024#u64) h1024_ne)
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := len) (y := 1024#u64) h1024_ne
  constructor
  · intro k hk hlen
    have hge : len ≥ 1024#u64 := (UScalar.le_equiv 1024#u64 len).mpr (by
      have : 1 ≤ 2^k := Nat.one_le_pow k 2 (by decide); change 1024 ≤ len.val; omega)
    have hrem0 : rem = 0#u64 := UScalar.eq_of_val_eq (by rw [hremv, hlen]; change (1024 * 2^k) % 1024 = 0; omega)
    have hq2 : q.val = 2^k := by rw [hqv, hlen]; change (1024 * 2^k) / 1024 = 2^k; omega
    have hpow : core.num.U64.is_power_of_two q = ok true := (pow2_iff q).1.mpr ⟨k, by omega, hq2⟩
    have htz := ctz_pow2 q k (by omega) hq2
    refine ⟨⟨BitVec.ofNat 32 k⟩, ?_, ?_⟩
    · simp only [throughput.level_of, hchunk, bind_ok, massert, hge, ↓reduceIte, hrem, hrem0, hq, hpow, htz]
    · change k % 2^32 = k; exact Nat.mod_eq_of_lt (by omega)
  · intro hno
    unfold throughput.level_of
    simp only [hchunk, bind_ok]
    by_cases hge : len ≥ 1024#u64
    · simp only [massert, hge, ↓reduceIte, hrem, bind_ok]
      by_cases hrem0 : rem = 0#u64
      · simp only [hrem0, ↓reduceIte, hq, bind_ok]
        have hlen_mul : len.val = 1024 * q.val := by
          have hr0 : len.val % 1024 = 0 := by
            have := congrArg UScalar.val hrem0; rw [hremv] at this; exact this
          rw [hqv]; change len.val = 1024 * (len.val / 1024); omega
        have hnotpow : core.num.U64.is_power_of_two q = ok false := by
          apply (pow2_iff q).2.mpr
          rintro ⟨k, hk, hqk⟩
          have hbound : len.val < 2^64 := len.hBounds
          have hk53 : k ≤ 53 := by
            have hpowlt : 2^(k + 10) < 2^64 := by
              rw [Nat.pow_add, show 2^10 = 1024 by decide, Nat.mul_comm, ← hqk, ← hlen_mul]; exact hbound
            have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpowlt; omega
          exact hno ⟨k, hk53, by rw [hlen_mul, hqk]⟩
        simp [hnotpow]
      · simp [hrem0]
    · simp [massert, hge]
end Helpers
