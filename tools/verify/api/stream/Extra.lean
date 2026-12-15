import Chunk
import Xof

/-! Machine-checked Lean 4 proofs of the remaining pure-Rust streaming, Merkle-tree
    geometry, and constant-time hex-encoding helpers in `src/hasher.rs` and `src/lib.rs`,
    valid identically in both `dev` and `release` Cargo profiles with zero `src/` edits:

    - `hasher::ones`: exact 64-bit popcount (`≤ 64`)
    - `hasher::subtree_len`: Merkle subtree-alignment bit-twiddling (`1024 * 2^k ≤ remaining`,
      `2^k ∣ counter`, strict maximality, overflow-free for all `counter < 2^54`, `1024 < remaining`)
    - `hasher::ChunkState::saturate_count` (#465): saturates counters to exact `2^64 - 1` bytes
    - `hasher::parent_output`: C2SP `Blake3.parentNode` construction, composing directly with
      `Output::chaining_value`, `Output::root_bytes`, and seekable XOF `OutputReader::fill`
-/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock Stream
namespace Stream.Extra

abbrev Digest := Std.Array U8 32#usize

/-! ### 1. `hasher::ones` (popcount) -/

def popcount64 (x : U64) : Nat :=
  (List.range 64).countP fun i => x.bv.getLsbD i

theorem popcount64_le (x : U64) : popcount64 x ≤ 64 := by
  have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
  rwa [List.length_range] at h

/-- **`hasher::ones` Correctness Theorem (`dev` and `release`):**
    Returns the exact popcount of `x : U64`, bounded by `64`. -/
theorem ones_spec (x : U64) :
    ∃ r : Usize, hasher.ones x = ok r ∧ r.val = popcount64 x ∧ r.val ≤ 64 := by
  have hle := popcount64_le x
  refine ⟨UScalar.cast .Usize (UScalar.ofNatCore (popcount64 x) (by
    rw [UScalarTy.U32_numBits_eq]; omega)),
    by simp [hasher.ones, core.num.U64.count_ones, popcount64], ?_, ?_⟩
  · rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]
  · rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]
    exact hle

/-! ### 2. `hasher::subtree_len` (Merkle subtree-alignment bit-twiddling) -/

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

private theorem two_adic_factor : ∀ n : Nat, 0 < n → ∃ t q : Nat, n = 2^t * (2 * q + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases he : n % 2 = 0
    · obtain ⟨t, q, hq⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨t + 1, q, ?_⟩
      have h2 : 2 * (n / 2) = n := by omega
      rw [Nat.pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc, ← hq]; exact h2.symm
    · exact ⟨0, n / 2, by omega⟩

private theorem div_pow2_div_iff (a t j : Nat) :
    (2^t * (2 * a + 1)) % 2^j = 0 ↔ j ≤ t := by
  constructor
  · intro hmod
    by_contra hgt
    have hj : t < j := by omega
    have hpow : 2^j = 2^t * 2^(j - t) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    rw [hpow, Nat.mul_mod_mul_left] at hmod
    have h2 : 2 ∣ 2^(j - t) := by
      have hge1 : 1 ≤ j - t := by omega
      rw [show j - t = (j - t - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have hdiv : 2^(j - t) ∣ (2 * a + 1) := Nat.dvd_of_mod_eq_zero (by
      rcases Nat.mul_eq_zero.mp hmod with h0 | h0
      · exact absurd h0 (Nat.ne_of_gt (Nat.two_pow_pos _))
      · exact h0)
    have h2mod : (2 * a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 hdiv)
    omega
  · intro hle
    have hpow : 2^t = 2^j * 2^(t - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, Nat.mul_assoc]; exact Nat.mul_mod_right _ _

private theorem testBit_eq_mod2 (n k : Nat) : Nat.testBit n k = decide ((n / 2^k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (n / 2^k) % 2 with
  | zero => rfl
  | succ m =>
    have : (n / 2^k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem lowbit_u64 (v : Nat) (hpos : 0 < v) (hlt : v < 2^64) (t q : Nat)
    (hv : v = 2^t * (2 * q + 1)) :
    (BitVec.ofNat 64 v &&& (-BitVec.ofNat 64 v)).toNat = 2^t := by
  have ht_lt : t < 64 := by
    have h1 : 2^t ≤ v := by rw [hv]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 hlt)
  have hneg : (-BitVec.ofNat 64 v).toNat = 2^64 - v := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega)]
  have heq : (BitVec.ofNat 64 v &&& (-BitVec.ofNat 64 v)) = BitVec.ofNat 64 (2^t) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
    have hlsb2 : (-BitVec.ofNat 64 v).getLsbD i = Nat.testBit (2^64 - v) i := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hneg]
    rw [hlsb2]
    by_cases hlt_i : i < t
    · have hne : t ≠ i := by omega
      have hm : v % 2^(i + 1) = 0 := (div_pow2_div_iff q t (i + 1)).mpr (by omega) ▸ hv ▸ rfl
      have htb : Nat.testBit v i = false := by
        rw [testBit_eq_mod2]
        have hpow : 2^(i + 1) = 2^i * 2 := Nat.pow_succ _ _
        have hdiv : (v / 2^i) % 2 = 0 := by
          have : (v % (2^i * 2)) / 2^i = (v / 2^i) % 2 := Nat.mod_mul_right_div_self v (2^i) 2
          rw [← this, ← hpow, hm, Nat.zero_div]
        simp [hdiv]
      simp [htb, hne]
    · by_cases heq_i : i = t
      · rw [heq_i]
        have hdiv1 : v / 2^t = 2 * q + 1 := by
          rw [hv, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        have hdiv2 : (2^64 - v) / 2^t = 2^(64 - t) - (2 * q + 1) := by
          have hpow : 2^64 = 2^t * 2^(64 - t) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt ht_lt)]
          rw [hpow, hv, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        have h2pow_even : 2^(64 - t) % 2 = 0 := by
          rw [show 64 - t = (64 - t - 1) + 1 by omega, Nat.pow_succ]; exact Nat.mul_mod_left _ _
        have hle_q : 2 * q + 1 < 2^(64 - t) := by
          have hpow : 2^64 = 2^t * 2^(64 - t) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt ht_lt)]
          rw [hv, hpow] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        have htb1 : Nat.testBit v t = true := by
          rw [testBit_eq_mod2, hdiv1]; simp
        have htb2 : Nat.testBit (2^64 - v) t = true := by
          rw [testBit_eq_mod2, hdiv2]
          have : (2^(64 - t) - (2 * q + 1)) % 2 = 1 := by omega
          simp [this]
        rw [htb1, htb2]; simp
      · have hgt_i : t < i := by omega
        have hne : t ≠ i := by omega
        have hnz_mod : v % 2^i ≠ 0 := by
          intro hm; have := (div_pow2_div_iff q t i).mp (hv ▸ hm); omega
        have hpow64 : 2^64 = 2^i * 2^(64 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
        have hsum_div : v / 2^i + (2^64 - v) / 2^i + 1 = 2^(64 - i) := by
          have hv_eq := Nat.div_add_mod v (2^i)
          have h2_eq := Nat.div_add_mod (2^64 - v) (2^i)
          have hm1_lt : v % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hm2_lt : (2^64 - v) % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos _)
          have htot_eq : 2^i * (v / 2^i + (2^64 - v) / 2^i) + (v % 2^i + (2^64 - v) % 2^i) =
              2^i * 2^(64 - i) := by
            rw [Nat.mul_add, ← hpow64]; omega
          have hsum_mod : v % 2^i + (2^64 - v) % 2^i = 2^i := by
            have hdvd : 2^i ∣ (v % 2^i + (2^64 - v) % 2^i) := by
              have : v % 2^i + (2^64 - v) % 2^i = 2^i * (2^(64 - i) - (v / 2^i + (2^64 - v) / 2^i)) := by
                rw [Nat.mul_sub]; omega
              rw [this]; exact Nat.dvd_mul_right _ _
            obtain ⟨c, hc⟩ := hdvd
            have hc1 : c = 1 := by
              have hpos_m : 0 < v % 2^i + (2^64 - v) % 2^i := by omega
              have hlt_2 : v % 2^i + (2^64 - v) % 2^i < 2^i * 2 := by omega
              rw [hc] at hpos_m hlt_2
              have hpos_p : 0 < 2^i := Nat.two_pow_pos _
              have hc_gt : 0 < c := by nlinarith
              have hc_lt : c < 2 := by nlinarith
              omega
            rw [hc, hc1, Nat.mul_one]
          have htot : 2^i * (v / 2^i + (2^64 - v) / 2^i + 1) = 2^i * 2^(64 - i) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) htot
        have h2pow_even : 2^(64 - i) % 2 = 0 := by
          rw [show 64 - i = (64 - i - 1) + 1 by omega, Nat.pow_succ]; exact Nat.mul_mod_left _ _
        have hparity : (v / 2^i) % 2 = 0 ∨ ((2^64 - v) / 2^i) % 2 = 0 := by omega
        rw [decide_eq_false hne]
        rcases hparity with hp1 | hp2
        · have : Nat.testBit v i = false := by rw [testBit_eq_mod2, hp1]; rfl
          rw [this]; rfl
        · have : Nat.testBit (2^64 - v) i = false := by rw [testBit_eq_mod2, hp2]; rfl
          rw [this, Bool.and_false]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) ht_lt)]

/-- **`hasher::subtree_len` Universal Merkle-Alignment Theorem (`dev` and `release`):**
    For every `counter < 2^54` and `1024 < remaining`, `subtree_len(counter, remaining)`
    succeeds without overflow and returns the **exact largest** whole power-of-two chunk
    subtree `1024 * 2^k ≤ remaining` whose chunk count `2^k` divides `counter`. -/
theorem subtree_len_spec (counter : U64) (remaining : Usize)
    (hc : counter.val < 2^54) (hrem : 1024 < remaining.val) :
    ∃ (len : Usize) (k : Nat),
      hasher.subtree_len counter remaining = ok len ∧
      len.val = 1024 * 2^k ∧
      1024 ≤ len.val ∧ len.val ≤ remaining.val ∧
      2^k ∣ counter.val ∧
      (∀ m : Nat, 1024 * 2^m ≤ remaining.val → 2^m ∣ counter.val → 1024 * 2^m ≤ len.val) := by
  have hnb : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] <;> simp
  have hbits : (core.num.Usize.BITS : U32).val = UScalarTy.Usize.numBits := by
    unfold core.num.Usize.BITS; rw [UScalar.ofNatCore_val_eq]
  have hbm1 := sub_u32 core.num.Usize.BITS 1#u32 (by rw [hbits, lit]; omega)
  have hbm1_val : (word ((core.num.Usize.BITS : U32).val - (1#u32).val) : U32).val =
      UScalarTy.Usize.numBits - 1 := by
    rw [wval (by rw [UScalarTy.U32_numBits_eq, hbits, lit]; omega), hbits, lit]
  have hrem_pos : 0 < remaining.val := by omega
  have hlog_ge10 : 10 ≤ remaining.val.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlog_lt : remaining.val.log2 < UScalarTy.Usize.numBits :=
    (Nat.log2_lt (by omega)).mpr remaining.hBounds
  have hlz := leading_usize remaining hrem_pos
  have hsh := sub_u32 (word ((core.num.Usize.BITS : U32).val - (1#u32).val))
    (core.num.Usize.leading_zeros remaining) (by rw [hbm1_val, hlz]; omega)
  let shU : U32 := word ((word ((core.num.Usize.BITS : U32).val - (1#u32).val) : U32).val -
    (core.num.Usize.leading_zeros remaining).val)
  have hsh_val : shU.val = remaining.val.log2 := by
    change (word _ : U32).val = _
    rw [wval (by rw [UScalarTy.U32_numBits_eq, hbm1_val, hlz]; omega), hbm1_val, hlz]; omega
  obtain ⟨len0, hlen0_dev, hlen0_v, hlen0_bv⟩ :=
    Checked.succeeds (UScalar.ShiftLeft_spec 1#usize shU _ (by rw [hsh_val]; exact hlog_lt) rfl)
  have hlen0_wrap : Usize.wrapping_shl 1#usize shU = len0 := by
    apply UScalar.eq_of_val_eq
    change (Usize.bv (Usize.wrapping_shl 1#usize shU)).toNat = (Usize.bv len0).toNat
    rw [Usize.wrapping_shl_bv_eq, Nat.mod_eq_of_lt (by rw [hsh_val]; exact hlog_lt)]
    exact congrArg BitVec.toNat hlen0_bv.symm
  have hlen0_op := And.intro hlen0_dev (And.intro hlen0_wrap (rfl : Std.lift len0 = ok len0))
  have hlen0_pow : len0.val = 2 ^ remaining.val.log2 := by
    have hp : 2 ^ remaining.val.log2 < 2 ^ UScalarTy.Usize.numBits :=
      lt_of_le_of_lt (Nat.log2_self_le (by omega)) remaining.hBounds
    rw [hlen0_v, lit, hsh_val, Nat.one_shiftLeft, UScalar.size, Nat.mod_eq_of_lt hp]
  have hlen0_le : len0.val ≤ remaining.val := hlen0_pow ▸ Nat.log2_self_le (by omega)
  have hchunk_u64 : (UScalar.cast .U64 CHUNK_LEN).val = 1024 := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, CHUNK_LEN, lit]; decide
  have hsf_lt : counter.val * (UScalar.cast .U64 CHUNK_LEN).val < 2^UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq, hchunk_u64]; omega
  have hmul := mul_u64 counter (UScalar.cast .U64 CHUNK_LEN) hsf_lt
  let soFar : U64 := word (counter.val * (UScalar.cast .U64 CHUNK_LEN).val)
  have hsf_val : soFar.val = 1024 * counter.val := by
    rw [wval hsf_lt, hchunk_u64, Nat.mul_comm]
  have hlog_max : ∀ m : Nat, 1024 * 2^m ≤ remaining.val → m + 10 ≤ remaining.val.log2 := by
    intro m hm
    refine (Nat.le_log2 (by omega)).mpr ?_
    rw [Nat.pow_add, show 2^10 = 1024 by decide, Nat.mul_comm]; exact hm
  by_cases hc0 : counter.val = 0
  · have hsf0 : soFar = 0#u64 := UScalar.eq_of_val_eq (by rw [hsf_val, hc0, lit])
    refine ⟨len0, remaining.val.log2 - 10, ?_, ?_, ?_, hlen0_le, ?_, ?_⟩
    · simp only [hasher.subtree_len, Std.lift, bind_ok, hbm1, hsh, shU, hlen0_op, hmul, soFar, hsf0, ↓reduceIte]
    · rw [hlen0_pow, show 1024 = 2^10 by decide, ← Nat.pow_add, Nat.add_sub_cancel' hlog_ge10]
    · rw [hlen0_pow, show (1024 : Nat) = 2^10 by decide]
      exact Nat.pow_le_pow_right (by decide) hlog_ge10
    · rw [hc0]; exact Nat.dvd_zero _
    · intro m hm _
      have hle := hlog_max m hm
      rw [hlen0_pow, show (1024 : Nat) = 2^10 by decide, ← Nat.pow_add, Nat.add_comm 10 m]
      exact Nat.pow_le_pow_right (by decide) hle
  · have hc_pos : 0 < counter.val := by omega
    have hsf_ne : ¬ (soFar = 0#u64) := by
      intro heq; have := congrArg UScalar.val heq; rw [hsf_val, lit] at this; omega
    obtain ⟨t, q, hcq⟩ := two_adic_factor counter.val hc_pos
    have hsf_fac : soFar.val = 2^(t + 10) * (2 * q + 1) := by
      rw [hsf_val, hcq, show (1024 : Nat) = 2^10 by decide, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm 10 t]
    have hsf_pos : 0 < soFar.val := by rw [hsf_val]; omega
    have hsf_lt64 : soFar.val < 2^64 := by rw [hsf_val]; omega
    have hlow_val : (soFar &&& ⟨-soFar.bv⟩ : U64).val = 2^(t + 10) := by
      change (soFar.bv &&& (-soFar.bv)).toNat = 2^(t + 10)
      have hbv_eq : soFar.bv = BitVec.ofNat 64 soFar.val := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsf_lt64]; rfl
      rw [hbv_eq]
      exact lowbit_u64 soFar.val hsf_pos hsf_lt64 (t + 10) q hsf_fac
    have hlen_u64 : (UScalar.cast .U64 len0).val = len0.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (lt_of_lt_of_le len0.hBounds (by
        cases hnb with
        | inl h => rw [h]; decide
        | inr h => rw [h]))]
    let lowU : U64 := soFar &&& ⟨-soFar.bv⟩
    let minU : U64 := core.cmp.impls.OrdU64.min (UScalar.cast .U64 len0) lowU
    have hmin_val : minU.val = min len0.val (2^(t + 10)) := by
      unfold minU core.cmp.impls.OrdU64.min
      by_cases h : lowU < UScalar.cast .U64 len0
      · rw [ite_eq_left h, hlow_val]
        have hlt := (UScalar.lt_equiv _ _).mp h
        rw [hlow_val, hlen_u64] at hlt; omega
      · rw [ite_eq_right h, hlen_u64]
        have hge : ¬ (2^(t + 10) < len0.val) := fun hlt => h ((UScalar.lt_equiv _ _).mpr (by rw [hlow_val, hlen_u64]; exact hlt))
        omega
    have hmin_lt_usize : minU.val < 2^UScalarTy.Usize.numBits :=
      lt_of_le_of_lt (by rw [hmin_val]; exact Nat.min_le_left _ _) len0.hBounds
    have htry : Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from minU = ok (.Ok (word minU.val)) := by
      unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
      have hle : minU.val ≤ UScalar.max .Usize := by
        rw [UScalar.max]; exact Nat.le_sub_one_of_lt hmin_lt_usize
      simp only [hle, ↓reduceIte]
      apply congrArg (ok ∘ core.result.Result.Ok)
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hmin_lt_usize, wval hmin_lt_usize]
    let k := min (remaining.val.log2 - 10) t
    have hres_val : (word minU.val : Usize).val = 1024 * 2^k := by
      rw [wval hmin_lt_usize, hmin_val, hlen0_pow, show (1024 : Nat) = 2^10 by decide, ← Nat.pow_add]
      have h1 : 2^remaining.val.log2 = 2^(10 + (remaining.val.log2 - 10)) := by
        rw [Nat.add_sub_cancel' hlog_ge10]
      rw [h1, Nat.add_comm t 10]
      by_cases hle : remaining.val.log2 - 10 ≤ t
      · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (by omega)),
          show k = remaining.val.log2 - 10 by omega]
      · rw [Nat.min_eq_right (Nat.pow_le_pow_right (by decide) (by omega)),
          show k = t by omega]
    refine ⟨word minU.val, k, ?_, hres_val, ?_, ?_, ?_, ?_⟩
    · simp only [hasher.subtree_len, Std.lift, bind_ok, hbm1, hsh, shU, hlen0_op, hmul, soFar, hsf_ne,
        ↓reduceIte, core.num.U64.wrapping_neg, lowU, minU, htry, core.result.Result.expect]
    · rw [hres_val]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · rw [wval hmin_lt_usize, hmin_val]; exact le_trans (Nat.min_le_left _ _) hlen0_le
    · have hk_le : k ≤ t := Nat.min_le_right _ _
      have hdvd1 : 2^k ∣ 2^t := Nat.pow_dvd_pow 2 hk_le
      rw [hcq]; exact Nat.dvd_trans hdvd1 (Nat.dvd_mul_right _ _)
    · intro m hm hdvd
      have hm1 : m + 10 ≤ remaining.val.log2 := hlog_max m hm
      have hm2 : m ≤ t := by
        have hmod : counter.val % 2^m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        exact (div_pow2_div_iff q t m).mp (hcq ▸ hmod)
      have hmk : m ≤ k := by omega
      rw [hres_val]
      exact Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_right (by decide) hmk)

/-! ### 3. `ChunkState::saturate_count` (#465 overflow saturation) -/

private theorem max_chunk_counter_eq :
    hasher.ChunkState.saturate_count.MAX_CHUNK_COUNTER = ok (18014398509481983#u64) := by
  have hs : (1#u64 <<< 54#i32) = ok (18014398509481984#u64) := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar]
    have hge : (0 : Int) ≤ (54#i32).val := by decide
    simp only [hge, ↓reduceIte]
    rfl
  have hsub := sub_u64 18014398509481984#u64 1#u64 (by decide)
  have hsub_eq : (word ((18014398509481984#u64).val - (1#u64).val) : U64) = 18014398509481983#u64 := by
    apply UScalar.eq_of_val_eq
    rw [wval (by rw [UScalarTy.U64_numBits_eq]; decide)]; decide
  rw [hsub_eq] at hsub
  simp only [hasher.ChunkState.saturate_count.MAX_CHUNK_COUNTER, hs, bind_ok, hsub]

/-- **`ChunkState::saturate_count` Theorem (#465, `dev` and `release`):**
    Saturates `(chunk_counter, blocks_compressed, buf_len)` to `(2^54 - 1, 15, 63)`,
    preserving `buf`, `cv`, `flags`, `platform`, with total byte count `= 2^64 - 1 = u64::MAX`,
    and verifies the compile-time `const _: () = assert!(...)` passes. -/
theorem saturate_count_spec (cs : hasher.ChunkState) :
    ∃ cs', cs.saturate_count = ok cs' ∧
      cs'.chunk_counter.val = 2^54 - 1 ∧
      cs'.blocks_compressed.val = 15 ∧
      cs'.buf_len.val = 63 ∧
      cs'.chunk_counter.val * 1024 + cs'.blocks_compressed.val * 64 + cs'.buf_len.val = 2^64 - 1 ∧
      cs'.buf = cs.buf ∧ cs'.cv = cs.cv ∧ cs'.flags = cs.flags ∧ cs'.platform = cs.platform := by
  refine ⟨{ cs with chunk_counter := 18014398509481983#u64, buf_len := 63#u8, blocks_compressed := 15#u8 },
    ?_, by dsimp; decide, by dsimp; decide, by dsimp; decide, by dsimp; decide, rfl, rfl, rfl, rfl⟩
  simp [hasher.ChunkState.saturate_count, max_chunk_counter_eq,
    hasher.ChunkState.saturate_count.MAX_BUF_LEN,
    hasher.ChunkState.saturate_count.MAX_BLOCKS_COMPRESSED]

theorem saturate_count_assert : hasher.ChunkState.saturate_count._ = ok () := by
  have hc1 : UScalar.cast .U64 CHUNK_LEN = 1024#u64 := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, CHUNK_LEN]; decide)
  have hc2 : UScalar.cast .U64 hasher.ChunkState.saturate_count.MAX_BLOCKS_COMPRESSED = 15#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
      hasher.ChunkState.saturate_count.MAX_BLOCKS_COMPRESSED]; decide)
  have hc3 : UScalar.cast .U64 BLOCK_LEN = 64#u64 := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, BLOCK_LEN]; decide)
  have hc4 : UScalar.cast .U64 hasher.ChunkState.saturate_count.MAX_BUF_LEN = 63#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
      hasher.ChunkState.saturate_count.MAX_BUF_LEN]; decide)
  have hm1 := mul_u64 18014398509481983#u64 1024#u64 (by rw [UScalarTy.U64_numBits_eq]; decide)
  have hm1e : (word ((18014398509481983#u64).val * (1024#u64).val) : U64) = 18446744073709550592#u64 :=
    UScalar.eq_of_val_eq (by rw [wval (by rw [UScalarTy.U64_numBits_eq]; decide)]; decide)
  rw [hm1e] at hm1
  have hm2 := mul_u64 15#u64 64#u64 (by rw [UScalarTy.U64_numBits_eq]; decide)
  have hm2e : (word ((15#u64).val * (64#u64).val) : U64) = 960#u64 :=
    UScalar.eq_of_val_eq (by rw [wval (by rw [UScalarTy.U64_numBits_eq]; decide)]; decide)
  rw [hm2e] at hm2
  have ha1 := add_u64 18446744073709550592#u64 960#u64 (by rw [UScalarTy.U64_numBits_eq]; decide)
  have ha1e : (word ((18446744073709550592#u64).val + (960#u64).val) : U64) = 18446744073709551552#u64 :=
    UScalar.eq_of_val_eq (by rw [wval (by rw [UScalarTy.U64_numBits_eq]; decide)]; decide)
  rw [ha1e] at ha1
  have ha2 := add_u64 18446744073709551552#u64 63#u64 (by rw [UScalarTy.U64_numBits_eq]; decide)
  have ha2e : (word ((18446744073709551552#u64).val + (63#u64).val) : U64) = core.num.U64.MAX :=
    UScalar.eq_of_val_eq (by rw [wval (by rw [UScalarTy.U64_numBits_eq]; decide)]; decide)
  rw [ha2e] at ha2
  simp only [hasher.ChunkState.saturate_count._, Std.lift, bind_ok, max_chunk_counter_eq,
    hc1, hc2, hc3, hc4, hm1, hm2, ha1, ha2, massert, ↓reduceIte]

/-! ### 4. `hasher::parent_output` + Composition with `Output` & `OutputReader` -/

private theorem conv_block_len_u8 :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN = ok (.Ok 64#u8) := by
  have h := u8_from_usize BLOCK_LEN (by rw [BLOCK_LEN]; decide)
  have heq : (word (BLOCK_LEN : Usize).val : U8) = 64#u8 := by
    apply UScalar.eq_of_val_eq
    have hv : (BLOCK_LEN : Usize).val = 64 := by rw [BLOCK_LEN]; decide
    have hlt : (BLOCK_LEN : Usize).val < 2 ^ UScalarTy.U8.numBits := by rw [UScalarTy.U8_numBits_eq, hv]; decide
    rw [wval hlt, hv]; rfl
  rwa [heq] at h

private theorem parent_block_words (left right : Digest) :
    Blake3.wordsLE (bytes (left.val ++ right.val)) 0 16 =
      Blake3.wordsLE (bytes left.val) 0 8 ++ Blake3.wordsLE (bytes right.val) 0 8 := by
  have hget_left : ∀ p : Nat, p < 32 →
      (bytes (left.val ++ right.val)).get! p = (bytes left.val).get! p := by
    intro p hp
    have hlt1 : p < (left.val.map byte).length := by rw [List.length_map, left.property, lit]; exact hp
    simp only [ByteArray.get!, bytes, List.getElem!_toArray, List.map_append]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt1, ← List.getElem!_eq_getElem?_getD]
  have hget_right : ∀ p : Nat, p < 32 →
      (bytes (left.val ++ right.val)).get! (32 + p) = (bytes right.val).get! p := by
    intro p hp
    have hlenL : (left.val.map byte).length = 32 := by rw [List.length_map, left.property, lit]
    have hge : (left.val.map byte).length ≤ 32 + p := by omega
    simp only [ByteArray.get!, bytes, List.getElem!_toArray, List.map_append]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hge, hlenL, Nat.add_sub_cancel_left,
      ← List.getElem!_eq_getElem?_getD]
  apply Vector.ext
  intro i hi
  by_cases h8 : i < 8
  · simp only [Blake3.wordsLE, Vector.getElem_append_left h8, Vector.getElem_ofFn, Nat.zero_add]
    rw [hget_left (4 * i + 0) (by omega), hget_left (4 * i + 1) (by omega),
      hget_left (4 * i + 2) (by omega), hget_left (4 * i + 3) (by omega)]
  · have hge8 : 8 ≤ i := by omega
    simp only [Blake3.wordsLE, Vector.getElem_append_right (show i < 8 + 8 from hi) hge8,
      Vector.getElem_ofFn, Nat.zero_add]
    rw [show 4 * i + 0 = 32 + (4 * (i - 8) + 0) by omega,
      show 4 * i + 1 = 32 + (4 * (i - 8) + 1) by omega,
      show 4 * i + 2 = 32 + (4 * (i - 8) + 2) by omega,
      show 4 * i + 3 = 32 + (4 * (i - 8) + 3) by omega,
      hget_right (4 * (i - 8) + 0) (by omega), hget_right (4 * (i - 8) + 1) (by omega),
      hget_right (4 * (i - 8) + 2) (by omega), hget_right (4 * (i - 8) + 3) (by omega)]

/-- **`hasher::parent_output` Correctness Theorem (`dev` and `release`, zero native premises):**
    Builds an `Output` whose C2SP `Node` equals `Blake3.parentNode` of `left` and `right`. -/
theorem parent_output_spec (left right : Digest) (key : CV) (flags : U8) (p : platform.Platform) :
    ∃ o, hasher.parent_output left right key flags p = ok o ∧
      o.block.val = left.val ++ right.val ∧
      o.block_len = 64#u8 ∧
      o.counter = 0#u64 ∧
      o.platform = p ∧
      ({ h := words o.input_chaining_value
         m := Blake3.wordsLE (bytes o.block.val) 0 16
         t := o.counter.val.toUInt64
         len := o.block_len.val.toUInt32
         flags := o.flags.val.toUInt32 } : Blake3.Node) =
        Blake3.parentNode (words key) flags.val.toUInt32
          (Blake3.wordsLE (bytes left.val) 0 8) (Blake3.wordsLE (bytes right.val) 0 8) := by
  let blk0 : Block := Std.Array.repeat 64#usize 0#u8
  have hle32 : (32#usize) ≤ (64#usize) := (UScalar.le_equiv _ _).mpr (by decide)
  obtain ⟨⟨s, back1⟩, hidx1, _, hs1_len, hback1⟩ :=
    Checked.succeeds (Std.Array.index_mut_SliceIndexRangeToUsizeSlice blk0 { «end» := 32#usize } hle32)
  have hs_len : s.val.length = 32 := by simpa [Slice.length, lit] using hs1_len
  have hcp1 := copy s left.to_slice (by rw [hs_len, Std.Array.val_to_slice, left.property, lit])
  let blk1 : Block := back1 left.to_slice
  have hblk1_val : blk1.val = left.val ++ List.replicate 32 0#u8 := by
    rw [hback1 left.to_slice, List.setSlice!, Std.Array.val_to_slice, left.property, lit,
      List.take_zero, List.nil_append, List.take_of_length_le (by simp [blk0, Std.Array.repeat, left.property])]
    simp [blk0, Std.Array.repeat]
  obtain ⟨⟨s3, back2⟩, hidx2, _, hs3_len, hback2⟩ :=
    Checked.succeeds (Std.Array.index_mut_SliceIndexRangeFromUsizeSlice blk1 { start := 32#usize } hle32)
  have hs3_l : s3.val.length = 32 := by simpa [Slice.length, lit] using hs3_len
  have hcp2 := copy s3 right.to_slice (by rw [hs3_l, Std.Array.val_to_slice, right.property, lit])
  let blk2 : Block := back2 right.to_slice
  have hblk2_val : blk2.val = left.val ++ right.val := by
    have hlen1 : (left.val ++ List.replicate 32 0#u8).length = 64 := by
      rw [List.length_append, List.length_replicate, left.property, lit]
    rw [hback2 right.to_slice, List.setSlice!, hblk1_val, hlen1, Std.Array.val_to_slice,
      right.property, lit,
      List.take_append_of_le_length (by rw [left.property, lit]),
      List.take_of_length_le (by rw [left.property, lit]),
      List.take_of_length_le (by rw [right.property, lit]; decide),
      List.drop_eq_nil_of_le (by rw [hlen1]; decide), List.append_nil]
  have hpar : PARENT = ok 4#u8 := by rw [PARENT]; rfl
  let o : hasher.Output := ⟨blk2, key, 64#u8, 0#u64, flags ||| 4#u8, p⟩
  refine ⟨o, ?_, hblk2_val, rfl, rfl, rfl, ?_⟩
  · simp only [hasher.parent_output, Std.lift, bind_ok, uncurry_apply_pair, hidx1, hcp1,
      hidx2, hcp2, conv_block_len_u8, core.result.Result.unwrap, hpar, blk0, blk1, blk2, o]
  · simp only [o, hblk2_val, parent_block_words, Blake3.parentNode, Blake3.PARENT, lit]
    congr 1
    rw [UScalar.val_or, lit]
    change UInt32.ofNat (flags.val ||| 4) = UInt32.ofNat flags.val ||| UInt32.ofNat 4
    apply UInt32.eq_of_toBitVec_eq
    simp [UInt32.toBitVec_ofNat]

section Composition
variable [host : Runtime]

/-- **End-to-End `parent_output → chaining_value` against C2SP `Blake3.parentNode`.** -/
theorem parent_output_chaining_value (native : C1 host) (left right : Digest) (key : CV)
    (flags : U8) (p : platform.Platform) :
    ∃ out, (do let o ← hasher.parent_output left right key flags p; o.chaining_value) = ok out ∧
      out.val.map byte =
        (Blake3.bytesLE (Blake3.parentNode (words key) flags.val.toUInt32
            (Blake3.wordsLE (bytes left.val) 0 8) (Blake3.wordsLE (bytes right.val) 0 8)).cv.toList).data.toList := by
  obtain ⟨o, ho, _, hbl, _, _, hnode⟩ := parent_output_spec left right key flags p
  have hcomp := compress_ok native o.platform o.input_chaining_value o.block o.block_len o.counter o.flags
    (by rw [hbl]; decide) (fun h => by rw [hbl, lit] at h; omega)
  let res := Walk.pack (words (compressed o.input_chaining_value o.block o.counter o.block_len.val o.flags.val))
  refine ⟨res, by simp [ho, hasher.Output.chaining_value, hcomp, le_bytes_ok, res], ?_⟩
  rw [Walk.packed, compressed, words_rust, ← hnode]; rfl

/-- **End-to-End `parent_output → root_bytes` against C2SP `Blake3.parentNode`.** -/
theorem parent_output_root_bytes (native : C1 host) (left right : Digest) (key : CV)
    (flags : U8) (p : platform.Platform) :
    ∃ out, (do let o ← hasher.parent_output left right key flags p; o.root_bytes) = ok out ∧
      out.val.map byte =
        (Blake3.output (Blake3.parentNode (words key) flags.val.toUInt32
          (Blake3.wordsLE (bytes left.val) 0 8) (Blake3.wordsLE (bytes right.val) 0 8)) 32).data.toList := by
  obtain ⟨o, ho, _, hbl, hcnt, _, hnode⟩ := parent_output_spec left right key flags p
  have hr : ROOT = ok 8#u8 := by rw [ROOT]; rfl
  have hcomp := compress_ok native o.platform o.input_chaining_value o.block o.block_len 0#u64 (o.flags ||| 8#u8)
    (by rw [hbl]; decide) (fun h => by rw [hbl, lit] at h; omega)
  let res := Walk.pack (words (compressed o.input_chaining_value o.block 0#u64 o.block_len.val (o.flags ||| 8#u8).val))
  refine ⟨res, by simp [ho, hasher.Output.root_bytes, hr, Std.lift, hcomp, le_bytes_ok, res], ?_⟩
  have hnode0 :
      ({ h := words o.input_chaining_value
         m := Blake3.wordsLE (bytes o.block.val) 0 16
         t := (0 : Nat).toUInt64
         len := o.block_len.val.toUInt32
         flags := o.flags.val.toUInt32 } : Blake3.Node) =
      Blake3.parentNode (words key) flags.val.toUInt32
        (Blake3.wordsLE (bytes left.val) 0 8) (Blake3.wordsLE (bytes right.val) 0 8) := by
    simpa [hcnt, lit] using hnode
  have hseek := OneBlock.seek
    ({ h := words o.input_chaining_value
       m := Blake3.wordsLE (bytes o.block.val) 0 16
       t := (0 : Nat).toUInt64
       len := o.block_len.val.toUInt32
       flags := o.flags.val.toUInt32 } : Blake3.Node) 0
  simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero] at hseek
  rw [← hnode0, hseek, Walk.packed, compressed, words_rust, u8_or_toUInt32]
  simp [Blake3.ROOT]

/-- **End-to-End `parent_output → OutputReader::new → set_position → fill` against C2SP `Blake3.output`!** -/
theorem parent_output_xof_spec (xof : C_xof host) (left right : Digest) (key : CV)
    (flags : U8) (p : platform.Platform) (pos : U64) (buf : Slice U8)
    (hfit : pos.val + buf.val.length < 2^64) :
    ∃ r' buf',
      (do
        let o ← hasher.parent_output left right key flags p
        let r0 ← OutputReader.new o
        let r1 ← r0.set_position pos
        r1.fill buf) = ok (r', buf') ∧
      buf'.val.length = buf.val.length ∧
      buf'.val.map byte =
        Stream.Xof.xofWindow
          (Blake3.parentNode (words key) flags.val.toUInt32
            (Blake3.wordsLE (bytes left.val) 0 8) (Blake3.wordsLE (bytes right.val) 0 8))
          pos.val buf.val.length := by
  obtain ⟨o, ho, _, hbl, hcnt, _, hnode⟩ := parent_output_spec left right key flags p
  obtain ⟨r0, hr0_run, hr0_v⟩ := Stream.Xof.new_spec o hcnt (by rw [hbl]; decide)
  have hto : Stream.Xof.toNode o = Blake3.parentNode (words key) flags.val.toUInt32
      (Blake3.wordsLE (bytes left.val) 0 8) (Blake3.wordsLE (bytes right.val) 0 8) := by
    unfold Stream.Xof.toNode
    simpa [hcnt, lit] using hnode
  rw [hto] at hr0_v
  obtain ⟨r1, hr1_run, hr1_v, _⟩ := Stream.Xof.set_position_spec r0 _ 0 hr0_v pos
  obtain ⟨r', buf', hfill, _, hlen, hbytes⟩ := Stream.Xof.fill_spec xof r1 _ pos.val hr1_v buf hfit
  exact ⟨r', buf', by simp only [ho, bind_ok, hr0_run, hr1_run, hfill], hlen, hbytes⟩
end Composition

end Stream.Extra
