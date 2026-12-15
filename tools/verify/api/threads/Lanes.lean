import Contract

/-! Proofs for `threads/src/lanes.rs`:
    - `lanes::parts` and `lanes::whole` exact 4-mode register-passing bijection
    - `lanes::next_piece_len` exact power-of-two piece sizing in `[8 KiB, 128 KiB]` -/
open Aeneas Aeneas.Std Result threads_api Checked
namespace ThreadsVerify

/-- **Theorem (`ThreadsVerify.mode_parts_whole_roundtrip`):** Splitting any
    `Mode` with `lanes::parts` and reconstructing with `lanes::whole` is an
    exact identity across all four BLAKE3 modes (`Plain`, `Keyed`, `DeriveKey`,
    `DeriveKeyWith`). -/
theorem mode_parts_whole_roundtrip [ThreadsRuntime] (m : blake3_servil_core.Mode) :
    (do let (k, key, ck, ctx) ← lanes.parts m; lanes.whole k key ck ctx) = ok m := by
  cases m <;> simp [lanes.parts, lanes.whole, core.option.Option.expect]

/-- **Theorem (`ThreadsVerify.mode_whole_missing_key_refused`):** Calling
    `lanes::whole` with `Kind::Keyed` and `None` key, or `Kind::DeriveKeyWith`
    and `None` context key, fails closed with `panic`. -/
theorem mode_whole_missing_key_refused [ThreadsRuntime] (ctx : Str) :
    lanes.whole .Keyed none none ctx = fail .panic ∧
    lanes.whole .DeriveKeyWith none none ctx = fail .panic := by
  constructor <;> simp [lanes.whole, core.option.Option.expect]

private theorem min_piece_len_const : lanes.MIN_PIECE_LEN = ok 8192#usize := by
  unfold lanes.MIN_PIECE_LEN blake3_servil_core.CHUNK_LEN
  simp only [bind_ok]
  have hmax := usize_max_ge
  obtain ⟨r, hr, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := 8#usize) (y := 1024#usize) (by change 8 * 1024 ≤ _; omega))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa using hv

private theorem max_piece_len_const : lanes.MAX_PIECE_LEN = ok 131072#usize := by
  unfold lanes.MAX_PIECE_LEN blake3_servil_core.CHUNK_LEN
  simp only [bind_ok]
  have hmax := usize_max_ge
  obtain ⟨r, hr, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := 128#usize) (y := 1024#usize) (by change 128 * 1024 ≤ _; omega))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa using hv

private theorem leading_usize (w : Usize) (h : 0 < w.val) :
    (core.num.Usize.leading_zeros w).val = UScalarTy.Usize.numBits - 1 - w.val.log2 := by
  have nz : w.bv ≠ 0 := by
    intro z; change 0 < w.bv.toNat at h; rw [z] at h; exact Nat.lt_irrefl 0 h
  have hnb := usize_numBits_ge32
  have hnb64 : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h32 | h64
    · rw [h32]; omega
    · rw [h64]
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros w.bv)).toNat = _
  rw [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros, ite_eq_right nz, ← Nat.log2_eq_log_two]
  have hlog : w.val.log2 < UScalarTy.Usize.numBits := (Nat.log2_lt (by omega)).mpr w.hBounds
  change (UScalarTy.Usize.numBits - w.val.log2 - 1) % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **Theorem (`ThreadsVerify.next_piece_len_exact`):** For any `remaining` and
    `threads > 0`, `lanes::next_piece_len` succeeds in both `dev` and `release`,
    returning a power of two `out = 2^k` with `8 KiB ≤ out ≤ 128 KiB`,
    `1024 ∣ out`, and `out ≤ clamp(remaining / threads, 8 KiB, 128 KiB) < 2 * out`. -/
theorem next_piece_len_exact [ThreadsRuntime] (remaining threads : Usize)
    (ht : 0 < threads.val) :
    ∃ (out : Usize) (k : Nat),
      lanes.next_piece_len remaining threads = ok out ∧
      13 ≤ k ∧ k ≤ 17 ∧
      out.val = 2 ^ k ∧
      8192 ≤ out.val ∧ out.val ≤ 131072 ∧
      out.val % 1024 = 0 ∧
      let want := min (max (remaining.val / threads.val) 8192) 131072
      out.val ≤ want ∧ want < 2 * out.val := by
  have hgt0 : threads > 0#usize := by change (0#usize).val < threads.val; exact ht
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec remaining (Nat.ne_of_gt ht)
  obtain ⟨want, hwant_ok, hwant_v⟩ :
      ∃ want : Usize,
        core.cmp.impls.OrdUsize.clamp q 8192#usize 131072#usize = ok want ∧
        want.val = min (max q.val 8192) 131072 := by
    unfold core.cmp.impls.OrdUsize.clamp UScalar.clamp
    by_cases h1 : q.val < 8192
    · refine ⟨8192#usize, ?_, ?_⟩
      · simp; omega
      · change 8192 = _; omega
    · by_cases h2 : 131072 < q.val
      · refine ⟨131072#usize, ?_, ?_⟩
        · simp [h1, h2]
        · change 131072 = _; omega
      · refine ⟨q, ?_, ?_⟩
        · simp [h1, h2]
        · omega
  have hw_lo : 8192 ≤ want.val := by rw [hwant_v]; omega
  have hw_hi : want.val ≤ 131072 := by rw [hwant_v]; omega
  have hpos : 0 < want.val := by omega
  have hge_pow : 2 ^ want.val.log2 ≤ want.val := Nat.log2_self_le (by omega)
  have hlt_pow : want.val < 2 ^ (want.val.log2 + 1) := Nat.lt_log2_self
  have h13 : 13 ≤ want.val.log2 := by
    by_contra hlt
    have hle : want.val.log2 + 1 ≤ 13 := by omega
    have : 2 ^ (want.val.log2 + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hle
    have : 2 ^ 13 = 8192 := by decide
    omega
  have h17 : want.val.log2 ≤ 17 := by
    by_contra hgt
    have hge : 18 ≤ want.val.log2 := by omega
    have : 2 ^ 18 ≤ 2 ^ want.val.log2 := Nat.pow_le_pow_right (by decide) hge
    have : 2 ^ 18 = 262144 := by decide
    omega
  have hbits_eq : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    rw [core.num.Usize.BITS, UScalar.ofNatCore_val_eq]
  have hnb := usize_numBits_ge32
  obtain ⟨b1, ⟨hb1_ok, hb1_w⟩, hb1_v⟩ :=
    sub_u32_both core.num.Usize.BITS 1#u32 (by rw [hbits_eq]; change 1 ≤ _; omega)
  have hclz_eq := leading_usize want hpos
  obtain ⟨sh, ⟨hsh_ok, hsh_w⟩, hsh_v⟩ :=
    sub_u32_both b1 (core.num.Usize.leading_zeros want)
      (by rw [hb1_v, hbits_eq, hclz_eq]; change _ ≤ _ - 1; omega)
  have hsh_nat : sh.val = want.val.log2 := by
    rw [hsh_v, hb1_v, hbits_eq, hclz_eq]; change UScalarTy.Usize.numBits - 1 - (UScalarTy.Usize.numBits - 1 - _) = _; omega
  have hsh_lt : sh.val < UScalarTy.Usize.numBits := by rw [hsh_nat]; omega
  obtain ⟨out, hout_ok, hout_v, hout_bv⟩ :=
    Checked.succeeds (UScalar.ShiftLeft_spec 1#usize sh _ hsh_lt rfl)
  have hout_w : Std.Usize.wrapping_shl 1#usize sh = out := by
    apply UScalar.eq_of_val_eq
    change (Std.Usize.wrapping_shl 1#usize sh).bv.toNat = out.bv.toNat
    have hsh_lt' : sh.val < System.Platform.numBits := by
      rw [← UScalarTy.Usize_numBits_eq]; exact hsh_lt
    rw [Usize.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hsh_lt', hout_bv]; rfl
  have hout_eq : out.val = 2 ^ sh.val := by
    rw [hout_v, UScalar.size, Nat.shiftLeft_eq]
    have hp : 2 ^ sh.val < 2 ^ UScalarTy.Usize.numBits := Nat.pow_lt_pow_right (by decide) hsh_lt
    change (1 * 2 ^ sh.val) % 2 ^ UScalarTy.Usize.numBits = 2 ^ sh.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt hp]
  have h13' : 13 ≤ sh.val := by rw [hsh_nat]; exact h13
  have h17' : sh.val ≤ 17 := by rw [hsh_nat]; exact h17
  have hmod1024 : out.val % 1024 = 0 := by
    rw [hout_eq, show sh.val = (sh.val - 10) + 10 by omega, Nat.pow_add,
        show (2 : Nat) ^ 10 = 1024 by decide, Nat.mul_mod_left]
  have hlo_out : 8192 ≤ out.val := by
    rw [hout_eq]; exact le_trans (by decide : 8192 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) h13')
  have hhi_out : out.val ≤ 131072 := by
    rw [hout_eq]; exact le_trans (Nat.pow_le_pow_right (by decide) h17') (by decide : 2 ^ 17 ≤ 131072)
  have hstep : (massert (threads > 0#usize) = ok ()) ∧ (remaining / threads = ok q) :=
    ⟨by simp [massert, hgt0], hq⟩
  refine ⟨out, sh.val, ?_, h13', h17', hout_eq, hlo_out, hhi_out, hmod1024, ?_, ?_⟩
  · simp only [lanes.next_piece_len, hstep, min_piece_len_const, max_piece_len_const,
               hwant_ok, Std.lift, And.intro hb1_ok hb1_w, And.intro hsh_ok hsh_w,
               And.intro hout_ok (congrArg ok hout_w), bind_ok]
  · rw [← hqv, ← hwant_v, hout_eq, hsh_nat]; exact hge_pow
  · rw [← hqv, ← hwant_v, hout_eq, hsh_nat]
    rw [Nat.pow_succ, Nat.mul_comm] at hlt_pow; exact hlt_pow

/-- **Theorem (`ThreadsVerify.next_piece_len_zero_threads_refused`):** Calling
    `lanes::next_piece_len` with `threads = 0` fails cleanly in both `dev`
    (`assertionFailure`) and `release` (`divisionByZero`), never returning `ok`. -/
theorem next_piece_len_zero_threads_refused [ThreadsRuntime] (remaining : Usize) :
    ∃ err : Error, lanes.next_piece_len remaining 0#usize = fail err := by
  have hfail : (massert (0#usize > 0#usize) = fail .assertionFailure) ∧
      (remaining / 0#usize = fail .divisionByZero) :=
    ⟨by simp [massert], by simp [HDiv.hDiv, UScalar.div]⟩
  simp only [lanes.next_piece_len, hfail, bind_fail]
  exact ⟨_, rfl⟩

end ThreadsVerify
