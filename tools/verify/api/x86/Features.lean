import Api.Funs
import Checked

/-! Universal symbolic verification of x86-64's CPUID/XCR0 feature-licensing
    lattice (`src/platform.rs`) over ALL `2^{129}` possible `CpuWords` inputs,
    valid in both `dev` (checked shifts/adds) and `release` (wrapping). -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace X86Features

def hasBit (w : U32) (n : Nat) : Bool := w.bv.getLsbD n

private theorem u32_eq_of_bv {a b : U32} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

private theorem shl_1_u32 (k : U32) (hk : k.val < 32) :
    (1#u32 <<< k = ok (⟨BitVec.ofNat 32 (2 ^ k.val)⟩ : U32)) ∧
    (Std.U32.wrapping_shl 1#u32 k = (⟨BitVec.ofNat 32 (2 ^ k.val)⟩ : U32)) := by
  obtain ⟨r, hr, _, hbv⟩ := succeeds (UScalar.ShiftLeft_spec 1#u32 k _ (by rw [UScalarTy.U32_numBits_eq]; exact hk) rfl)
  have hrbv : r.bv = BitVec.ofNat 32 (2 ^ k.val) := by
    rw [hbv]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hreq : r = (⟨BitVec.ofNat 32 (2 ^ k.val)⟩ : U32) := u32_eq_of_bv hrbv
  have hw : Std.U32.wrapping_shl 1#u32 k = (⟨BitVec.ofNat 32 (2 ^ k.val)⟩ : U32) := by
    apply u32_eq_of_bv
    rw [U32.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hk]
    exact hbv.symm.trans hrbv
  exact ⟨hreq ▸ hr, hw⟩

private theorem shr_u32 (a k : U32) (hk : k.val < 32) :
    ∃ r : U32, (a >>> k = ok r ∧ Std.U32.wrapping_shr a k = r) ∧ r.val = a.val / 2 ^ k.val := by
  obtain ⟨r, hr, hval, hbv⟩ := succeeds (UScalar.ShiftRight_spec a k (by rw [UScalarTy.U32_numBits_eq]; exact hk))
  have hw : Std.U32.wrapping_shr a k = r := by
    apply u32_eq_of_bv
    rw [U32.wrapping_shr_bv_eq, Nat.mod_eq_of_lt hk]
    exact hbv.symm
  exact ⟨r, ⟨hr, hw⟩, by rw [hval, Nat.shiftRight_eq_div_pow]⟩

private theorem and_mask_iff (w m : U32) :
    (w &&& m = m) ↔ ∀ i : Nat, i < 32 → m.bv.getLsbD i = true → w.bv.getLsbD i = true := by
  constructor
  · intro h i _ hm
    have hb := congrArg (fun x : U32 => x.bv.getLsbD i) h
    simp only [UScalar.bv_and, BitVec.getLsbD_and, hm, Bool.and_true] at hb
    exact hb
  · intro hall
    apply u32_eq_of_bv; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UScalar.bv_and, BitVec.getLsbD_and]
    cases hm : m.bv.getLsbD i
    · simp
    · simp [hall i hi hm]

private theorem mask_decide {w m : U32} {b : Bool}
    (h : (∀ i : Nat, i < 32 → m.bv.getLsbD i = true → w.bv.getLsbD i = true) ↔ b = true) :
    decide (w &&& m = m) = b := by
  have heq : (w &&& m = m) ↔ b = true := (and_mask_iff w m).trans h
  cases b
  · simp [heq]
  · simp [heq]

private theorem lt32_cases (i : Nat) (hi : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega

private theorem avx_mask (ecx : U32) :
    decide (ecx &&& 0x1c000000#u32 = 0x1c000000#u32) =
      (hasBit ecx 26 && hasBit ecx 27 && hasBit ecx 28) := by
  apply mask_decide; constructor
  · intro h; simp [hasBit, h 26 (by decide) rfl, h 27 (by decide) rfl, h 28 (by decide) rfl]
  · intro h i hi hm
    simp only [Bool.and_eq_true, hasBit] at h
    rcases lt32_cases i hi with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact h.1.1 | exact h.1.2 | exact h.2 | exact absurd hm (by decide)

theorem os_saves_avx_spec (ecx : U32) :
    platform.os_saves_avx ecx = ok (hasBit ecx 26 && hasBit ecx 27 && hasBit ecx 28) := by
  unfold platform.os_saves_avx
  have s26 := shl_1_u32 26#u32 (by decide)
  have s27 := shl_1_u32 27#u32 (by decide)
  have s28 := shl_1_u32 28#u32 (by decide)
  simp only [s26, s27, s28, Std.lift, bind_ok]
  exact congrArg ok (avx_mask ecx)

theorem cpuid_has_leaf_spec (max_leaf leaf : U32) :
    platform.cpuid_has_leaf max_leaf leaf = ok (decide (leaf.val ≤ max_leaf.val)) := by
  unfold platform.cpuid_has_leaf; simp [UScalar.le_equiv]

theorem wide_cpu_spec (amd : Bool) (fam : U32) :
    platform.wide_cpu amd fam = ok (amd && decide (26 ≤ fam.val)) := by
  unfold platform.wide_cpu; cases amd <;> simp [UScalar.le_equiv]

def familyVal (eax : U32) : Nat :=
  let base := (eax.val / 2^8) % 16
  if base = 15 then base + (eax.val / 2^20) % 256 else base

theorem family_spec (eax : U32) :
    ∃ r : U32, platform.family eax = ok r ∧ r.val = familyVal eax := by
  obtain ⟨r8, h8, hr8⟩ := shr_u32 eax 8#u32 (by decide)
  obtain ⟨r20, h20, hr20⟩ := shr_u32 eax 20#u32 (by decide)
  have hbase : (r8 &&& 15#u32).val = (eax.val / 2^8) % 16 := by
    change (r8.bv &&& 15#32).toNat = _
    rw [BitVec.toNat_and, show (15#32).toNat = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact congrArg (· % 16) hr8
  have hext : (r20 &&& 255#u32).val = (eax.val / 2^20) % 256 := by
    change (r20.bv &&& 255#32).toNat = _
    rw [BitVec.toNat_and, show (255#32).toNat = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact congrArg (· % 256) hr20
  unfold platform.family familyVal
  simp only [h8, h20, Std.lift, bind_ok]
  by_cases h15 : (r8 &&& 15#u32) = 15#u32
  · have h15n : (eax.val / 2^8) % 16 = 15 := by rw [← hbase, h15]; rfl
    have hlt : (r8 &&& 15#u32).val + (r20 &&& 255#u32).val ≤ UScalar.max .U32 := by
      rw [hbase, hext, UScalar.max, UScalarTy.U32_numBits_eq]; omega
    obtain ⟨sum, hsum, hsumv⟩ := succeeds (UScalar.add_spec (x := r8 &&& 15#u32) (y := r20 &&& 255#u32) hlt)
    have hwrap : ok (Std.U32.wrapping_add (r8 &&& 15#u32) (r20 &&& 255#u32)) = ok sum := by
      apply congrArg ok; apply UScalar.eq_of_val_eq
      rw [hsumv, U32.wrapping_add_val_eq, UScalar.size, UScalarTy.U32_numBits_eq,
        Nat.mod_eq_of_lt (by rw [hbase, hext]; omega)]
    rw [h15] at hsum hwrap
    refine ⟨sum, ?_, ?_⟩
    · simp only [h15, ↓reduceIte, And.intro hsum hwrap]
    · simp only [h15n, ↓reduceIte, hsumv, hbase, hext]
  · have h15n : (eax.val / 2^8) % 16 ≠ 15 := fun e =>
      h15 (UScalar.eq_of_val_eq (by rw [hbase, e]; rfl))
    refine ⟨r8 &&& 15#u32, by simp only [h15, ↓reduceIte], by simp only [h15n, ↓reduceIte, hbase]⟩

def expectedFeatures (w : platform.CpuWords) : U8 :=
  let sse41 := hasBit w.leaf1_ecx 9 && hasBit w.leaf1_ecx 19
  let avx := hasBit w.leaf1_ecx 26 && hasBit w.leaf1_ecx 27 && hasBit w.leaf1_ecx 28
  let avx2 := sse41 && avx && hasBit w.xcr0 1 && hasBit w.xcr0 2 && hasBit w.leaf7_ebx 5
  let avx512 := avx2 && hasBit w.xcr0 5 && hasBit w.xcr0 6 && hasBit w.xcr0 7 &&
                hasBit w.leaf7_ebx 16 && hasBit w.leaf7_ebx 31
  let wide := avx512 && w.amd && decide (26 ≤ familyVal w.leaf1_eax)
  128#u8 ||| (if sse41 then 2#u8 else 0#u8) ||| (if avx2 then 4#u8 else 0#u8) |||
    (if avx512 then 8#u8 else 0#u8) ||| (if wide then 16#u8 else 0#u8)

private theorem sse41_mask (w : U32) :
    decide (w &&& 0x00080200#u32 = 0x00080200#u32) = (hasBit w 9 && hasBit w 19) := by
  apply mask_decide; constructor
  · intro h; simp [hasBit, h 9 (by decide) rfl, h 19 (by decide) rfl]
  · intro h i hi hm; simp only [Bool.and_eq_true, hasBit] at h
    rcases lt32_cases i hi with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact h.1 | exact h.2 | exact absurd hm (by decide)

private theorem ymm_mask (w : U32) :
    decide (w &&& 6#u32 = 6#u32) = (hasBit w 1 && hasBit w 2) := by
  apply mask_decide; constructor
  · intro h; simp [hasBit, h 1 (by decide) rfl, h 2 (by decide) rfl]
  · intro h i hi hm; simp only [Bool.and_eq_true, hasBit] at h
    rcases lt32_cases i hi with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact h.1 | exact h.2 | exact absurd hm (by decide)

private theorem fvl_mask (w : U32) :
    decide (w &&& 0x80010000#u32 = 0x80010000#u32) = (hasBit w 16 && hasBit w 31) := by
  apply mask_decide; constructor
  · intro h; simp [hasBit, h 16 (by decide) rfl, h 31 (by decide) rfl]
  · intro h i hi hm; simp only [Bool.and_eq_true, hasBit] at h
    rcases lt32_cases i hi with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact h.1 | exact h.2 | exact absurd hm (by decide)

private theorem zmm_mask (w : U32) :
    decide (w &&& 230#u32 = 230#u32) =
      (hasBit w 1 && hasBit w 2 && hasBit w 5 && hasBit w 6 && hasBit w 7) := by
  apply mask_decide; constructor
  · intro h
    simp [hasBit, h 1 (by decide) rfl, h 2 (by decide) rfl, h 5 (by decide) rfl,
      h 6 (by decide) rfl, h 7 (by decide) rfl]
  · intro h i hi hm; simp only [Bool.and_eq_true, hasBit] at h
    rcases lt32_cases i hi with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact h.1.1.1.1 | exact h.1.1.1.2 | exact h.1.1.2 | exact h.1.2 | exact h.2 | exact absurd hm (by decide)

private theorem bit5_mask (w : U32) :
    (w &&& 32#u32 != 0#u32) = hasBit w 5 := by
  have h1 : decide (w &&& 32#u32 = 32#u32) = hasBit w 5 := by
    apply mask_decide; constructor
    · intro h; exact h 5 (by decide) rfl
    · intro h i hi hm
      rcases lt32_cases i hi with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact h | exact absurd hm (by decide)
  cases hb : hasBit w 5
  · have hz : w &&& 32#u32 = 0#u32 := by
      apply u32_eq_of_bv; apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases lt32_cases i hi with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals (simp [hasBit] at hb; simp [hb])
    simp [hz]
  · rw [hb] at h1
    have h32 : w &&& 32#u32 = 32#u32 := of_decide_eq_true h1
    rw [h32]; decide

/-- **Universal CPUID/XCR0 Feature-Lattice Theorem:** For ALL `2^{129}`
    possible `CpuWords`, `platform::features_of` succeeds and equals the exact
    prerequisite lattice `expectedFeatures w`. -/
theorem features_of_spec (w : platform.CpuWords) :
    platform.features_of w = ok (expectedFeatures w) := by
  unfold platform.features_of expectedFeatures
  have s9 := shl_1_u32 9#u32 (by decide)
  have s19 := shl_1_u32 19#u32 (by decide)
  have s5 := shl_1_u32 5#u32 (by decide)
  have s16 := shl_1_u32 16#u32 (by decide)
  have s31 := shl_1_u32 31#u32 (by decide)
  obtain ⟨fam, hfam, hfamv⟩ := family_spec w.leaf1_eax
  simp only [s9, s19, s5, s16, s31, os_saves_avx_spec, hfam, wide_cpu_spec, hfamv,
    Std.lift, bind_ok, platform.x86_bits.READ, platform.x86_bits.SSE41,
    platform.x86_bits.AVX2, platform.x86_bits.AVX512, platform.x86_bits.WIDE]
  have hsse := sse41_mask w.leaf1_ecx
  have hymm := ymm_mask w.xcr0
  have hzmm := zmm_mask w.xcr0
  have hfvl := fvl_mask w.leaf7_ebx
  have hb5 := bit5_mask w.leaf7_ebx
  have c1 : ((⟨BitVec.ofNat 32 (2 ^ (9#u32).val)⟩ : U32) ||| (⟨BitVec.ofNat 32 (2 ^ (19#u32).val)⟩ : U32)) = 0x00080200#u32 := rfl
  have c2 : (⟨BitVec.ofNat 32 (2 ^ (5#u32).val)⟩ : U32) = 32#u32 := rfl
  have c3 : ((⟨BitVec.ofNat 32 (2 ^ (16#u32).val)⟩ : U32) ||| (⟨BitVec.ofNat 32 (2 ^ (31#u32).val)⟩ : U32)) = 0x80010000#u32 := rfl
  rw [c1, c2, c3, hb5]
  cases e_sse : (hasBit w.leaf1_ecx 9 && hasBit w.leaf1_ecx 19) <;>
    cases e_avx : (hasBit w.leaf1_ecx 26 && hasBit w.leaf1_ecx 27 && hasBit w.leaf1_ecx 28) <;>
    cases e_ymm : (hasBit w.xcr0 1 && hasBit w.xcr0 2) <;>
    cases e_b5 : hasBit w.leaf7_ebx 5 <;>
    cases e_zmm : (hasBit w.xcr0 5 && hasBit w.xcr0 6 && hasBit w.xcr0 7) <;>
    cases e_fvl : (hasBit w.leaf7_ebx 16 && hasBit w.leaf7_ebx 31) <;>
    cases e_wide : (w.amd && decide (26 ≤ familyVal w.leaf1_eax)) <;>
    simp_all only [Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, ↓reduceIte, bind_ok]
  all_goals rfl

/-- **Lattice Soundness Corollary:** `features_of` always sets `READ`, and
    strictly enforces `WIDE → AVX512 → AVX2 → SSE41` plus full OS `XCR0`
    register-save bits before licensing `AVX2` or `AVX512`. -/
theorem features_of_lattice_sound (w : platform.CpuWords) :
    let f := expectedFeatures w
    (f &&& 128#u8 = 128#u8) ∧
    (f &&& 16#u8 ≠ 0#u8 → f &&& 8#u8 ≠ 0#u8 ∧ w.amd = true ∧ 26 ≤ familyVal w.leaf1_eax) ∧
    (f &&& 8#u8 ≠ 0#u8 → f &&& 4#u8 ≠ 0#u8 ∧ hasBit w.xcr0 5 = true ∧ hasBit w.xcr0 6 = true ∧
      hasBit w.xcr0 7 = true ∧ hasBit w.leaf7_ebx 16 = true ∧ hasBit w.leaf7_ebx 31 = true) ∧
    (f &&& 4#u8 ≠ 0#u8 → f &&& 2#u8 ≠ 0#u8 ∧ hasBit w.leaf1_ecx 26 = true ∧
      hasBit w.leaf1_ecx 27 = true ∧ hasBit w.leaf1_ecx 28 = true ∧
      hasBit w.xcr0 1 = true ∧ hasBit w.xcr0 2 = true ∧ hasBit w.leaf7_ebx 5 = true) := by
  dsimp only [expectedFeatures]
  set b_sse := hasBit w.leaf1_ecx 9 && hasBit w.leaf1_ecx 19
  set b_avx := hasBit w.leaf1_ecx 26 && hasBit w.leaf1_ecx 27 && hasBit w.leaf1_ecx 28
  set b_avx2 := b_sse && b_avx && hasBit w.xcr0 1 && hasBit w.xcr0 2 && hasBit w.leaf7_ebx 5
  set b_avx512 := b_avx2 && hasBit w.xcr0 5 && hasBit w.xcr0 6 && hasBit w.xcr0 7 &&
                  hasBit w.leaf7_ebx 16 && hasBit w.leaf7_ebx 31
  set b_wide := b_avx512 && w.amd && decide (26 ≤ familyVal w.leaf1_eax)
  have h1 : b_wide = true → b_avx512 = true ∧ w.amd = true ∧ 26 ≤ familyVal w.leaf1_eax := by
    intro h; simp only [b_wide, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have h2 : b_avx512 = true → b_avx2 = true ∧ hasBit w.xcr0 5 = true ∧ hasBit w.xcr0 6 = true ∧
      hasBit w.xcr0 7 = true ∧ hasBit w.leaf7_ebx 16 = true ∧ hasBit w.leaf7_ebx 31 = true := by
    intro h; simp only [b_avx512, Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have h3 : b_avx2 = true → b_sse = true ∧ hasBit w.leaf1_ecx 26 = true ∧ hasBit w.leaf1_ecx 27 = true ∧
      hasBit w.leaf1_ecx 28 = true ∧ hasBit w.xcr0 1 = true ∧ hasBit w.xcr0 2 = true ∧
      hasBit w.leaf7_ebx 5 = true := by
    intro h; simp only [b_avx2, b_avx, Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2.1.1, h.1.1.1.2.1.2, h.1.1.1.2.2, h.1.1.2, h.1.2, h.2⟩
  cases hsse : b_sse <;> cases havx2 : b_avx2 <;> cases havx512 : b_avx512 <;> cases hwide : b_wide <;> (
    first
    | (have := (h1 hwide).1; rw [havx512] at this; exact Bool.noConfusion this)
    | (have := (h2 havx512).1; rw [havx2] at this; exact Bool.noConfusion this)
    | (have := (h3 havx2).1; rw [hsse] at this; exact Bool.noConfusion this)
    | (refine ⟨by decide, ?_, ?_, ?_⟩
       · intro h; first | exact absurd h (by decide) | exact ⟨by decide, (h1 hwide).2⟩
       · intro h; first | exact absurd h (by decide) | exact ⟨by decide, (h2 havx512).2⟩
       · intro h; first | exact absurd h (by decide) | exact ⟨by decide, (h3 havx2).2⟩))

theorem x86_platform_spec (avx512 avx2 sse41 : Bool) :
    platform.x86_platform avx512 avx2 sse41 = ok (
      if !sse41 then none
      else if !avx2 then some platform.Platform.SSE41
      else if !avx512 then some platform.Platform.AVX2
      else some platform.Platform.AVX512) := by
  unfold platform.x86_platform
  cases sse41 <;> cases avx2 <;> cases avx512 <;> rfl
end X86Features
