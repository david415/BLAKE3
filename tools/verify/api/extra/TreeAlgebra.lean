import Contract

/-! Proofs for the parallel Merkle-tree coordinate and right-edge algebra in
    `src/throughput.rs`:
    - `throughput::level_of` (exact power-of-two chunk height and refusal)
    - `throughput::place` & `throughput::subtree_place` (exact packing & length check)
    - `throughput::half_places` & `Cv::halves_bytes` (exact parallel-pool sibling guard)
    - `Cv::{as_bytes, level, index}` & `LastCv::{as_bytes, first_chunk, len}`
    - `TreeHasher::last_parent_cv` (exact right-edge sibling merge against C2SP `Blake3.parentNode`) -/
open Aeneas Aeneas.Std Result extra_api Checked
namespace ExtraVerify

private theorem max_level_eq : throughput.MAX_LEVEL = 53#u32 := by
  unfold throughput.MAX_LEVEL; rfl

private theorem level_shift_eq : throughput.LEVEL_SHIFT = 56#u32 := by
  unfold throughput.LEVEL_SHIFT; rfl

private theorem chunk_const : throughput.CHUNK = ok 1024#u64 := by
  unfold throughput.CHUNK CHUNK_LEN
  congr 1; apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  change 1024 % 2 ^ 64 = 1024; decide

private def mask56 : U64 := UScalar.ofNatCore (2 ^ 56 - 1) (by rw [UScalarTy.U64_numBits_eq]; decide)

private theorem index_mask_const : throughput.INDEX_MASK = ok mask56 := by
  unfold throughput.INDEX_MASK throughput.LEVEL_SHIFT
  obtain ⟨a, ha, hav, _⟩ := Checked.succeeds (U64.ShiftLeft_spec 1#u64 56#u32 (by decide))
  have ha_eq : a = UScalar.ofNatCore (2 ^ 56) (by rw [UScalarTy.U64_numBits_eq]; decide) := by
    apply UScalar.eq_of_val_eq
    simpa [U64.size, U64.numBits, UScalarTy.U64_numBits_eq] using hav
  rw [ha, ha_eq, bind_ok]
  obtain ⟨b, hb, hbv, _⟩ := Checked.succeeds (UScalar.sub_spec
    (x := UScalar.ofNatCore (2 ^ 56) (by rw [UScalarTy.U64_numBits_eq]; decide))
    (y := 1#u64) (by decide))
  rw [hb]; congr 1; apply UScalar.eq_of_val_eq
  simpa [mask56] using hbv

private theorem u64_rem_1024 (x : U64) :
    ∃ r : U64, x % 1024#u64 = ok r ∧ r.val = x.val % 1024 := by
  obtain ⟨r, hr, hv⟩ := Checked.succeeds (UScalar.rem_spec (x := x) (y := 1024#u64) (by decide))
  exact ⟨r, hr, by simpa using hv⟩

private theorem u64_div_1024 (x : U64) :
    ∃ q : U64, x / 1024#u64 = ok q ∧ q.val = x.val / 1024 := by
  obtain ⟨q, hq, hv⟩ := UScalar.div_spec x (by decide : (1024#u64).val ≠ 0)
  exact ⟨q, hq, by simpa using hv⟩

private theorem u64_and_mask (x : U64) (m : Nat) (hm : m < 64) :
    (x.bv &&& BitVec.ofNat 64 (2 ^ m - 1)).toNat = x.val % 2 ^ m := by
  have hlt : 2 ^ m - 1 < 2 ^ 64 := by
    have : 2 ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Nat.and_two_pow_sub_one_eq_mod x.val m

/-- **Theorem (`ExtraVerify.level_of_exact`):** For every `k ≤ 53` and
    `len.val = 1024 * 2^k`, `throughput::level_of len = ok k`. -/
theorem level_of_exact [ExtraRuntime] (len : U64) (k : Nat) (hk : k ≤ 53)
    (hlen : len.val = 1024 * 2 ^ k) :
    ∃ out : U32, throughput.level_of len = ok out ∧ out.val = k := by
  have hge : len >= 1024#u64 := by
    change (1024#u64).val ≤ len.val
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hlen]; change 1024 ≤ 1024 * 2 ^ k; omega
  obtain ⟨r, hr, hrv⟩ := u64_rem_1024 len
  have hr0 : r = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hrv, hlen, Nat.mul_mod_right]; rfl
  obtain ⟨q, hq, hqv⟩ := u64_div_1024 len
  have hqval : q.val = 2 ^ k := by
    rw [hqv, hlen, Nat.mul_div_cancel_left _ (by decide)]
  have hpow : q.val.isPowerOfTwo = true := by
    rw [hqval, Nat.isPowerOfTwo]; simp
  have hqpos : 0 < q.val := by rw [hqval]; exact Nat.two_pow_pos k
  have hqnz : q.bv ≠ 0 := by
    intro e; change 0 < q.bv.toNat at hqpos; rw [e] at hqpos; exact Nat.lt_irrefl _ hqpos
  have hone := BitVec.getLsbD_true_ctz_of_ne_zero hqnz
  change q.val.testBit q.bv.ctz.toNat = true at hone
  rw [hqval, Nat.testBit_two_pow, decide_eq_true_eq] at hone
  refine ⟨⟨BitVec.ofNat 32 q.bv.ctz.toNat⟩, ?_, ?_⟩
  · simp only [throughput.level_of, chunk_const, hge, massert, ↓reduceIte, hr, hr0, hq,
               core.num.U64.is_power_of_two, UScalar.is_power_of_two, hpow,
               core.num.U64.trailing_zeros, bind_ok]
    simp
  · change (BitVec.ofNat 32 q.bv.ctz.toNat).toNat = k
    rw [← hone, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- **Theorem (`ExtraVerify.level_of_refuses`):** `throughput::level_of` fails
    with `assertionFailure` on any `len` that is `< 1024`, not a multiple of
    `1024`, or whose chunk count is not a power of two. -/
theorem level_of_refuses [ExtraRuntime] (len : U64)
    (hbad : len.val < 1024 ∨ len.val % 1024 ≠ 0 ∨ (len.val / 1024).isPowerOfTwo = false) :
    throughput.level_of len = fail .assertionFailure := by
  by_cases h1 : len.val < 1024
  · have hnge : ¬ (len >= 1024#u64) := by
      change ¬ ((1024#u64).val ≤ len.val); change ¬ (1024 ≤ len.val); omega
    simp only [throughput.level_of, chunk_const, massert, hnge, ↓reduceIte, bind_ok, bind_fail]
  · have hge : len >= 1024#u64 := by
      change (1024#u64).val ≤ len.val; change 1024 ≤ len.val; omega
    obtain ⟨r, hr, hrv⟩ := u64_rem_1024 len
    by_cases h2 : len.val % 1024 ≠ 0
    · have hrne : r ≠ 0#u64 := fun h => h2 (by rw [← hrv, h]; rfl)
      simp only [throughput.level_of, chunk_const, massert, hge, hr, hrne, ↓reduceIte,
                 bind_ok, bind_fail]
    · have hr0 : r = 0#u64 := by
        apply UScalar.eq_of_val_eq
        have : len.val % 1024 = 0 := Classical.byContradiction h2
        rw [hrv, this]; rfl
      have h3 : (len.val / 1024).isPowerOfTwo = false := by rcases hbad with h | h | h <;> tauto
      obtain ⟨q, hq, hqv⟩ := u64_div_1024 len
      have hnp : q.val.isPowerOfTwo = false := by rw [hqv]; exact h3
      have check : core.num.U64.is_power_of_two q = ok false := by
        simp [core.num.U64.is_power_of_two, UScalar.is_power_of_two, hnp]
      simp only [throughput.level_of, chunk_const, massert, hge, hr, hr0, hq, check,
                 Bool.false_eq_true, ↓reduceIte, bind_ok, bind_fail]

/-- Canonical packed coordinate `((level + 1) << 56) + index` as a natural number. -/
def placeNat (level index : Nat) : Nat := (level + 1) * 2 ^ 56 + index

/-- Valid whole-subtree coordinate: `level ≤ 53` and `index < (2^64 - 1) / 2^(level + 10)`. -/
def ValidPlace (level index : Nat) : Prop :=
  level ≤ 53 ∧ index < (2 ^ 64 - 1) / 2 ^ (level + 10)

theorem validPlace_index_lt (l i : Nat) (h : ValidPlace l i) : i < 2 ^ 54 := by
  have h1 : 2 ^ 10 ≤ 2 ^ (l + 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 ^ 64 - 1) / 2 ^ (l + 10) ≤ (2 ^ 64 - 1) / 2 ^ 10 :=
    Nat.div_le_div_left h1 (by decide)
  have h3 : (2 ^ 64 - 1) / 2 ^ 10 < 2 ^ 54 := by decide
  have hi := h.2
  omega

/-- **Theorem (`ExtraVerify.place_exact`):** For every valid `(level, index)`,
    `throughput::place` succeeds (identically in `dev` and `release`) with
    `((level + 1) << 56) + index ≠ 0`. -/
theorem place_exact [ExtraRuntime] (level : U32) (index : U64)
    (hv : ValidPlace level.val index.val) :
    ∃ p : U64, throughput.place level index = ok p ∧
      p.val = placeNat level.val index.val ∧ p ≠ 0#u64 := by
  have hle : level <= throughput.MAX_LEVEL := by
    rw [max_level_eq]; change level.val ≤ (53#u32).val; exact hv.1
  obtain ⟨s, ⟨hs_ok, _, hs_w⟩, hs_v⟩ := add_u32_both level 10#u32 (by have := hv.1; change level.val + 10 < _; omega)
  have hs_lt : s.val < 64 := by rw [hs_v]; have := hv.1; change level.val + 10 < 64; omega
  obtain ⟨lim, ⟨hlim_ok, _, hlim_w⟩, hlim_v⟩ := shr_u64_both core.num.U64.MAX s hs_lt
  have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
  have hlim_eq : lim.val = (2 ^ 64 - 1) / 2 ^ (level.val + 10) := by
    rw [hlim_v, hmax, hs_v]; rfl
  have hidx_lt : index < lim := by
    change index.val < lim.val; rw [hlim_eq]; exact hv.2
  have hcast : (UScalar.cast .U64 level).val = level.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := hv.1; omega)
  obtain ⟨l1, ⟨hl1_ok, _, hl1_w⟩, hl1_v⟩ := add_u64_both (UScalar.cast .U64 level) 1#u64
    (by rw [hcast]; have := hv.1; change level.val + 1 < _; omega)
  obtain ⟨sh, ⟨hsh_ok, _, hsh_w⟩, hsh_v⟩ := shl_u64_both l1 throughput.LEVEL_SHIFT (by rw [level_shift_eq]; decide)
  have hsh_eq : sh.val = (level.val + 1) * 2 ^ 56 := by
    rw [hsh_v, hl1_v, hcast, level_shift_eq]
    change ((level.val + 1) * 2 ^ 56) % 2 ^ 64 = (level.val + 1) * 2 ^ 56
    exact Nat.mod_eq_of_lt (by have := hv.1; omega)
  have hi_lt : index.val < 2 ^ 54 := validPlace_index_lt level.val index.val hv
  obtain ⟨p, ⟨hp_ok, _, hp_w⟩, hp_v⟩ := add_u64_both sh index
    (by rw [hsh_eq]; have := hv.1; omega)
  have hp_nat : p.val = placeNat level.val index.val := by
    rw [hp_v, hsh_eq]; rfl
  have hp_nz : p ≠ 0#u64 := by
    intro h0
    have : p.val = 0 := by rw [h0]; rfl
    rw [hp_nat, placeNat] at this; omega
  refine ⟨p, ?_, hp_nat, hp_nz⟩
  simp only [throughput.place, massert, hle, ↓reduceIte, Std.lift,
             And.intro hs_ok hs_w, And.intro hlim_ok hlim_w, hidx_lt,
             And.intro hl1_ok hl1_w, And.intro hsh_ok hsh_w,
             And.intro hp_ok hp_w, bind_ok]

/-- **Theorem (`ExtraVerify.place_invalid`):** `throughput::place` fails with
    `assertionFailure` whenever `level > 53` or `index ≥ (2^64 - 1) / 2^(level + 10)`. -/
theorem place_invalid [ExtraRuntime] (level : U32) (index : U64)
    (hbad : ¬ ValidPlace level.val index.val) :
    throughput.place level index = fail .assertionFailure := by
  by_cases h1 : level.val ≤ 53
  · have hle : level <= throughput.MAX_LEVEL := by
      rw [max_level_eq]; change level.val ≤ (53#u32).val; exact h1
    obtain ⟨s, ⟨hs_ok, _, hs_w⟩, hs_v⟩ := add_u32_both level 10#u32 (by change level.val + 10 < _; omega)
    have hs_lt : s.val < 64 := by rw [hs_v]; change level.val + 10 < 64; omega
    obtain ⟨lim, ⟨hlim_ok, _, hlim_w⟩, hlim_v⟩ := shr_u64_both core.num.U64.MAX s hs_lt
    have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
    have hlim_eq : lim.val = (2 ^ 64 - 1) / 2 ^ (level.val + 10) := by
      rw [hlim_v, hmax, hs_v]; rfl
    have hnlt : ¬ (index < lim) := by
      change ¬ (index.val < lim.val); rw [hlim_eq]
      intro hlt; exact hbad ⟨h1, hlt⟩
    simp only [throughput.place, massert, hle, ↓reduceIte, Std.lift,
               And.intro hs_ok hs_w, And.intro hlim_ok hlim_w, hnlt, bind_ok, bind_fail]
  · have hnle : ¬ (level <= throughput.MAX_LEVEL) := by
      rw [max_level_eq]; change ¬ (level.val ≤ (53#u32).val); exact h1
    simp only [throughput.place, massert, hnle, ↓reduceIte, bind_fail]

/-- **Theorem (`ExtraVerify.subtree_place_exact`):** `throughput::subtree_place`
    returns `place level index` iff `(level, index)` is valid AND
    `len = 1024 * 2^level`. -/
theorem subtree_place_exact [ExtraRuntime] (level : U32) (index : U64) (len : Usize)
    (hv : ValidPlace level.val index.val) (hlen : len.val = 1024 * 2 ^ level.val) :
    ∃ p : U64, throughput.subtree_place level index len = ok p ∧
      p.val = placeNat level.val index.val := by
  obtain ⟨p, hp, hpv, _⟩ := place_exact level index hv
  obtain ⟨sz, ⟨hsz_ok, _, hsz_w⟩, hsz_v⟩ := shl_u64_both 1024#u64 level (by have := hv.1; omega)
  have hlt64 : 1024 * 2 ^ level.val < 2 ^ 64 := by
    have : 2 ^ level.val ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hv.1
    omega
  have hsz_eq : sz.val = 1024 * 2 ^ level.val := by
    rw [hsz_v]; change (1024 * 2 ^ level.val) % 2 ^ 64 = 1024 * 2 ^ level.val
    exact Nat.mod_eq_of_lt hlt64
  have hcast : UScalar.cast .U64 len = sz := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hsz_eq, hlen, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt hlt64
  refine ⟨p, ?_, hpv⟩
  simp only [throughput.subtree_place, hp, Std.lift, chunk_const,
             And.intro hsz_ok hsz_w, hcast, ↓reduceIte, bind_ok]

/-- **Theorem (`ExtraVerify.subtree_place_refuses_bad_len`):** For a valid
    `(level, index)`, any `len ≠ 1024 * 2^level` is rejected with `fail .panic`. -/
theorem subtree_place_refuses_bad_len [ExtraRuntime] (level : U32) (index : U64) (len : Usize)
    (hv : ValidPlace level.val index.val) (hbad : len.val ≠ 1024 * 2 ^ level.val) :
    throughput.subtree_place level index len = fail .panic := by
  obtain ⟨p, hp, _, _⟩ := place_exact level index hv
  obtain ⟨sz, ⟨hsz_ok, _, hsz_w⟩, hsz_v⟩ := shl_u64_both 1024#u64 level (by have := hv.1; omega)
  have hlt64 : 1024 * 2 ^ level.val < 2 ^ 64 := by
    have : 2 ^ level.val ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hv.1
    omega
  have hsz_eq : sz.val = 1024 * 2 ^ level.val := by
    rw [hsz_v]; change (1024 * 2 ^ level.val) % 2 ^ 64 = 1024 * 2 ^ level.val
    exact Nat.mod_eq_of_lt hlt64
  have hlen_lt : len.val < 2 ^ 64 := by
    have h := len.hBounds
    rw [UScalarTy.Usize_numBits_eq] at h
    rcases System.Platform.numBits_eq with h32 | h64
    · rw [h32] at h; omega
    · rw [h64] at h; omega
  have hne : UScalar.cast .U64 len ≠ sz := by
    intro heq; apply hbad
    have := congrArg UScalar.val heq
    rw [UScalar.cast_val_eq, hsz_eq, UScalarTy.U64_numBits_eq,
        Nat.mod_eq_of_lt hlen_lt] at this
    exact this
  simp only [throughput.subtree_place, hp, Std.lift, chunk_const,
             And.intro hsz_ok hsz_w, hne, ↓reduceIte,
             extra_api.core.fmt.rt.Argument.new_display, extra_api.core.fmt.Arguments.new, bind_ok]

/-- **Theorem (`ExtraVerify.half_places_exact`):** For any valid `(level, index)`
    with `level ≥ 1`, `throughput::half_places` returns the exact two child
    places `[place (level - 1) (2 * index), place (level - 1) (2 * index + 1)]`. -/
theorem half_places_exact [ExtraRuntime] (level : U32) (index : U64)
    (hpos : 1 ≤ level.val) (hv : ValidPlace level.val index.val) :
    ∃ a b : U64,
      throughput.half_places level index = ok (Std.Array.make 2#usize [a, b]) ∧
      a.val = placeNat (level.val - 1) (2 * index.val) ∧
      b.val = placeNat (level.val - 1) (2 * index.val + 1) := by
  have hi_lt : index.val < 2 ^ 54 := validPlace_index_lt level.val index.val hv
  have hcast : (UScalar.cast .U64 level).val = level.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := hv.1; omega)
  obtain ⟨sh, ⟨hsh_ok, _, hsh_w⟩, hsh_v⟩ :=
    shl_u64_both (UScalar.cast .U64 level) throughput.LEVEL_SHIFT (by rw [level_shift_eq]; decide)
  have hsh_eq : sh.val = level.val * 2 ^ 56 := by
    rw [hsh_v, hcast, level_shift_eq]
    change (level.val * 2 ^ 56) % 2 ^ 64 = level.val * 2 ^ 56
    exact Nat.mod_eq_of_lt (by have := hv.1; omega)
  obtain ⟨d, ⟨hd_ok, _, hd_w⟩, hd_v⟩ := mul_u64_both 2#u64 index (by change 2 * index.val < _; omega)
  have hd_eq : d.val = 2 * index.val := by simpa using hd_v
  obtain ⟨l, ⟨hl_ok, _, hl_w⟩, hl_v⟩ := add_u64_both sh d (by rw [hsh_eq, hd_eq]; have := hv.1; omega)
  obtain ⟨r, ⟨hr_ok, _, hr_w⟩, hr_v⟩ := add_u64_both l 1#u64 (by rw [hl_v, hsh_eq, hd_eq]; have := hv.1; change _ + 1 < _; omega)
  refine ⟨l, r, ?_, ?_, ?_⟩
  · simp only [throughput.half_places, Std.lift,
               And.intro hsh_ok hsh_w, And.intro hd_ok hd_w,
               And.intro hl_ok hl_w, And.intro hr_ok hr_w, bind_ok]
  · rw [hl_v, hsh_eq, hd_eq, placeNat]; omega
  · rw [hr_v, hl_v, hsh_eq, hd_eq, placeNat]; change _ + 1 = _; omega

/-- **Theorem (`ExtraVerify.cv_accessors_exact`):** For any `Cv` with packed
    coordinate `placeNat l i` where `ValidPlace l i`, `Cv::as_bytes`, `Cv::level`,
    and `Cv::index` recover `cv.value`, `l`, and `i` verbatim. -/
theorem cv_accessors_exact [ExtraRuntime] (cv : throughput.Cv) (l i : Nat)
    (hv : ValidPlace l i) (hpl : cv.place.val = placeNat l i) :
    throughput.Cv.as_bytes cv = ok cv.value ∧
    (∃ lvl : U32, throughput.Cv.level cv = ok lvl ∧ lvl.val = l) ∧
    (∃ idx : U64, throughput.Cv.index cv = ok idx ∧ idx.val = i) := by
  have hi_lt : i < 2 ^ 54 := validPlace_index_lt l i hv
  have hnz : cv.place != throughput.UNSET := by
    have hne : cv.place ≠ 0#u64 := by
      intro h0; have : cv.place.val = 0 := by rw [h0]; rfl
      rw [hpl, placeNat] at this; omega
    simp [throughput.UNSET, hne]
  have hset : throughput.Cv.set cv = ok cv.place := by
    simp only [throughput.Cv.set, massert, hnz, ↓reduceIte, bind_ok]
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨sh, ⟨hsh_ok, _, hsh_w⟩, hsh_v⟩ := shr_u64_both cv.place throughput.LEVEL_SHIFT (by rw [level_shift_eq]; decide)
    have hsh_eq : sh.val = l + 1 := by
      rw [hsh_v, hpl, placeNat, level_shift_eq]
      change ((l + 1) * 2 ^ 56 + i) / 2 ^ 56 = l + 1
      omega
    have hcast : (UScalar.cast .U32 sh).val = l + 1 := by
      rw [UScalar.cast_val_eq, hsh_eq, UScalarTy.U32_numBits_eq]
      exact Nat.mod_eq_of_lt (by have := hv.1; omega)
    obtain ⟨lvl, ⟨hlvl_ok, _, hlvl_w⟩, hlvl_v⟩ :=
      sub_u32_both (UScalar.cast .U32 sh) 1#u32 (by rw [hcast]; change 1 ≤ l + 1; omega)
    refine ⟨lvl, ?_, by rw [hlvl_v, hcast]; change l + 1 - 1 = l; omega⟩
    simp only [throughput.Cv.level, hset, Std.lift, And.intro hsh_ok hsh_w,
               And.intro hlvl_ok hlvl_w, bind_ok]
  · refine ⟨cv.place &&& mask56, ?_, ?_⟩
    · simp only [throughput.Cv.index, hset, index_mask_const, bind_ok]
    · change (cv.place.bv &&& BitVec.ofNat 64 (2 ^ 56 - 1)).toNat = i
      rw [u64_and_mask cv.place 56 (by decide), hpl, placeNat]; omega

/-- **Theorem (`ExtraVerify.last_cv_accessors_exact`):** `LastCv::{as_bytes, first_chunk, len}`
    return all three fields verbatim. -/
theorem last_cv_accessors_exact [ExtraRuntime] (lc : throughput.LastCv) :
    throughput.LastCv.as_bytes lc = ok lc.value ∧
    throughput.LastCv.impl.first_chunk lc = ok lc.first_chunk ∧
    throughput.LastCv.impl.len lc = ok lc.len :=
  ⟨rfl, rfl, rfl⟩

/-- **Theorem (`ExtraVerify.halves_bytes_exact`):** `Cv::halves_bytes` accepts
    `[left, right]` and returns `[left.value, right.value]` when `left` and
    `right` carry the exact child places of `(level, index)`. -/
theorem halves_bytes_exact [ExtraRuntime] (left right : throughput.Cv)
    (level : U32) (index : U64) (hpos : 1 ≤ level.val) (hv : ValidPlace level.val index.val)
    (hl : left.place.val = placeNat (level.val - 1) (2 * index.val))
    (hr : right.place.val = placeNat (level.val - 1) (2 * index.val + 1)) :
    throughput.Cv.halves_bytes (Std.Array.make 2#usize [left, right]) level index =
      ok (Std.Array.make 2#usize [left.value, right.value]) := by
  obtain ⟨a, b, hhp, hav, hbv⟩ := half_places_exact level index hpos hv
  have hle : left.place = a := UScalar.eq_of_val_eq (by rw [hl, hav])
  have hre : right.place = b := UScalar.eq_of_val_eq (by rw [hr, hbv])
  have hi0 : Std.Array.index_usize (Std.Array.make 2#usize [left, right]) 0#usize = ok left := by
    simp [Std.Array.index_usize, Std.Array.make]
  have hi1 : Std.Array.index_usize (Std.Array.make 2#usize [left, right]) 1#usize = ok right := by
    simp [Std.Array.index_usize, Std.Array.make]
  have ha0 : Std.Array.index_usize (Std.Array.make 2#usize [a, b]) 0#usize = ok a := by
    simp [Std.Array.index_usize, Std.Array.make]
  have hb1 : Std.Array.index_usize (Std.Array.make 2#usize [a, b]) 1#usize = ok b := by
    simp [Std.Array.index_usize, Std.Array.make]
  simp only [throughput.Cv.halves_bytes, hi0, hi1, hhp, ha0, hb1, hle, hre, ↓reduceIte, bind_ok]

/-- **Theorem (`ExtraVerify.halves_bytes_refuses`):** `Cv::halves_bytes` panics
    if either `left.place` or `right.place` does not match the exact child
    places of `(level, index)` (rejecting swapped, unset, or wrong-subtree CVs). -/
theorem halves_bytes_refuses [ExtraRuntime] (left right : throughput.Cv)
    (level : U32) (index : U64) (hpos : 1 ≤ level.val) (hv : ValidPlace level.val index.val)
    (hbad : left.place.val ≠ placeNat (level.val - 1) (2 * index.val) ∨
            right.place.val ≠ placeNat (level.val - 1) (2 * index.val + 1)) :
    throughput.Cv.halves_bytes (Std.Array.make 2#usize [left, right]) level index = fail .panic := by
  obtain ⟨a, b, hhp, hav, hbv⟩ := half_places_exact level index hpos hv
  have hi0 : Std.Array.index_usize (Std.Array.make 2#usize [left, right]) 0#usize = ok left := by
    simp [Std.Array.index_usize, Std.Array.make]
  have hi1 : Std.Array.index_usize (Std.Array.make 2#usize [left, right]) 1#usize = ok right := by
    simp [Std.Array.index_usize, Std.Array.make]
  have ha0 : Std.Array.index_usize (Std.Array.make 2#usize [a, b]) 0#usize = ok a := by
    simp [Std.Array.index_usize, Std.Array.make]
  have hb1 : Std.Array.index_usize (Std.Array.make 2#usize [a, b]) 1#usize = ok b := by
    simp [Std.Array.index_usize, Std.Array.make]
  by_cases hl : left.place = a
  · have hne : right.place ≠ b := fun h => by
      rcases hbad with h1 | h2
      · exact h1 (by rw [hl, hav])
      · exact h2 (by rw [h, hbv])
    simp only [throughput.Cv.halves_bytes, hi0, hi1, hhp, ha0, hb1, hl, hne, ↓reduceIte,
               extra_api.core.fmt.rt.Argument.new_display, extra_api.core.fmt.rt.Argument.new_debug,
               extra_api.core.fmt.Arguments.new, bind_ok]
  · simp only [throughput.Cv.halves_bytes, hi0, hi1, hhp, ha0, hb1, hl, ↓reduceIte,
               extra_api.core.fmt.rt.Argument.new_display, extra_api.core.fmt.rt.Argument.new_debug,
               extra_api.core.fmt.Arguments.new, bind_ok]

/-- **Theorem (`ExtraVerify.last_parent_cv_c2sp`):** For a valid even-indexed
    whole-subtree `left : Cv` at `(l, 2*k)` and an adjacent `right : LastCv`
    starting at chunk `(2*k + 1) * 2^l` with `1024 * 2^l + right.len < 2^64`,
    `TreeHasher::last_parent_cv` succeeds (in both `dev` and `release`) with
    `first_chunk = (2*k) * 2^l`, `len = 1024 * 2^l + right.len`, and exact
    C2SP `Blake3.parentNode` chaining value bytes. -/
theorem last_parent_cv_c2sp [rt : ExtraRuntime] (hc : ExtraContract rt)
    (th : throughput.TreeHasher) (left : throughput.Cv) (right : throughput.LastCv)
    (l k : Nat) (hv : ValidPlace l (2 * k))
    (hpl : left.place.val = placeNat l (2 * k))
    (hfc : right.first_chunk.val = (2 * k + 1) * 2 ^ l)
    (hroom : 1024 * 2 ^ l + right.len.val < 2 ^ 64) :
    ∃ out : throughput.LastCv,
      throughput.TreeHasher.last_parent_cv th left right = ok out ∧
      out.first_chunk.val = 2 * k * 2 ^ l ∧
      out.len.val = 1024 * 2 ^ l + right.len.val ∧
      (bytes out.value.val).data.toList =
        c2spParentCv (cvWords th.domain.key)
          (UInt32.ofBitVec (th.domain.flags.bv.zeroExtend 32)) left.value right.value := by
  obtain ⟨_, ⟨lvl, hlvl, hlvl_v⟩, ⟨idx, hidx, hidx_v⟩⟩ := cv_accessors_exact left l (2 * k) hv hpl
  have hi_lt : 2 * k < 2 ^ 54 := validPlace_index_lt l (2 * k) hv
  have heven : (idx &&& 1#u64) = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change (idx.bv &&& BitVec.ofNat 64 (2 ^ 1 - 1)).toNat = 0
    rw [u64_and_mask idx 1 (by decide), hidx_v]; omega
  obtain ⟨idx1, ⟨hi1_ok, _, hi1_w⟩, hi1_v⟩ := add_u64_both idx 1#u64 (by rw [hidx_v]; change 2 * k + 1 < _; omega)
  have hl_lt64 : lvl.val < 64 := by rw [hlvl_v]; have := hv.1; omega
  obtain ⟨fc_exp, ⟨hi2_ok, _, hi2_w⟩, hi2_v⟩ := shl_u64_both idx1 lvl hl_lt64
  have hfc_lt64 : (2 * k + 1) * 2 ^ l < 2 ^ 64 := by
    have := right.first_chunk.hBounds
    rw [UScalarTy.U64_numBits_eq] at this; omega
  have hfc_eq : right.first_chunk = fc_exp := by
    apply UScalar.eq_of_val_eq
    rw [hfc, hi2_v, hi1_v, hidx_v, hlvl_v]
    change (2 * k + 1) * 2 ^ l = ((2 * k + 1) * 2 ^ l) % 2 ^ 64
    exact (Nat.mod_eq_of_lt hfc_lt64).symm
  obtain ⟨cv_out, hcv_ok, hcv_c2sp⟩ := hc.bare_parent_cv_exact th left.value right.value
  obtain ⟨fc_out, ⟨hi3_ok, _, hi3_w⟩, hi3_v⟩ := shl_u64_both idx lvl hl_lt64
  have hfc_out_lt : 2 * k * 2 ^ l < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ l) (by omega : 2 * k ≤ 2 * k + 1)) hfc_lt64
  have hfc_out_eq : fc_out.val = 2 * k * 2 ^ l := by
    rw [hi3_v, hidx_v, hlvl_v]
    exact Nat.mod_eq_of_lt hfc_out_lt
  obtain ⟨left_sz, ⟨hi5_ok, _, hi5_w⟩, hi5_v⟩ := shl_u64_both 1024#u64 lvl hl_lt64
  have hlsz_eq : left_sz.val = 1024 * 2 ^ l := by
    rw [hi5_v, hlvl_v]
    change (1024 * 2 ^ l) % 2 ^ 64 = 1024 * 2 ^ l
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨tot_len, ⟨hi6_ok, _, hi6_w⟩, hi6_v⟩ := add_u64_both left_sz right.len (by rw [hlsz_eq]; exact hroom)
  refine ⟨⟨cv_out, fc_out, tot_len⟩, ?_, hfc_out_eq, by rw [hi6_v, hlsz_eq], hcv_c2sp⟩
  simp only [throughput.TreeHasher.last_parent_cv, hlvl, hidx, Std.lift, heven, ↓reduceIte,
             And.intro hi1_ok hi1_w, And.intro hi2_ok hi2_w, hfc_eq,
             throughput.TreeHasher.bare_parent_cv, hcv_ok,
             And.intro hi3_ok hi3_w, chunk_const, And.intro hi5_ok hi5_w,
             And.intro hi6_ok hi6_w, bind_ok]

/-- **Theorem (`ExtraVerify.last_parent_cv_refuses_non_siblings`):**
    `TreeHasher::last_parent_cv` panics whenever `left` is at an odd index OR
    `right.first_chunk ≠ (left.index + 1) * 2^left.level`. -/
theorem last_parent_cv_refuses_non_siblings [ExtraRuntime]
    (th : throughput.TreeHasher) (left : throughput.Cv) (right : throughput.LastCv)
    (l i : Nat) (hv : ValidPlace l i) (hpl : left.place.val = placeNat l i)
    (hbad : i % 2 = 1 ∨ right.first_chunk.val ≠ (i + 1) * 2 ^ l) :
    throughput.TreeHasher.last_parent_cv th left right = fail .panic := by
  obtain ⟨_, ⟨lvl, hlvl, hlvl_v⟩, ⟨idx, hidx, hidx_v⟩⟩ := cv_accessors_exact left l i hv hpl
  have hi_lt : i < 2 ^ 54 := validPlace_index_lt l i hv
  by_cases hodd : i % 2 = 1
  · have hne0 : (idx &&& 1#u64) ≠ 0#u64 := by
      intro h0
      have hv0 := congrArg UScalar.val h0
      change (idx.bv &&& BitVec.ofNat 64 (2 ^ 1 - 1)).toNat = 0 at hv0
      rw [u64_and_mask idx 1 (by decide), hidx_v] at hv0; omega
    simp only [throughput.TreeHasher.last_parent_cv, hlvl, hidx, Std.lift, hne0, ↓reduceIte,
               extra_api.core.fmt.rt.Argument.new_debug, extra_api.core.fmt.Arguments.new, bind_ok]
  · have heven : (idx &&& 1#u64) = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change (idx.bv &&& BitVec.ofNat 64 (2 ^ 1 - 1)).toNat = 0
      rw [u64_and_mask idx 1 (by decide), hidx_v]; omega
    obtain ⟨idx1, ⟨hi1_ok, _, hi1_w⟩, hi1_v⟩ := add_u64_both idx 1#u64 (by rw [hidx_v]; change i + 1 < _; omega)
    have hl_lt64 : lvl.val < 64 := by rw [hlvl_v]; have := hv.1; omega
    obtain ⟨fc_exp, ⟨hi2_ok, _, hi2_w⟩, hi2_v⟩ := shl_u64_both idx1 lvl hl_lt64
    have hmul_lt : (i + 1) * 2 ^ l < 2 ^ 64 := by
      have hle_i : i + 1 ≤ (2 ^ 64 - 1) / 2 ^ (l + 10) := hv.2
      have h1 : (i + 1) * 2 ^ (l + 10) ≤ 2 ^ 64 - 1 :=
        Nat.le_trans (Nat.mul_le_mul_right (2 ^ (l + 10)) hle_i) (Nat.div_mul_le_self _ _)
      have hle2 : (i + 1) * 2 ^ l ≤ (i + 1) * 2 ^ (l + 10) :=
        Nat.mul_le_mul_left (i + 1) (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.lt_of_le_of_lt (Nat.le_trans hle2 h1) (by decide)
    have hfc_ne : right.first_chunk ≠ fc_exp := by
      intro heq
      have h2 : right.first_chunk.val ≠ (i + 1) * 2 ^ l := by rcases hbad with h | h <;> tauto
      apply h2
      have := congrArg UScalar.val heq
      rw [hi2_v, hi1_v, hidx_v, hlvl_v] at this
      change right.first_chunk.val = ((i + 1) * 2 ^ l) % 2 ^ 64 at this
      rw [Nat.mod_eq_of_lt hmul_lt] at this
      exact this
    simp only [throughput.TreeHasher.last_parent_cv, hlvl, hidx, Std.lift, heven, ↓reduceIte,
               And.intro hi1_ok hi1_w, And.intro hi2_ok hi2_w, hfc_ne,
               extra_api.core.fmt.rt.Argument.new_debug, extra_api.core.fmt.Arguments.new, bind_ok]

end ExtraVerify
