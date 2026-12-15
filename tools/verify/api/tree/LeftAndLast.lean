import Contract

/-! Proofs for `throughput::left_len`, `throughput::last_max`, and packed
    subtree coordinate helpers (`place`, `subtree_place`, `half_places`,
    `Cv::{level, index}`) in `src/throughput.rs`, valid across both `dev`
    (checked arithmetic) and `release` (wrapping arithmetic). -/
open Aeneas Aeneas.Std Result tree_api Checked
namespace TreeVerify

theorem chunk_len_u64 : (UScalar.cast .U64 CHUNK_LEN : U64) = 1024#u64 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, CHUNK_LEN]
  rfl

theorem chunk_const : throughput.CHUNK = ok 1024#u64 := by
  unfold throughput.CHUNK
  rw [chunk_len_u64]

theorem max_level_eq : throughput.MAX_LEVEL = 53#u32 := by unfold throughput.MAX_LEVEL; rfl
theorem level_shift_eq : throughput.LEVEL_SHIFT = 56#u32 := by unfold throughput.LEVEL_SHIFT; rfl
theorem unset_eq : throughput.UNSET = 0#u64 := by unfold throughput.UNSET; rfl

theorem usize_to_u64_val (x : Usize) : (UScalar.cast .U64 x : U64).val = x.val := by
  have hlt : x.val < 2 ^ 64 := by
    have hb := x.hBounds
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] at hb <;> omega
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hlt]

private def mask56 : U64 := UScalar.ofNatCore (2 ^ 56 - 1) (by rw [UScalarTy.U64_numBits_eq]; decide)

theorem index_mask_const : throughput.INDEX_MASK = ok mask56 := by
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

private theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
private theorem u64_bits_val : core.num.U64.BITS.val = 64 := by decide

private theorem leading_u64 (x : U64) (h : 0 < x.val) :
    (core.num.U64.leading_zeros x).val = 63 - x.val.log2 := by
  have nz : x.bv ≠ 0 := by
    intro z; change 0 < x.bv.toNat at h; rw [z] at h; exact Nat.lt_irrefl 0 h
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros, ite_eq_right nz, ← Nat.log2_eq_log_two]
  change (64 - x.val.log2 - 1) % 2 ^ 32 = _; omega

/-- **Theorem (`TreeVerify.left_len_c2sp`):** For every splittable byte length
    `1024 < len.val`, `throughput::left_len len` succeeds in both `dev` and
    `release` and equals `1024 * Blake3.leftCount ((len.val + 1023) / 1024)`. -/
theorem left_len_c2sp [TreeRuntime] (len : U64) (h : 1024 < len.val) :
    ∃ out : U64, throughput.left_len len = ok out ∧
      out.val = 1024 * Blake3.leftCount ((len.val + 1023) / 1024) := by
  have hgt : len > 1024#u64 := (UScalar.lt_equiv ..).mpr h
  obtain ⟨m1, hm1, hm1v⟩ := sub_u64_both len 1#u64 (by change 1 ≤ len.val; omega)
  obtain ⟨ch, hch, hchv⟩ := UScalar.div_spec m1 (by decide : (1024#u64).val ≠ 0)
  have hch_eq : ch.val = (len.val - 1) / 1024 := by
    rw [hchv, hm1v]; rfl
  have hch_pos : 0 < ch.val := by rw [hch_eq]; omega
  have hch_lt : ch.val < 2 ^ 54 := by
    have hlt := len.hBounds
    rw [UScalarTy.U64_numBits_eq] at hlt
    rw [hch_eq]; omega
  have hlog_le : ch.val.log2 ≤ 53 := by
    by_contra hbig
    have hge : 54 ≤ ch.val.log2 := by omega
    have hpow := Nat.log2_self_le (n := ch.val) (by omega)
    have h54 : 2 ^ 54 ≤ 2 ^ ch.val.log2 := Nat.pow_le_pow_right (by decide) hge
    omega
  obtain ⟨b63, hb63, hb63v⟩ := sub_u32_both core.num.U64.BITS 1#u32
    (by rw [u64_bits_val]; decide)
  have hb63_eq : b63.val = 63 := by rw [hb63v, u64_bits_val]; rfl
  have hlz := leading_u64 ch hch_pos
  obtain ⟨sh, hsh, hshv⟩ := sub_u32_both b63 (core.num.U64.leading_zeros ch)
    (by rw [hb63_eq, hlz]; omega)
  have hsh_eq : sh.val = ch.val.log2 := by rw [hshv, hb63_eq, hlz]; omega
  obtain ⟨p2, hp2, hp2v⟩ := shl_u64_both 1#u64 sh (by omega)
  have hp2_le : 2 ^ ch.val.log2 ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hlog_le
  have hp2_eq : p2.val = 2 ^ ch.val.log2 := by
    rw [hp2v, hsh_eq]; change (1 * 2 ^ ch.val.log2) % 2 ^ 64 = 2 ^ ch.val.log2
    rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨out, hout, houtv⟩ := mul_u64_both p2 1024#u64
    (by rw [hp2_eq]; change 2 ^ ch.val.log2 * 1024 < 2 ^ 64; omega)
  have hcount : (len.val + 1023) / 1024 - 1 = (len.val - 1) / 1024 := by omega
  refine ⟨out, ?_, ?_⟩
  · unfold throughput.left_len
    simp only [chunk_len_u64, Std.lift, bind_ok, massert, hgt, ↓reduceIte,
               hm1, hch, hb63, hsh, hp2, hout]
  · rw [houtv, hp2_eq, hch_eq, ← hcount, Blake3.leftCount]
    change 2 ^ ((len.val + 1023) / 1024 - 1).log2 * 1024 = _
    omega

/-- **Theorem (`TreeVerify.left_len_bounds`):** Every split `out = left_len len`
    satisfies C2SP Section 4.3.2 ("full and big"): `1024 ≤ out < len ≤ 2 * out`
    and `out % 1024 = 0`. -/
theorem left_len_bounds [TreeRuntime] (len : U64) (h : 1024 < len.val) :
    ∃ out : U64, throughput.left_len len = ok out ∧
      1024 ≤ out.val ∧ out.val < len.val ∧ len.val ≤ 2 * out.val ∧ out.val % 1024 = 0 := by
  obtain ⟨out, hok, hval⟩ := left_len_c2sp len h
  set n := (len.val + 1023) / 1024
  have hn : 2 ≤ n := by omega
  have hpos : 1 ≤ Blake3.leftCount n := Blake3.leftCount_pos n
  have hlt : Blake3.leftCount n < n := Blake3.leftCount_lt n hn
  have hbig : n - 1 < 2 * Blake3.leftCount n := by
    unfold Blake3.leftCount
    have hlog := Nat.lt_log2_self (n := n - 1)
    have hpow : 2 ^ ((n - 1).log2 + 1) = 2 * 2 ^ (n - 1).log2 := by
      rw [Nat.pow_succ]; omega
    omega
  refine ⟨out, hok, ?_, ?_, ?_, ?_⟩
  · rw [hval]; omega
  · rw [hval]; omega
  · rw [hval]; omega
  · rw [hval, Nat.mul_mod_right]

/-- **Theorem (`TreeVerify.left_len_refuses`):** `throughput::left_len` refuses
    any single-chunk or empty length `len ≤ 1024` with `assertionFailure`. -/
theorem left_len_refuses [TreeRuntime] (len : U64) (h : len.val ≤ 1024) :
    throughput.left_len len = fail .assertionFailure := by
  have hngt : ¬ (len > 1024#u64) := by
    intro hgt; have := (UScalar.lt_equiv ..).mp hgt; change 1024 < len.val at this; omega
  unfold throughput.left_len
  simp only [chunk_len_u64, Std.lift, bind_ok, massert, hngt, ↓reduceIte, bind_fail]

/-- Exact maximum right-subtree byte length for a subtree starting at `first_chunk`. -/
def lastMaxNat (first_chunk : U64) : Nat :=
  if first_chunk.val = 0 then 2 ^ 64 - 1
  else min (1024 * 2 ^ first_chunk.bv.ctz.toNat) (2 ^ 64 - 1 - 1024 * first_chunk.val)

private theorem u64_max_div_1024 :
    ∃ q : U64, core.num.U64.MAX / 1024#u64 = ok q ∧ q.val = 2 ^ 54 - 1 := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec core.num.U64.MAX (by decide : (1024#u64).val ≠ 0)
  refine ⟨q, hq, ?_⟩
  rw [hqv, u64_max_val]; decide

/-- **Theorem (`TreeVerify.last_max_zero`):** At chunk 0, `last_max` allows the
    full 64-bit message length `u64::MAX`. -/
theorem last_max_zero [TreeRuntime] :
    throughput.last_max 0#u64 = ok core.num.U64.MAX := by
  obtain ⟨q, hq, hqv⟩ := u64_max_div_1024
  have hle : (0#u64 : U64) <= q := by change 0 ≤ q.val; omega
  obtain ⟨p, hp, hpv⟩ := mul_u64_both 0#u64 1024#u64 (by decide)
  have hp0 : p = 0#u64 := UScalar.eq_of_val_eq (by simpa using hpv)
  rw [hp0] at hp
  obtain ⟨r, hr, hrv⟩ := sub_u64_both core.num.U64.MAX 0#u64 (by decide)
  have hrmax : r = core.num.U64.MAX := UScalar.eq_of_val_eq (by rw [hrv]; change _ - 0 = _; omega)
  rw [hrmax] at hr
  unfold throughput.last_max
  simp only [chunk_const, bind_ok, hq, massert, hle, ↓reduceIte, hp, hr]

/-- **Theorem (`TreeVerify.last_max_pos`):** For `0 < first_chunk < 2^54`,
    `throughput::last_max` returns `min (1024 * 2^(ctz first_chunk)) (u64::MAX - 1024 * first_chunk)`
    without overflow in both `dev` and `release`. -/
theorem last_max_pos [TreeRuntime] (fc : U64) (hpos : 0 < fc.val) (hlt : fc.val < 2 ^ 54) :
    ∃ out : U64, throughput.last_max fc = ok out ∧ out.val = lastMaxNat fc ∧ 1023 ≤ out.val := by
  obtain ⟨q, hq, hqv⟩ := u64_max_div_1024
  have hle : fc <= q := by change fc.val ≤ q.val; omega
  obtain ⟨p, hp, hpv⟩ := mul_u64_both fc 1024#u64
    (by change fc.val * 1024 < 2 ^ 64; omega)
  have hp_eq : p.val = fc.val * 1024 := hpv
  obtain ⟨room, hr, hrv⟩ := sub_u64_both core.num.U64.MAX p
    (by rw [hp_eq, u64_max_val]; omega)
  have hroom_eq : room.val = 2 ^ 64 - 1 - 1024 * fc.val := by
    rw [hrv, u64_max_val, hp_eq]; omega
  have hne0 : fc ≠ 0#u64 := fun e => by rw [e] at hpos; exact Nat.lt_irrefl 0 hpos
  have hnz : fc.bv ≠ 0 := by
    intro e; change 0 < fc.bv.toNat at hpos; rw [e] at hpos; exact Nat.lt_irrefl 0 hpos
  have hbit := BitVec.getLsbD_true_ctz_of_ne_zero hnz
  change fc.val.testBit fc.bv.ctz.toNat = true at hbit
  have hpow_le : 2 ^ fc.bv.ctz.toNat ≤ fc.val := Nat.ge_two_pow_of_testBit hbit
  have hctz_le : fc.bv.ctz.toNat ≤ 53 := by
    by_contra hbig
    have h54 : 2 ^ 54 ≤ 2 ^ fc.bv.ctz.toNat := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set tz : U32 := ⟨BitVec.ofNat UScalarTy.U32.numBits fc.bv.ctz.toNat⟩
  have htz_val : tz.val = fc.bv.ctz.toNat := by
    change (BitVec.ofNat UScalarTy.U32.numBits fc.bv.ctz.toNat).toNat = fc.bv.ctz.toNat
    rw [BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have htz_def : core.num.U64.trailing_zeros fc = ok tz := rfl
  obtain ⟨whole, hw, hwv⟩ := shl_u64_both 1024#u64 tz (by omega)
  have hwhole_eq : whole.val = 1024 * 2 ^ fc.bv.ctz.toNat := by
    have h53 : 2 ^ fc.bv.ctz.toNat ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hctz_le
    rw [hwv, htz_val]
    change (1024 * 2 ^ fc.bv.ctz.toNat) % 2 ^ 64 = 1024 * 2 ^ fc.bv.ctz.toNat
    exact Nat.mod_eq_of_lt (by omega)
  have hmin_ge : 1023 ≤ min whole.val room.val := by
    have hp1 : 1 ≤ 2 ^ fc.bv.ctz.toNat := Nat.one_le_two_pow
    omega
  by_cases hcmp : whole < room
  · have hltv : whole.val < room.val := (UScalar.lt_equiv ..).mp hcmp
    refine ⟨whole, ?_, ?_, ?_⟩
    · unfold throughput.last_max
      simp only [chunk_const, bind_ok, hq, massert, hle, ↓reduceIte, hp, hr, hne0,
                 htz_def, hw, hcmp]
    · unfold lastMaxNat
      simp only [show fc.val ≠ 0 by omega, ↓reduceIte, ← hwhole_eq, ← hroom_eq]
      omega
    · omega
  · have hgev : room.val ≤ whole.val := by
      by_contra hltv; exact hcmp ((UScalar.lt_equiv ..).mpr (by omega))
    refine ⟨room, ?_, ?_, ?_⟩
    · unfold throughput.last_max
      simp only [chunk_const, bind_ok, hq, massert, hle, ↓reduceIte, hp, hr, hne0,
                 htz_def, hw, hcmp]
    · unfold lastMaxNat
      simp only [show fc.val ≠ 0 by omega, ↓reduceIte, ← hwhole_eq, ← hroom_eq]
      omega
    · omega

/-- **Theorem (`TreeVerify.last_max_refuses`):** `throughput::last_max` refuses
    any `first_chunk ≥ 2^54` with `assertionFailure`. -/
theorem last_max_refuses [TreeRuntime] (fc : U64) (h : 2 ^ 54 ≤ fc.val) :
    throughput.last_max fc = fail .assertionFailure := by
  obtain ⟨q, hq, hqv⟩ := u64_max_div_1024
  have hnle : ¬ (fc <= q) := by change ¬ (fc.val ≤ q.val); omega
  unfold throughput.last_max
  simp only [chunk_const, bind_ok, hq, massert, hnle, ↓reduceIte, bind_fail]

/-- Canonical packed coordinate `((level + 1) << 56) + index`. -/
def placeNat (level index : Nat) : Nat := (level + 1) * 2 ^ 56 + index

/-- Valid packed whole-subtree coordinate bounds. -/
def ValidPlace (level index : Nat) : Prop :=
  level ≤ 53 ∧ index < (2 ^ 64 - 1) / 2 ^ (level + 10)

theorem validPlace_index_lt (l idx : Nat) (hv : ValidPlace l idx) : idx < 2 ^ 54 := by
  rcases hv with ⟨_, hi⟩
  have hpow : 2 ^ 10 ≤ 2 ^ (l + 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv : (2 ^ 64 - 1) / 2 ^ (l + 10) ≤ (2 ^ 64 - 1) / 2 ^ 10 := Nat.div_le_div_left hpow (by decide)
  omega

theorem place_exact [TreeRuntime] (level : U32) (index : U64)
    (hv : ValidPlace level.val index.val) :
    ∃ out : U64, throughput.place level index = ok out ∧ out.val = placeNat level.val index.val := by
  rcases hv with ⟨hl, hi⟩
  have hle : level <= throughput.MAX_LEVEL := by
    rw [max_level_eq]; change level.val ≤ 53; omega
  obtain ⟨s, hs, hsv⟩ := add_u32_both level 10#u32 (by change level.val + 10 < 2 ^ 32; omega)
  obtain ⟨lim, hlim, hlimv⟩ := shr_u64_both core.num.U64.MAX s (by rw [hsv]; change level.val + 10 < 64; omega)
  have hlim_eq : lim.val = (2 ^ 64 - 1) / 2 ^ (level.val + 10) := by
    rw [hlimv, u64_max_val, hsv]; rfl
  have hlt : index < lim := (UScalar.lt_equiv ..).mpr (by rw [hlim_eq]; exact hi)
  have hcast : (UScalar.cast .U64 level : U64).val = level.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨lp1, hlp1, hlp1v⟩ := add_u64_both (UScalar.cast .U64 level) 1#u64
    (by rw [hcast]; change level.val + 1 < 2 ^ 64; omega)
  obtain ⟨sh, hsh, hshv⟩ := shl_u64_both lp1 throughput.LEVEL_SHIFT (by rw [level_shift_eq]; decide)
  have hsh_eq : sh.val = (level.val + 1) * 2 ^ 56 := by
    rw [hshv, level_shift_eq, hlp1v, hcast]
    change ((level.val + 1) * 2 ^ 56) % 2 ^ 64 = (level.val + 1) * 2 ^ 56
    exact Nat.mod_eq_of_lt (by omega)
  have hidx_lt : index.val < 2 ^ 54 := validPlace_index_lt _ _ ⟨hl, hi⟩
  obtain ⟨out, hout, houtv⟩ := add_u64_both sh index (by rw [hsh_eq]; omega)
  refine ⟨out, ?_, ?_⟩
  · unfold throughput.place
    simp only [massert, hle, ↓reduceIte, bind_ok, hs, hlim, hlt, Std.lift, hlp1, hsh, hout]
  · rw [houtv, hsh_eq]; rfl

theorem subtree_place_exact [TreeRuntime] (level : U32) (index : U64) (len : Usize)
    (hv : ValidPlace level.val index.val) (hlen : len.val = 1024 * 2 ^ level.val) :
    ∃ out : U64, throughput.subtree_place level index len = ok out ∧
      out.val = placeNat level.val index.val := by
  obtain ⟨at_, hat, hatv⟩ := place_exact level index hv
  obtain ⟨sh, hsh, hshv⟩ := shl_u64_both 1024#u64 level (by rcases hv with ⟨hl, _⟩; omega)
  have hpow : 2 ^ level.val ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hv.1
  have hsh_eq : sh.val = 1024 * 2 ^ level.val := by
    rw [hshv]; change (1024 * 2 ^ level.val) % 2 ^ 64 = 1024 * 2 ^ level.val
    exact Nat.mod_eq_of_lt (by omega)
  have hcast_eq : (UScalar.cast .U64 len : U64) = sh := by
    apply UScalar.eq_of_val_eq
    rw [usize_to_u64_val, hlen, hsh_eq]
  refine ⟨at_, ?_, hatv⟩
  unfold throughput.subtree_place
  simp only [hat, bind_ok, Std.lift, chunk_const, hsh, hcast_eq, ↓reduceIte]

theorem subtree_place_refuses_bad_len [TreeRuntime] (level : U32) (index : U64) (len : Usize)
    (hv : ValidPlace level.val index.val) (hbad : len.val ≠ 1024 * 2 ^ level.val) :
    throughput.subtree_place level index len = fail .panic := by
  obtain ⟨at_, hat, _⟩ := place_exact level index hv
  obtain ⟨sh, hsh, hshv⟩ := shl_u64_both 1024#u64 level (by rcases hv with ⟨hl, _⟩; omega)
  have hpow : 2 ^ level.val ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hv.1
  have hsh_eq : sh.val = 1024 * 2 ^ level.val := by
    rw [hshv]; change (1024 * 2 ^ level.val) % 2 ^ 64 = 1024 * 2 ^ level.val
    exact Nat.mod_eq_of_lt (by omega)
  have hne : (UScalar.cast .U64 len : U64) ≠ sh := by
    intro e
    have hv' := congrArg UScalar.val e
    rw [usize_to_u64_val, hsh_eq] at hv'
    exact hbad hv'
  unfold throughput.subtree_place
  simp only [hat, bind_ok, Std.lift, chunk_const, hsh, hne, ↓reduceIte,
             tree_api.core.fmt.rt.Argument.new_display, tree_api.core.fmt.Arguments.new]

theorem half_places_exact [TreeRuntime] (level : U32) (index : U64)
    (hpos : 0 < level.val) (hv : ValidPlace level.val index.val) :
    ∃ a b : U64,
      throughput.half_places level index = ok (Std.Array.make 2#usize [a, b]) ∧
      a.val = placeNat (level.val - 1) (2 * index.val) ∧
      b.val = placeNat (level.val - 1) (2 * index.val + 1) := by
  have hidx_lt : index.val < 2 ^ 53 := by
    rcases hv with ⟨_, hi⟩
    have hpow : 2 ^ 11 ≤ 2 ^ (level.val + 10) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : (2 ^ 64 - 1) / 2 ^ (level.val + 10) ≤ (2 ^ 64 - 1) / 2 ^ 11 :=
      Nat.div_le_div_left hpow (by decide)
    omega
  have hcast : (UScalar.cast .U64 level : U64).val = level.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by rcases hv with ⟨hl, _⟩; omega)
  obtain ⟨s1, hs1, hs1v⟩ := shl_u64_both (UScalar.cast .U64 level) throughput.LEVEL_SHIFT
    (by rw [level_shift_eq]; decide)
  have hs1_eq : s1.val = level.val * 2 ^ 56 := by
    rw [hs1v, level_shift_eq, hcast]
    change (level.val * 2 ^ 56) % 2 ^ 64 = level.val * 2 ^ 56
    exact Nat.mod_eq_of_lt (by rcases hv with ⟨hl, _⟩; omega)
  obtain ⟨m2, hm2, hm2v⟩ := mul_u64_both 2#u64 index (by change 2 * index.val < 2 ^ 64; omega)
  have hm2_eq : m2.val = 2 * index.val := hm2v
  obtain ⟨a, ha, hav⟩ := add_u64_both s1 m2
    (by rw [hs1_eq, hm2_eq]; rcases hv with ⟨hl, _⟩; omega)
  have ha_eq : a.val = level.val * 2 ^ 56 + 2 * index.val := by rw [hav, hs1_eq, hm2_eq]
  obtain ⟨b, hb, hbv⟩ := add_u64_both a 1#u64
    (by rw [ha_eq]; change level.val * 2 ^ 56 + 2 * index.val + 1 < 2 ^ 64; rcases hv with ⟨hl, _⟩; omega)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · unfold throughput.half_places
    simp only [Std.lift, bind_ok, hs1, hm2, ha, hb]
  · rw [ha_eq, placeNat, Nat.sub_add_cancel (by omega)]
  · rw [hbv, ha_eq, placeNat, Nat.sub_add_cancel (by omega)]
    change level.val * 2 ^ 56 + 2 * index.val + 1 = level.val * 2 ^ 56 + (2 * index.val + 1); omega

theorem cv_level_index_exact [TreeRuntime] (c : throughput.Cv) (l idx : Nat)
    (hv : ValidPlace l idx) (hp : c.place.val = placeNat l idx) :
    (∃ lv : U32, throughput.Cv.level c = ok lv ∧ lv.val = l) ∧
    (∃ ix : U64, throughput.Cv.index c = ok ix ∧ ix.val = idx) := by
  have hidx_lt : idx < 2 ^ 54 := validPlace_index_lt l idx hv
  have hne : (c.place != throughput.UNSET) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro e
    have hv' := congrArg UScalar.val e
    rw [hp, placeNat, unset_eq] at hv'
    change (l + 1) * 2 ^ 56 + idx = 0 at hv'
    omega
  constructor
  · obtain ⟨sh, hsh, hshv⟩ := shr_u64_both c.place throughput.LEVEL_SHIFT
      (by rw [level_shift_eq]; decide)
    have hsh_eq : sh.val = l + 1 := by
      rw [hshv, level_shift_eq, hp, placeNat]
      change ((l + 1) * 2 ^ 56 + idx) / 2 ^ 56 = l + 1
      omega
    have hcast : (UScalar.cast .U32 sh : U32).val = l + 1 := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hsh_eq]
      exact Nat.mod_eq_of_lt (by rcases hv with ⟨hl, _⟩; omega)
    obtain ⟨lv, hlv, hlvv⟩ := sub_u32_both (UScalar.cast .U32 sh) 1#u32
      (by rw [hcast]; change 1 ≤ l + 1; omega)
    refine ⟨lv, ?_, by rw [hlvv, hcast]; change l + 1 - 1 = l; omega⟩
    unfold throughput.Cv.level throughput.Cv.set
    simp only [massert, hne, ↓reduceIte, bind_ok, hsh, Std.lift, hlv]
  · refine ⟨c.place &&& mask56, ?_, ?_⟩
    · unfold throughput.Cv.index throughput.Cv.set
      simp only [massert, hne, ↓reduceIte, bind_ok, index_mask_const]
    · change (c.place.bv &&& BitVec.ofNat 64 (2 ^ 56 - 1)).toNat = idx
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
          Nat.and_two_pow_sub_one_eq_mod, show c.place.bv.toNat = placeNat l idx from hp, placeNat]
      omega

end TreeVerify
