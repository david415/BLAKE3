import LeftAndLast

/-! End-to-end Rust-to-C2SP proofs for the public `TreeHasher` API
    (`new`, `on_this_core`, `platform`, `turn`, `turn_if`, `hash`,
    `subtree_cv`, `subtree_cv_under`, `subtree_halves`, `last_cv`,
    `root_children`, `root_hash`) and `convenience::hash_xof`. -/
open Aeneas Aeneas.Std Result tree_api Checked
namespace TreeVerify

private theorem parent_const : PARENT = ok 4#u8 := by
  unfold PARENT; rfl

private theorem root_const : ROOT = ok 8#u8 := by
  unfold ROOT; rfl

private theorem chunk_end_const : CHUNK_END = ok 2#u8 := by
  unfold CHUNK_END; rfl

private theorem sme2_sized_len_const : SME2_SIZED_LEN = ok 16384#usize := by
  unfold SME2_SIZED_LEN CHUNK_LEN
  have hle : (16#usize).val * (1024#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max]
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] <;> decide
  obtain ⟨c, hc, hcv⟩ := mul_usize_both 16#usize 1024#usize hle
  have hceq : c = 16384#usize := UScalar.eq_of_val_eq (by simpa using hcv)
  simp only [hc, hceq]

private theorem u8ToWord_or (a b : U8) :
    u8ToWord (a ||| b) = (u8ToWord a ||| u8ToWord b) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((a.bv ||| b.bv).zeroExtend 32).getLsbD i =
    ((a.bv.zeroExtend 32) ||| (b.bv.zeroExtend 32)).getLsbD i
  by_cases h8 : i < 8
  · simp [h8, hi]
  · simp [BitVec.getLsbD_or, BitVec.getLsbD_setWidth]

private theorem u8ToWord_4 : u8ToWord 4#u8 = Blake3.PARENT := rfl
private theorem u8ToWord_8 : u8ToWord 8#u8 = Blake3.ROOT := rfl
private theorem u8_or_2_8 : (2#u8 ||| 8#u8 : U8) = 10#u8 := rfl

/-- **Theorem (`TreeVerify.tree_hasher_new_c2sp`):** `TreeHasher::new mode`
    constructs a `TreeHasher` with exact C2SP `(modeKey mode, modeFlags mode)`
    and `on_this_core = false`. -/
theorem tree_hasher_new_c2sp [rt : TreeRuntime] (hc : TreeContract rt) (mode : Mode) :
    ∃ th : throughput.TreeHasher,
      throughput.TreeHasher.new mode = ok th ∧
      cvWords th.domain.key = modeKey mode ∧
      u8ToWord th.domain.flags = modeFlags mode ∧
      th.on_this_core = false := by
  obtain ⟨d, hd, hdk, hdf⟩ := hc.domain_from_mode_exact mode
  refine ⟨{ domain := d, on_this_core := false }, ?_, hdk, hdf, rfl⟩
  unfold throughput.TreeHasher.new domain.Domain.from_mode
  simp only [hd, bind_ok]

/-- **Theorem (`TreeVerify.tree_hasher_on_this_core_exact`):**
    `TreeHasher::on_this_core` pins execution to the calling core while
    preserving the validated domain. -/
theorem tree_hasher_on_this_core_exact [TreeRuntime] (th : throughput.TreeHasher) :
    ∃ out : throughput.TreeHasher,
      throughput.TreeHasher.impl.on_this_core th = ok out ∧
      out.domain = th.domain ∧ out.on_this_core = true :=
  ⟨{ th with on_this_core := true }, rfl, rfl, rfl⟩

/-- **Theorem (`TreeVerify.tree_hasher_platform_dispatch`):**
    `TreeHasher::platform` returns `ownCore` when `on_this_core = true` and
    `detected` when `on_this_core = false`. -/
theorem tree_hasher_platform_dispatch [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) :
    throughput.TreeHasher.platform th =
      ok (if th.on_this_core then .ownCore else .detected) := by
  unfold throughput.TreeHasher.platform platform.Platform.own_core platform.Platform.detect
  cases h : th.on_this_core <;> simp [hc.platform_own_core_exact, hc.platform_detect_exact]

/-- **Theorem (`TreeVerify.tree_hasher_turn_threshold`):**
    `TreeHasher::turn` grants SME2 iff `¬ th.on_this_core ∧ 16384 ≤ len.val`,
    and stays on `ownCore` whenever `th.on_this_core = true`. -/
theorem tree_hasher_turn_threshold [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (len : Usize) :
    ∃ t : platform.Sme2Turn,
      throughput.TreeHasher.turn th len = ok t ∧
      t.granted_sme2 = (!th.on_this_core && decide (16384 ≤ len.val)) ∧
      (th.on_this_core = true → t.plat = .ownCore) := by
  have hge : (len >= 16384#usize) ↔ 16384 ≤ len.val := by
    change (16384#usize).val ≤ len.val ↔ 16384 ≤ len.val; rfl
  unfold throughput.TreeHasher.turn throughput.TreeHasher.turn_if
  rw [sme2_sized_len_const, bind_ok, tree_hasher_platform_dispatch hc th, bind_ok]
  unfold platform.Sme2Turn.take
  rw [hc.sme2_turn_take_exact]
  cases h : th.on_this_core <;> simp [hge]

/-- **Theorem (`TreeVerify.tree_hasher_hash_c2sp`):** Unconditional C2SP
    equivalence of `TreeHasher::hash` across all four AArch64 fast-path tiers
    (`≤ 64`, `65..1024`, `1025..2048`, `> 2048`) in both `dev` and `release`. -/
theorem tree_hasher_hash_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (input : Slice U8) :
    ∃ out : Hash,
      throughput.TreeHasher.hash th input = ok out ∧
      bytes out.val =
        Blake3.blake3 (cvWords th.domain.key) (u8ToWord th.domain.flags) (bytes input.val) 32 := by
  by_cases h64 : Slice.len input <= BLOCK_LEN
  · have hle64 : input.val.length ≤ 64 := by
      change (Slice.len input).val ≤ (BLOCK_LEN).val at h64
      simpa [Slice.len_val, BLOCK_LEN] using h64
    obtain ⟨out, hout, hbytes⟩ := hc.hash_one_block_root_exact input th.domain.key th.domain.flags hle64
    refine ⟨out, ?_, hbytes⟩
    unfold throughput.TreeHasher.hash platform.Platform.detect domain.Domain.impl.key
           domain.Domain.impl.flags hash_one_block_root
    simp only [h64, ↓reduceIte, hc.platform_detect_exact, bind_ok, hout]
  · by_cases h1024 : Slice.len input <= CHUNK_LEN
    · have hle1024 : input.val.length ≤ 1024 := by
        change (Slice.len input).val ≤ (CHUNK_LEN).val at h1024
        simpa [Slice.len_val, CHUNK_LEN] using h1024
      obtain ⟨out, hout, hbytes⟩ := hc.hash_chunk_slice_unrolled_exact input th.domain.key 0#u64
        th.domain.flags 10#u8 (Std.Array.repeat 32#usize 0#u8) hle1024 rfl
      refine ⟨out, ?_, ?_⟩
      · unfold throughput.TreeHasher.hash throughput.TreeHasher.hash_long
               platform.Platform.detect domain.Domain.impl.key domain.Domain.impl.flags
               neon_hybrid.hash_chunk_slice_unrolled
        simp only [h64, h1024, ↓reduceIte, hc.platform_detect_exact, bind_ok,
                   chunk_end_const, root_const, u8_or_2_8, Std.lift, hout]
      · have h0 : (0#u64 : U64).val = 0 := rfl
        rw [hbytes, h0, ← blake3_one_chunk (cvWords th.domain.key) (u8ToWord th.domain.flags)
              (bytes input.val) (by rw [bytes_size]; exact hle1024)]
    · have hgt1024 : 1024 < input.val.length := by
        unfold CHUNK_LEN at h1024
        change ¬ (input.val.length ≤ 1024) at h1024; omega
      have h2k_bound : (2#usize).val * CHUNK_LEN.val ≤ UScalar.max .Usize := by
        rw [UScalar.max, CHUNK_LEN]
        rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] <;> decide
      obtain ⟨c2k, hc2k, hc2kv⟩ := mul_usize_both 2#usize CHUNK_LEN h2k_bound
      have hc2k_val : c2k.val = 2048 := by rw [hc2kv, CHUNK_LEN]; rfl
      by_cases h2048 : Slice.len input <= c2k
      · have hle2048 : input.val.length ≤ 2048 := by
          change (Slice.len input).val ≤ c2k.val at h2048
          rw [Slice.len_val, hc2k_val] at h2048; exact h2048
        obtain ⟨ch, hch, c0, c1, hc0, hc1, hcv0, hcv1⟩ :=
          hc.hash_two_chunks_unrolled_exact input th.domain.key 0#u64 th.domain.flags hgt1024 hle2048
        obtain ⟨out, hout, hbytes⟩ := hc.aarch64_parent_compress_exact th.domain.key
          ((th.domain.flags ||| 4#u8) ||| 8#u8) c0 c1
        refine ⟨out, ?_, ?_⟩
        · unfold throughput.TreeHasher.hash throughput.TreeHasher.hash_long
                 platform.Platform.detect domain.Domain.impl.key domain.Domain.impl.flags
                 neon_hybrid.hash_two_chunks_unrolled throughput.aarch64_parent_compress
          simp only [h64, h1024, ↓reduceIte, hc2k, bind_ok, h2048, hc.platform_detect_exact,
                     hch, parent_const, root_const, Std.lift, hc0, hc1, hout]
        · have h0 : (0#u64 : U64).val = 0 := rfl
          rw [hbytes, u8ToWord_or, u8ToWord_or, u8ToWord_4, u8ToWord_8,
              c2spCompressFirst8_parent_root, c2spParentRootBytes, hcv0, hcv1, h0, Nat.zero_add,
              ← blake3_two_chunks (cvWords th.domain.key) (u8ToWord th.domain.flags)
                (bytes input.val) (by rw [bytes_size]; exact hgt1024) (by rw [bytes_size]; exact hle2048)]
      · obtain ⟨t, ht, _, _⟩ := tree_hasher_turn_threshold hc th (Slice.len input)
        obtain ⟨out, hout, hbytes⟩ := hc.hash_serial_on_exact input th.domain.key th.domain.flags t.plat
        refine ⟨out, ?_, hbytes⟩
        unfold throughput.TreeHasher.hash throughput.TreeHasher.hash_long
               domain.Domain.impl.key domain.Domain.impl.flags
               platform.Sme2Turn.platform hash_serial_on
        simp only [h64, h1024, ↓reduceIte, hc2k, bind_ok, h2048, ht,
                   hc.sme2_turn_platform_exact, hout]

private theorem validPlace_shift_no_wrap (l idx : Nat) (hv : ValidPlace l idx) :
    idx * 2 ^ l < 2 ^ 64 := by
  rcases hv with ⟨hl, hi⟩
  have hmul : (2 ^ 64 - 1) / 2 ^ (l + 10) * 2 ^ (l + 10) ≤ 2 ^ 64 - 1 :=
    Nat.div_mul_le_self _ _
  have hlt : idx * 2 ^ (l + 10) < 2 ^ 64 := by
    have hle : idx * 2 ^ (l + 10) ≤ ((2 ^ 64 - 1) / 2 ^ (l + 10)) * 2 ^ (l + 10) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
    omega
  have h10 : 2 ^ (l + 10) = 2 ^ l * 1024 := by rw [Nat.pow_add]
  rw [h10, ← Nat.mul_assoc] at hlt
  omega

/-- **Theorem (`TreeVerify.subtree_cv_c2sp`):** For valid `(level, index)` and
    exact subtree length `1024 * 2^level`, `TreeHasher::subtree_cv` returns the
    exact C2SP subtree chaining value at chunk `index * 2^level` with packed
    coordinate `placeNat level index`. -/
theorem subtree_cv_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (level : U32) (index : U64) (input : Slice U8)
    (hv : ValidPlace level.val index.val)
    (hlen : input.val.length = 1024 * 2 ^ level.val) :
    ∃ out : throughput.Cv,
      throughput.TreeHasher.subtree_cv th level index input = ok out ∧
      out.place.val = placeNat level.val index.val ∧
      (bytes out.value.val).data.toList =
        c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags)
          (index.val * 2 ^ level.val) (bytes input.val) := by
  obtain ⟨t, ht, _, _⟩ := tree_hasher_turn_threshold hc th (Slice.len input)
  obtain ⟨pl, hpl, hplv⟩ := subtree_place_exact level index (Slice.len input) hv
    (by rw [Slice.len_val]; exact hlen)
  obtain ⟨fc, hfc, hfcv⟩ := shl_u64_both index level (by rcases hv with ⟨hl, _⟩; omega)
  have hfc_eq : fc.val = index.val * 2 ^ level.val := by
    rw [hfcv, Nat.mod_eq_of_lt (validPlace_shift_no_wrap _ _ hv)]
  obtain ⟨cv, hcv, hcvb⟩ := hc.cv_on_exact th t.plat fc input
  refine ⟨{ value := cv, place := pl }, ?_, hplv, by rw [← hfc_eq]; exact hcvb⟩
  unfold throughput.TreeHasher.subtree_cv throughput.TreeHasher.subtree_cv_on_platform
         platform.Sme2Turn.platform throughput.TreeHasher.cv_on
  simp only [ht, bind_ok, hc.sme2_turn_platform_exact, hpl, hfc, hcv]

/-- **Theorem (`TreeVerify.subtree_cv_refuses_bad_len`):** `TreeHasher::subtree_cv`
    panics when `input.len ≠ 1024 * 2^level`. -/
theorem subtree_cv_refuses_bad_len [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (level : U32) (index : U64) (input : Slice U8)
    (hv : ValidPlace level.val index.val)
    (hbad : input.val.length ≠ 1024 * 2 ^ level.val) :
    throughput.TreeHasher.subtree_cv th level index input = fail .panic := by
  obtain ⟨t, ht, _, _⟩ := tree_hasher_turn_threshold hc th (Slice.len input)
  have hfail := subtree_place_refuses_bad_len level index (Slice.len input) hv
    (by rw [Slice.len_val]; exact hbad)
  unfold throughput.TreeHasher.subtree_cv throughput.TreeHasher.subtree_cv_on_platform
         platform.Sme2Turn.platform
  simp only [ht, bind_ok, hc.sme2_turn_platform_exact, hfail, bind_fail]

/-- **Theorem (`TreeVerify.subtree_cv_under_pins_core`):**
    `TreeHasher::subtree_cv_under` passes `ownCore` to `cv_on` whenever
    `th.on_this_core = true` (even if `turn` grants SME2), and passes
    `turn.plat` when `th.on_this_core = false`. -/
theorem subtree_cv_under_pins_core [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (turn : platform.Sme2Turn)
    (level : U32) (index : U64) (input : Slice U8)
    (hv : ValidPlace level.val index.val)
    (hlen : input.val.length = 1024 * 2 ^ level.val) :
    ∃ (pl fc : U64),
      pl.val = placeNat level.val index.val ∧
      fc.val = index.val * 2 ^ level.val ∧
      throughput.TreeHasher.subtree_cv_under th turn level index input =
        (do let v ← rt.cv_on th (if th.on_this_core then .ownCore else turn.plat) fc input
            ok { value := v, place := pl }) := by
  obtain ⟨pl, hpl, hplv⟩ := subtree_place_exact level index (Slice.len input) hv
    (by rw [Slice.len_val]; exact hlen)
  obtain ⟨fc, hfc, hfcv⟩ := shl_u64_both index level (by rcases hv with ⟨hl, _⟩; omega)
  have hfc_eq : fc.val = index.val * 2 ^ level.val := by
    rw [hfcv, Nat.mod_eq_of_lt (validPlace_shift_no_wrap _ _ hv)]
  refine ⟨pl, fc, hplv, hfc_eq, ?_⟩
  unfold throughput.TreeHasher.subtree_cv_under throughput.TreeHasher.subtree_cv_on_platform
         platform.Platform.own_core platform.Sme2Turn.platform throughput.TreeHasher.cv_on
  cases hpin : th.on_this_core <;>
    simp [hc.platform_own_core_exact, hc.sme2_turn_platform_exact, hpl, hfc]

/-- **Theorem (`TreeVerify.subtree_cv_under_c2sp`):**
    `TreeHasher::subtree_cv_under` returns the exact C2SP subtree chaining value
    at chunk `index * 2^level` with packed coordinate `placeNat level index`. -/
theorem subtree_cv_under_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (turn : platform.Sme2Turn)
    (level : U32) (index : U64) (input : Slice U8)
    (hv : ValidPlace level.val index.val)
    (hlen : input.val.length = 1024 * 2 ^ level.val) :
    ∃ out : throughput.Cv,
      throughput.TreeHasher.subtree_cv_under th turn level index input = ok out ∧
      out.place.val = placeNat level.val index.val ∧
      (bytes out.value.val).data.toList =
        c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags)
          (index.val * 2 ^ level.val) (bytes input.val) := by
  obtain ⟨pl, fc, hplv, hfcv, heq⟩ := subtree_cv_under_pins_core hc th turn level index input hv hlen
  obtain ⟨cv, hcv, hcvb⟩ := hc.cv_on_exact th (if th.on_this_core then .ownCore else turn.plat) fc input
  refine ⟨{ value := cv, place := pl }, ?_, hplv, by rw [← hfcv]; exact hcvb⟩
  rw [heq, hcv, bind_ok]

/-- **Theorem (`TreeVerify.subtree_halves_c2sp`):** For `level > 0`, valid
    `(level, index)`, and `input.len = 1024 * 2^level`, `TreeHasher::subtree_halves`
    returns `[left, right]` with exact sibling places and exact C2SP left/right
    half subtree chaining values. -/
theorem subtree_halves_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (level : U32) (index : U64) (input : Slice U8)
    (hpos : 0 < level.val) (hv : ValidPlace level.val index.val)
    (hlen : input.val.length = 1024 * 2 ^ level.val) :
    ∃ l r : throughput.Cv,
      throughput.TreeHasher.subtree_halves th level index input =
        ok (Std.Array.make 2#usize [l, r]) ∧
      l.place.val = placeNat (level.val - 1) (2 * index.val) ∧
      r.place.val = placeNat (level.val - 1) (2 * index.val + 1) ∧
      (bytes l.value.val).data.toList =
        c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags)
          (index.val * 2 ^ level.val) ((bytes input.val).extract 0 (1024 * 2 ^ (level.val - 1))) ∧
      (bytes r.value.val).data.toList =
        c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags)
          (index.val * 2 ^ level.val + 2 ^ (level.val - 1))
          ((bytes input.val).extract (1024 * 2 ^ (level.val - 1)) (1024 * 2 ^ level.val)) := by
  obtain ⟨pl, hpl, _⟩ := subtree_place_exact level index (Slice.len input) hv
    (by rw [Slice.len_val]; exact hlen)
  have hgt0 : level > 0#u32 := (UScalar.lt_equiv ..).mpr hpos
  obtain ⟨pa, pb, hhp, hpav, hpbv⟩ := half_places_exact level index hpos hv
  obtain ⟨t, ht, _, _⟩ := tree_hasher_turn_threshold hc th (Slice.len input)
  obtain ⟨fc, hfc, hfcv⟩ := shl_u64_both index level (by rcases hv with ⟨hl, _⟩; omega)
  have hfc_eq : fc.val = index.val * 2 ^ level.val := by
    rw [hfcv, Nat.mod_eq_of_lt (validPlace_shift_no_wrap _ _ hv)]
  set half := 1024 * 2 ^ (level.val - 1)
  have h2half : 2 * half = 1024 * 2 ^ level.val := by
    have hpow : 2 ^ level.val = 2 * 2 ^ (level.val - 1) := by
      have heq : level.val = (level.val - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      conv_lhs => rw [heq, Nat.pow_succ]
      omega
    omega
  obtain ⟨arr, harr, lv, rv, hlv, hrv, hlb, hrb⟩ :=
    hc.halves_on_exact th t.plat fc input half (by rw [hlen, h2half])
  have hdiv : half / 1024 = 2 ^ (level.val - 1) := by
    exact Nat.mul_div_cancel_left _ (by decide)
  have ha0 : Array.index_usize (Std.Array.make 2#usize [pa, pb]) 0#usize = ok pa := rfl
  have hb1 : Array.index_usize (Std.Array.make 2#usize [pa, pb]) 1#usize = ok pb := rfl
  refine ⟨{ value := lv, place := pa }, { value := rv, place := pb }, ?_, hpav, hpbv,
          by rw [← hfc_eq]; exact hlb, by rw [← hfc_eq, ← hdiv, ← h2half]; exact hrb⟩
  unfold throughput.TreeHasher.subtree_halves platform.Sme2Turn.platform
         throughput.TreeHasher.halves_on
  simp only [hpl, bind_ok, massert, hgt0, ↓reduceIte, hhp, ha0, hb1, ht,
             hc.sme2_turn_platform_exact, hfc, harr, hlv, hrv]

/-- **Theorem (`TreeVerify.subtree_halves_refuses_level_zero`):**
    `TreeHasher::subtree_halves` refuses single-chunk `level = 0` with
    `assertionFailure`. -/
theorem subtree_halves_refuses_level_zero [rt : TreeRuntime]
    (th : throughput.TreeHasher) (index : U64) (input : Slice U8)
    (hv : ValidPlace 0 index.val) (hlen : input.val.length = 1024) :
    throughput.TreeHasher.subtree_halves th 0#u32 index input = fail .assertionFailure := by
  obtain ⟨pl, hpl, _⟩ := subtree_place_exact 0#u32 index (Slice.len input) hv
    (by rw [Slice.len_val]; exact hlen)
  have hngt : ¬ ((0#u32 : U32) > 0#u32) := by decide
  unfold throughput.TreeHasher.subtree_halves
  simp only [hpl, bind_ok, massert, hngt, ↓reduceIte, bind_fail]

private theorem last_max_exact [TreeRuntime] (fc : U64) (hlt : fc.val < 2 ^ 54) :
    ∃ mx : U64, throughput.last_max fc = ok mx ∧ mx.val = lastMaxNat fc := by
  by_cases h0 : fc.val = 0
  · have hfc0 : fc = 0#u64 := UScalar.eq_of_val_eq h0
    refine ⟨core.num.U64.MAX, by rw [hfc0]; exact last_max_zero, ?_⟩
    unfold lastMaxNat
    simp only [h0, ↓reduceIte]
    decide
  · obtain ⟨mx, hmx, hmxv, _⟩ := last_max_pos fc (by omega) hlt
    exact ⟨mx, hmx, hmxv⟩

/-- **Theorem (`TreeVerify.last_cv_c2sp`):** For `first_chunk < 2^54` and
    `1 ≤ input.len ≤ lastMaxNat first_chunk`, `TreeHasher::last_cv` returns the
    exact C2SP right-edge chaining value with exact `(first_chunk, len)`. -/
theorem last_cv_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (fc : U64) (input : Slice U8)
    (hfc : fc.val < 2 ^ 54) (hpos : 1 ≤ input.val.length)
    (hle : input.val.length ≤ lastMaxNat fc) :
    ∃ out : throughput.LastCv,
      throughput.TreeHasher.last_cv th fc input = ok out ∧
      out.first_chunk = fc ∧
      out.len.val = input.val.length ∧
      (bytes out.value.val).data.toList =
        c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags) fc.val (bytes input.val) := by
  obtain ⟨mx, hmx, hmxv⟩ := last_max_exact fc hfc
  have hlen64 : (UScalar.cast .U64 (Slice.len input) : U64).val = input.val.length := by
    rw [usize_to_u64_val]; rfl
  have hge1 : (UScalar.cast .U64 (Slice.len input) : U64) >= 1#u64 := by
    change 1 ≤ (UScalar.cast .U64 (Slice.len input) : U64).val; omega
  have hlemx : (UScalar.cast .U64 (Slice.len input) : U64) <= mx := by
    change (UScalar.cast .U64 (Slice.len input) : U64).val ≤ mx.val; omega
  obtain ⟨t, ht, _, _⟩ := tree_hasher_turn_threshold hc th (Slice.len input)
  obtain ⟨cv, hcv, hcvb⟩ := hc.cv_on_exact th t.plat fc input
  refine ⟨{ value := cv, first_chunk := fc, len := UScalar.cast .U64 (Slice.len input) }, ?_, rfl, hlen64, hcvb⟩
  unfold throughput.TreeHasher.last_cv platform.Sme2Turn.platform throughput.TreeHasher.cv_on
  simp only [Std.lift, bind_ok, hmx, hge1, hlemx, ↓reduceIte, ht, hc.sme2_turn_platform_exact, hcv]

/-- **Theorem (`TreeVerify.last_cv_refuses_empty`):** `TreeHasher::last_cv`
    panics on an empty input slice. -/
theorem last_cv_refuses_empty [TreeRuntime] (th : throughput.TreeHasher)
    (fc : U64) (input : Slice U8) (hfc : fc.val < 2 ^ 54)
    (hempty : input.val.length = 0) :
    throughput.TreeHasher.last_cv th fc input = fail .panic := by
  obtain ⟨mx, hmx, _⟩ := last_max_exact fc hfc
  have hlen64 : (UScalar.cast .U64 (Slice.len input) : U64).val = 0 := by
    rw [usize_to_u64_val]; exact hempty
  have hnge1 : ¬ ((UScalar.cast .U64 (Slice.len input) : U64) >= 1#u64) := by
    change ¬ (1 ≤ (UScalar.cast .U64 (Slice.len input) : U64).val); omega
  unfold throughput.TreeHasher.last_cv
  simp only [Std.lift, bind_ok, hmx, hnge1, ↓reduceIte,
             tree_api.core.fmt.rt.Argument.new_display, tree_api.core.fmt.Arguments.new]

/-- **Theorem (`TreeVerify.last_cv_refuses_oversized`):** `TreeHasher::last_cv`
    panics whenever `input.len > lastMaxNat first_chunk`. -/
theorem last_cv_refuses_oversized [TreeRuntime] (th : throughput.TreeHasher)
    (fc : U64) (input : Slice U8) (hfc : fc.val < 2 ^ 54)
    (hover : lastMaxNat fc < input.val.length) :
    throughput.TreeHasher.last_cv th fc input = fail .panic := by
  obtain ⟨mx, hmx, hmxv⟩ := last_max_exact fc hfc
  have hlen64 : (UScalar.cast .U64 (Slice.len input) : U64).val = input.val.length := by
    rw [usize_to_u64_val]; rfl
  have hge1 : (UScalar.cast .U64 (Slice.len input) : U64) >= 1#u64 := by
    change 1 ≤ (UScalar.cast .U64 (Slice.len input) : U64).val; omega
  have hnle : ¬ ((UScalar.cast .U64 (Slice.len input) : U64) <= mx) := by
    change ¬ ((UScalar.cast .U64 (Slice.len input) : U64).val ≤ mx.val); omega
  unfold throughput.TreeHasher.last_cv
  simp only [Std.lift, bind_ok, hmx, hge1, hnle, ↓reduceIte,
             tree_api.core.fmt.rt.Argument.new_display, tree_api.core.fmt.Arguments.new]

/-- **Theorem (`TreeVerify.root_children_valid`):** `TreeHasher::root_children`
    accepts `(left, right, len)` when `left` is at `(l, 0)`, `right.first_chunk = 2^l`,
    and `1024 * 2^l + right.len = len` without overflow. -/
theorem root_children_valid [TreeRuntime] (left : throughput.Cv)
    (right : throughput.LastCv) (len : U64) (l : Nat)
    (hl : l ≤ 53) (hplace : left.place.val = placeNat l 0)
    (hfc : right.first_chunk.val = 2 ^ l)
    (hlen : 1024 * 2 ^ l + right.len.val = len.val) :
    throughput.TreeHasher.root_children left right len = ok () := by
  have hv : ValidPlace l 0 := by
    refine ⟨hl, ?_⟩
    have hp : 2 ^ (l + 10) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos _)
  obtain ⟨⟨lv, hlv, hlvv⟩, ⟨ix, hix, hixv⟩⟩ := cv_level_index_exact left l 0 hv hplace
  have hix0 : ix = 0#u64 := UScalar.eq_of_val_eq hixv
  obtain ⟨p2, hp2, hp2v⟩ := shl_u64_both 1#u64 lv (by omega)
  have hpow53 : 2 ^ l ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hl
  have hp2_eq : p2.val = 2 ^ l := by
    rw [hp2v, hlvv]; change (1 * 2 ^ l) % 2 ^ 64 = 2 ^ l
    rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hfc_eq : right.first_chunk = p2 := UScalar.eq_of_val_eq (by rw [hfc, hp2_eq])
  obtain ⟨lbytes, hlb, hlbv⟩ := shl_u64_both 1024#u64 lv (by omega)
  have hlb_eq : lbytes.val = 1024 * 2 ^ l := by
    rw [hlbv, hlvv]; change (1024 * 2 ^ l) % 2 ^ 64 = 1024 * 2 ^ l
    exact Nat.mod_eq_of_lt (by omega)
  have hsum_lt : lbytes.val + right.len.val < 2 ^ 64 := by
    have hb := len.hBounds; rw [UScalarTy.U64_numBits_eq] at hb; omega
  obtain ⟨held, hh, hhv⟩ := add_u64_both lbytes right.len hsum_lt
  have hheld_eq : held = len := UScalar.eq_of_val_eq (by rw [hhv, hlb_eq, hlen])
  rw [hheld_eq] at hh
  unfold throughput.TreeHasher.root_children
  simp only [hlv, bind_ok, hix, hix0, ↓reduceIte, hp2, hfc_eq, chunk_const, hlb, hh]

/-- **Theorem (`TreeVerify.root_children_refuses_unset`):** An unset left CV
    (`place = 0`) is rejected with `assertionFailure`. -/
theorem root_children_refuses_unset [TreeRuntime] (left : throughput.Cv)
    (right : throughput.LastCv) (len : U64) (hunset : left.place = throughput.UNSET) :
    throughput.TreeHasher.root_children left right len = fail .assertionFailure := by
  unfold throughput.TreeHasher.root_children throughput.Cv.level throughput.Cv.set
  simp [hunset, massert]

/-- **Theorem (`TreeVerify.root_children_refuses_nonzero_index`):** A left CV
    not starting at chunk 0 (`index ≠ 0`) is rejected with `panic`. -/
theorem root_children_refuses_nonzero_index [TreeRuntime] (left : throughput.Cv)
    (right : throughput.LastCv) (len : U64) (l idx : Nat)
    (hv : ValidPlace l idx) (hplace : left.place.val = placeNat l idx) (hnz : idx ≠ 0) :
    throughput.TreeHasher.root_children left right len = fail .panic := by
  obtain ⟨⟨lv, hlv, _⟩, ⟨ix, hix, hixv⟩⟩ := cv_level_index_exact left l idx hv hplace
  have hixne : ix ≠ 0#u64 := fun e => hnz (by rw [← hixv, e]; rfl)
  unfold throughput.TreeHasher.root_children
  simp only [hlv, bind_ok, hix, hixne, ↓reduceIte,
             tree_api.core.fmt.rt.Argument.new_debug, tree_api.core.fmt.Arguments.new]

/-- **Theorem (`TreeVerify.root_children_refuses_chunk_mismatch`):** A gap or
    overlap between `left` and `right` (`right.first_chunk ≠ 2^level`) is
    rejected with `panic`. -/
theorem root_children_refuses_chunk_mismatch [TreeRuntime] (left : throughput.Cv)
    (right : throughput.LastCv) (len : U64) (l : Nat)
    (hl : l ≤ 53) (hplace : left.place.val = placeNat l 0)
    (hbad : right.first_chunk.val ≠ 2 ^ l) :
    throughput.TreeHasher.root_children left right len = fail .panic := by
  have hv : ValidPlace l 0 := by
    refine ⟨hl, ?_⟩
    have hp : 2 ^ (l + 10) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos _)
  obtain ⟨⟨lv, hlv, hlvv⟩, ⟨ix, hix, hixv⟩⟩ := cv_level_index_exact left l 0 hv hplace
  have hix0 : ix = 0#u64 := UScalar.eq_of_val_eq hixv
  obtain ⟨p2, hp2, hp2v⟩ := shl_u64_both 1#u64 lv (by omega)
  have hpow53 : 2 ^ l ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hl
  have hp2_eq : p2.val = 2 ^ l := by
    rw [hp2v, hlvv]; change (1 * 2 ^ l) % 2 ^ 64 = 2 ^ l
    rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hfcne : right.first_chunk ≠ p2 := fun e => hbad (by rw [e, hp2_eq])
  unfold throughput.TreeHasher.root_children
  simp only [hlv, bind_ok, hix, hix0, ↓reduceIte, hp2, hfcne,
             tree_api.core.fmt.rt.Argument.new_debug, tree_api.core.fmt.Arguments.new]

/-- **Theorem (`TreeVerify.root_children_refuses_len_mismatch`):** A truncation
    or length mismatch (`1024 * 2^level + right.len ≠ len`) is rejected with `panic`. -/
theorem root_children_refuses_len_mismatch [TreeRuntime] (left : throughput.Cv)
    (right : throughput.LastCv) (len : U64) (l : Nat)
    (hl : l ≤ 53) (hplace : left.place.val = placeNat l 0)
    (hfc : right.first_chunk.val = 2 ^ l)
    (hfit : 1024 * 2 ^ l + right.len.val < 2 ^ 64)
    (hbad : 1024 * 2 ^ l + right.len.val ≠ len.val) :
    throughput.TreeHasher.root_children left right len = fail .panic := by
  have hv : ValidPlace l 0 := by
    refine ⟨hl, ?_⟩
    have hp : 2 ^ (l + 10) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_pos (by omega) (Nat.two_pow_pos _)
  obtain ⟨⟨lv, hlv, hlvv⟩, ⟨ix, hix, hixv⟩⟩ := cv_level_index_exact left l 0 hv hplace
  have hix0 : ix = 0#u64 := UScalar.eq_of_val_eq hixv
  obtain ⟨p2, hp2, hp2v⟩ := shl_u64_both 1#u64 lv (by omega)
  have hpow53 : 2 ^ l ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hl
  have hp2_eq : p2.val = 2 ^ l := by
    rw [hp2v, hlvv]; change (1 * 2 ^ l) % 2 ^ 64 = 2 ^ l
    rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hfc_eq : right.first_chunk = p2 := UScalar.eq_of_val_eq (by rw [hfc, hp2_eq])
  obtain ⟨lbytes, hlb, hlbv⟩ := shl_u64_both 1024#u64 lv (by omega)
  have hlb_eq : lbytes.val = 1024 * 2 ^ l := by
    rw [hlbv, hlvv]; change (1024 * 2 ^ l) % 2 ^ 64 = 1024 * 2 ^ l
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨held, hh, hhv⟩ := add_u64_both lbytes right.len (by rw [hlb_eq]; exact hfit)
  have hne : held ≠ len := fun e => hbad (by rw [← hlb_eq, ← hhv, e])
  unfold throughput.TreeHasher.root_children
  simp only [hlv, bind_ok, hix, hix0, ↓reduceIte, hp2, hfc_eq, chunk_const, hlb, hh, hne,
             tree_api.core.fmt.rt.Argument.new_display, tree_api.core.fmt.Arguments.new]

/-- **Theorem (`TreeVerify.root_hash_c2sp`):** For valid root children,
    `TreeHasher::root_hash` sets `PARENT | ROOT` on the domain flags and outputs
    the exact C2SP 32-byte root digest `Blake3.output (Blake3.parentNode ...) 32`. -/
theorem root_hash_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (th : throughput.TreeHasher) (left : throughput.Cv)
    (right : throughput.LastCv) (len : U64) (l : Nat)
    (hl : l ≤ 53) (hplace : left.place.val = placeNat l 0)
    (hfc : right.first_chunk.val = 2 ^ l)
    (hlen : 1024 * 2 ^ l + right.len.val = len.val) :
    ∃ out : Hash,
      throughput.TreeHasher.root_hash th left right len = ok out ∧
      bytes out.val =
        c2spParentRootBytes (cvWords th.domain.key) (u8ToWord th.domain.flags)
          left.value right.value := by
  have hrc := root_children_valid left right len l hl hplace hfc hlen
  obtain ⟨out, hout, hbytes⟩ := hc.aarch64_parent_compress_exact th.domain.key
    ((th.domain.flags ||| 4#u8) ||| 8#u8) left.value right.value
  refine ⟨out, ?_, ?_⟩
  · unfold throughput.TreeHasher.root_hash throughput.TreeHasher.bare_root_hash
           domain.Domain.impl.key domain.Domain.impl.flags throughput.aarch64_parent_compress
    rw [hrc, bind_ok, tree_hasher_platform_dispatch hc th, bind_ok]
    simp only [bind_ok, parent_const, root_const, Std.lift, hout]
  · rw [hbytes, u8ToWord_or, u8ToWord_or, u8ToWord_4, u8ToWord_8, c2spCompressFirst8_parent_root]

/-- **Theorem (`TreeVerify.root_hash_refuses_truncation`):** If the children's
    byte total does not match `len`, `TreeHasher::root_hash` panics before
    hashing. -/
theorem root_hash_refuses_truncation [TreeRuntime] (th : throughput.TreeHasher)
    (left : throughput.Cv) (right : throughput.LastCv) (len : U64) (l : Nat)
    (hl : l ≤ 53) (hplace : left.place.val = placeNat l 0)
    (hfc : right.first_chunk.val = 2 ^ l)
    (hfit : 1024 * 2 ^ l + right.len.val < 2 ^ 64)
    (hbad : 1024 * 2 ^ l + right.len.val ≠ len.val) :
    throughput.TreeHasher.root_hash th left right len = fail .panic := by
  have hfail := root_children_refuses_len_mismatch left right len l hl hplace hfc hfit hbad
  unfold throughput.TreeHasher.root_hash
  rw [hfail, bind_fail]

/-- **Theorem (`TreeVerify.hash_xof_c2sp`):** `convenience::hash_xof mode input`
    returns an uncached `OutputReader` at offset 0 whose C2SP XOF stream matches
    `Blake3.blake3 (modeKey mode) (modeFlags mode) (bytes input.val) outLen` for
    every `outLen : Nat` and all four `Mode` variants. -/
theorem hash_xof_c2sp [rt : TreeRuntime] (hc : TreeContract rt)
    (mode : Mode) (input : Slice U8) :
    ∃ r : OutputReader,
      convenience.hash_xof mode input = ok r ∧
      r.position_within_block = 0#u8 ∧
      r.cache_valid = false ∧
      ∀ outLen : Nat,
        Blake3.output (outputToNode r.inner) outLen =
          Blake3.blake3 (modeKey mode) (modeFlags mode) (bytes input.val) outLen := by
  obtain ⟨h0, hh0, hk0, hf0, hab0⟩ := hc.hasher_new_exact mode none
  obtain ⟨h1, back, hh1, hbk, hbf, hba⟩ := hc.hasher_update_exact h0 input
  obtain ⟨r, hr, hpos, hcache, hxof⟩ := hc.hasher_finalize_xof_exact (back h1)
  refine ⟨r, ?_, hpos, hcache, ?_⟩
  · unfold convenience.hash_xof incremental.Hasher.new incremental.Hasher.update
           incremental.Hasher.finalize_xof
    simp only [hh0, bind_ok, hh1]
    exact hr
  · intro outLen
    rw [hxof outLen, hbk, hbf, hba, hab0, List.nil_append, hk0, hf0]

end TreeVerify
