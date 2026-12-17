import Contract

/-! Verification of `blake3_servil_core::incremental` state machine & length accounting:
    - `HintCode::from_hint`: exact page-quantized hint encoding and saturation at `253` (1 MiB).
    - `HasherState::{encode, decode, from_hint}`: exact bijection on all reachable states
      (`Ready c`, `Finishing c` with `0x0100`, and `Poisoned = 0x0200`) in the 2-byte layout.
    - `check_input_room`: exact `2^64 - 1` BLAKE3 message-length domain guard.
    - `Hasher::{mark_finishing, clear_finishing}`: `#465` poison fail-stop, `finalize_each`
      duplicate-hasher detection, and exact hint-preserving rollback (`clear_finishing (mark_finishing h) = ok h`).
    - `Domain::is_plain`, `HasherCore::count`, `Hasher::count`, `is_plain_single_chunk_staged`. -/
open Aeneas Aeneas.Std Result hasher_api Checked
namespace HasherVerify

/-- Exact specification of `HintCode::from_hint`:
    - `none` or `< 8192` → `0` (`NONE`)
    - otherwise `min (n / 4096 + 1) 253` (`SATURATED_1MIB`). -/
def hintCodeSpec : Option Nat → Nat
  | none => 0
  | some n => if n < 8192 then 0 else min (n / 4096 + 1) 253

/-- **Theorem (`HasherVerify.hint_code_from_hint_exact`):** `HintCode::from_hint` matches
    `hintCodeSpec` for every `hint : Option U64` (and always produces a code `≤ 253`),
    identically in `dev` and `release`. -/
theorem hint_code_from_hint_exact [HasherRuntime] (hint : Option U64) :
    ∃ c : incremental.HintCode,
      incremental.HintCode.from_hint hint = ok c ∧
      c.val = hintCodeSpec (hint.map UScalar.val) ∧
      c.val ≤ 253 := by
  cases hint with
  | none =>
    refine ⟨0#u8, ?_, by rw [lit]; rfl, by rw [lit]; omega⟩
    simp only [incremental.HintCode.from_hint, incremental.HintCode.NONE]
  | some n =>
    obtain ⟨k8, hk8_ok, hk8_v⟩ := Checked.succeeds (UScalar.mul_spec (x := 8#u64) (y := 1024#u64)
      (by rw [lit, lit, UScalar.max, UScalarTy.U64_numBits_eq]; omega))
    have hk8_w : Std.U64.wrapping_mul 8#u64 1024#u64 = k8 := wrapMulAny _ _ _ hk8_v
    have hk8_wl : Std.lift (Std.U64.wrapping_mul 8#u64 1024#u64) = ok k8 := congrArg ok hk8_w
    rw [lit, lit] at hk8_v
    by_cases hlt : n.val < 8192
    · have hlt' : n < k8 := (UScalar.lt_equiv ..).mpr (by rw [hk8_v]; exact hlt)
      refine ⟨0#u8, ?_, by simp [hintCodeSpec, hlt], by rw [lit]; omega⟩
      simp only [incremental.HintCode.from_hint, And.intro hk8_ok hk8_wl, bind_ok, hlt', ↓reduceIte,
                 incremental.HintCode.NONE]
    · have hnlt : ¬ (n < k8) := fun h => hlt (by have := (UScalar.lt_equiv ..).mp h; rw [hk8_v] at this; exact this)
      obtain ⟨q, hq_ok, hq_v⟩ := UScalar.div_spec n (y := 4096#u64) (by rw [lit]; omega)
      rw [lit] at hq_v
      have hq_le : q.val ≤ 2 ^ 64 - 2 := by
        have hb := n.hBounds
        rw [UScalarTy.U64_numBits_eq] at hb
        omega
      let pages := core.num.U64.saturating_add q 1#u64
      have hpages_v : pages.val = q.val + 1 := by
        simp only [pages, core.num.U64.saturating_add, UScalar.saturating_add,
                   UScalar.max, UScalarTy.U64_numBits_eq, lit]
        change (BitVec.ofNat 64 (min (2 ^ 64 - 1) (q.val + 1))).toNat = q.val + 1
        rw [BitVec.toNat_ofNat, Nat.min_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsat_from : (core.convert.num.FromU64U8.from incremental.HintCode.SATURATED_1MIB).val = 253 := by
        unfold incremental.HintCode.SATURATED_1MIB core.convert.num.FromU64U8.from; rfl
      by_cases hge : 253 ≤ pages.val
      · have hge' : core.num.U64.saturating_add q 1#u64 ≥ core.convert.num.FromU64U8.from 253#u8 :=
          (UScalar.le_equiv ..).mpr (by rw [show core.convert.num.FromU64U8.from 253#u8 =
            core.convert.num.FromU64U8.from incremental.HintCode.SATURATED_1MIB by unfold incremental.HintCode.SATURATED_1MIB; rfl, hsat_from]; exact hge)
        refine ⟨253#u8, ?_, ?_, by rw [lit]⟩
        · simp only [incremental.HintCode.from_hint, And.intro hk8_ok hk8_w, bind_ok, hnlt, ↓reduceIte,
                     hq_ok, Std.lift, incremental.HintCode.SATURATED_1MIB, hge']
        · simp only [Option.map_some, hintCodeSpec, hlt, ↓reduceIte, lit]; omega
      · have hlt253 : pages.val < 253 := by omega
        have hnge : ¬ (core.num.U64.saturating_add q 1#u64 ≥
            core.convert.num.FromU64U8.from incremental.HintCode.SATURATED_1MIB) :=
          fun h => hge (by have := (UScalar.le_equiv ..).mp h; rw [hsat_from] at this; exact this)
        have hfit8 : pages.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
        let c : U8 := UScalar.cast .U8 pages
        have hc_v : c.val = pages.val := by
          simp only [c, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have htry : U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from
            (core.num.U64.saturating_add q 1#u64) = ok (.Ok c) := by
          simp only [U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
                     hfit8, ↓reduceIte, c, pages]
        refine ⟨c, ?_, ?_, by omega⟩
        · simp only [incremental.HintCode.from_hint, And.intro hk8_ok hk8_w, bind_ok, hnlt, ↓reduceIte,
                     hq_ok, Std.lift, hnge, htry, core.result.Result.expect]
        · simp only [Option.map_some, hintCodeSpec, hlt, ↓reduceIte]; omega

private theorem uscalar_eq_of_bv {ty : UScalarTy} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

private theorem bv256_bit_fin : ∀ k : Fin 16, (256#16 : BitVec 16)[k.1] = decide (k.1 = 8) := by
  decide

private theorem bv256_lsb_fin : ∀ k : Fin 16, (256#16 : BitVec 16).getLsbD k.1 = decide (k.1 = 8) := by
  decide

private theorem bv256_bit (i : Nat) (hi : i < 16) : (256#16 : BitVec 16)[i] = decide (i = 8) :=
  bv256_bit_fin ⟨i, hi⟩

private theorem cast16_and_256 (c : U8) : (UScalar.cast .U16 c &&& 256#u16) = 0#u16 := by
  apply uscalar_eq_of_bv; change BitVec.setWidth 16 c.bv &&& 256#16 = 0#16
  ext i hi; rw [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getElem_zero, bv256_bit i hi]
  by_cases h8 : i = 8
  · subst h8
    have hlt : c.val < 2 ^ 8 := c.hBounds
    simp [BitVec.getLsbD]
    exact Nat.testBit_eq_false_of_lt hlt
  · simp [h8]

/-- **Theorem (`HasherVerify.hasher_state_decode_encode`):** `HasherState::decode` is an exact
    left inverse of `HasherState::encode` on every reachable `PackedState` (all `Ready c` and
    `Finishing c` with `c ≤ 253`, plus `Poisoned`). -/
theorem hasher_state_decode_encode [HasherRuntime] (ps : incremental.PackedState)
    (hvalid : match ps with | .Ready c => c.val ≤ 253 | .Finishing c => c.val ≤ 253 | .Poisoned => True) :
    (do let s ← incremental.HasherState.encode ps; incremental.HasherState.decode s) = ok ps := by
  have hfin : incremental.HasherState.FINISHING_BIT = 256#u16 := by
    unfold incremental.HasherState.FINISHING_BIT; rfl
  have hpois : incremental.HasherState.POISONED = ok 512#u16 := by
    unfold incremental.HasherState.POISONED incremental.HasherState.encode; rfl
  cases ps with
  | Poisoned =>
    simp only [incremental.HasherState.encode, bind_ok, incremental.HasherState.decode, hpois, ↓reduceIte]
  | Ready c =>
    have hcast : (UScalar.cast .U16 c).val = c.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U16_numBits_eq]; exact Nat.mod_eq_of_lt (by have := c.hBounds; omega)
    have hne : UScalar.cast .U16 c ≠ 512#u16 := fun e => by
      have := congrArg UScalar.val e; rw [hcast, lit] at this; have := c.hBounds; omega
    have hand := cast16_and_256 c
    have hback : UScalar.cast .U8 (UScalar.cast .U16 c) = c := by
      apply uscalar_eq_of_bv; change BitVec.setWidth 8 (BitVec.setWidth 16 c.bv) = c.bv
      ext i hi; simp
    simp only [incremental.HasherState.encode, Std.lift, bind_ok, incremental.HasherState.decode,
               hpois, hfin, hne, ↓reduceIte, hand, bne_self_eq_false, Bool.false_eq_true, hback]
  | Finishing c =>
    have hne : (256#u16 ||| UScalar.cast .U16 c) ≠ 512#u16 := fun e => by
      have hb : (256#16 ||| BitVec.setWidth 16 c.bv) = 512#16 := congrArg UScalar.bv e
      have h8 := congrArg (fun v : BitVec 16 => v[8]) hb
      simp [BitVec.getElem_or] at h8
    have hand_nz : ((256#u16 ||| UScalar.cast .U16 c) &&& 256#u16 != 0#u16) = true := by
      rw [bne_iff_ne]; intro e
      have hb : ((256#16 ||| BitVec.setWidth 16 c.bv) &&& 256#16) = 0#16 := congrArg UScalar.bv e
      have h8 := congrArg (fun v : BitVec 16 => v[8]) hb
      simp [BitVec.getElem_and, BitVec.getElem_or] at h8
    have hback : UScalar.cast .U8 (256#u16 ||| UScalar.cast .U16 c) = c := by
      apply uscalar_eq_of_bv; change BitVec.setWidth 8 (256#16 ||| BitVec.setWidth 16 c.bv) = c.bv
      ext i hi
      have h16 : i < 16 := Nat.lt_trans hi (by decide : 8 < 16)
      rw [BitVec.getElem_setWidth, BitVec.getLsbD_or, bv256_lsb_fin ⟨i, h16⟩, BitVec.getLsbD_setWidth]
      simp [hi, h16, show i ≠ 8 by omega]
    simp only [incremental.HasherState.encode, hfin, Std.lift, bind_ok, incremental.HasherState.decode,
               hpois, hne, ↓reduceIte, hand_nz, hback]

/-- **Theorem (`HasherVerify.hasher_state_from_hint_ready`):** `HasherState::from_hint` ALWAYS
    produces a valid `Ready` state (`(s &&& 256#u16) = 0`, `s ≠ 512#u16`) that decodes back
    to the exact `hintCodeSpec`. -/
theorem hasher_state_from_hint_ready [HasherRuntime] (hint : Option U64) :
    ∃ (c : incremental.HintCode) (s : incremental.HasherState),
      incremental.HasherState.from_hint hint = ok s ∧
      s.val = hintCodeSpec (hint.map UScalar.val) ∧
      (s &&& 256#u16) = 0#u16 ∧ s ≠ 512#u16 ∧
      incremental.HasherState.decode s = ok (.Ready c) ∧ c.val = s.val := by
  obtain ⟨c, hc_ok, hc_spec, hc_le⟩ := hint_code_from_hint_exact hint
  have hdec := hasher_state_decode_encode (.Ready c) hc_le
  simp only [incremental.HasherState.encode, Std.lift, bind_ok] at hdec
  have hcast : (UScalar.cast .U16 c).val = c.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U16_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨c, UScalar.cast .U16 c, ?_, by rw [hcast, hc_spec], cast16_and_256 c, ?_, hdec, hcast.symm⟩
  · simp only [incremental.HasherState.from_hint, hc_ok, bind_ok, incremental.HasherState.encode, Std.lift]
  · intro heq; have := congrArg UScalar.val heq; rw [hcast, lit] at this; omega

/-- **Theorem (`HasherVerify.check_input_room_ok`):** `incremental::check_input_room` succeeds
    with `ok ()` whenever `count + incoming < 2^64`, identically in `dev` and `release`. -/
theorem check_input_room_ok [HasherRuntime] (count : U64) (incoming : Usize)
    (hroom : count.val + incoming.val < 2 ^ 64) :
    incremental.check_input_room count incoming = ok () := by
  have hcast_v : (UScalar.cast .U64 incoming).val = incoming.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt_2_64 incoming)
  have hmax_v : (core.num.U64.MAX).val = 2 ^ 64 - 1 := rfl
  obtain ⟨rem, hrem_ok, hrem_v, hrem_ge⟩ := Checked.succeeds (UScalar.sub_spec
    (x := core.num.U64.MAX) (y := count) (by have := count.hBounds; rw [UScalarTy.U64_numBits_eq] at this; rw [hmax_v]; omega))
  have hrem_w : Std.U64.wrapping_sub core.num.U64.MAX count = rem := wrapSub _ _ _ hrem_ge hrem_v
  have hle : UScalar.cast .U64 incoming ≤ rem :=
    (UScalar.le_equiv ..).mpr (by rw [hcast_v, hrem_v, hmax_v]; omega)
  simp only [incremental.check_input_room, Std.lift, bind_ok, And.intro hrem_ok hrem_w, hle, ↓reduceIte]

/-- **Theorem (`HasherVerify.check_input_room_overflow`):** `incremental::check_input_room`
    fail-stops with `fail .panic` whenever `count + incoming ≥ 2^64` (enforcing BLAKE3's
    `2^64 - 1` byte domain), identically in `dev` and `release`. -/
theorem check_input_room_overflow [HasherRuntime] (count : U64) (incoming : Usize)
    (hover : 2 ^ 64 ≤ count.val + incoming.val) :
    incremental.check_input_room count incoming = fail .panic := by
  have hcast_v : (UScalar.cast .U64 incoming).val = incoming.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt_2_64 incoming)
  have hmax_v : (core.num.U64.MAX).val = 2 ^ 64 - 1 := rfl
  obtain ⟨rem, hrem_ok, hrem_v, hrem_ge⟩ := Checked.succeeds (UScalar.sub_spec
    (x := core.num.U64.MAX) (y := count) (by have := count.hBounds; rw [UScalarTy.U64_numBits_eq] at this; rw [hmax_v]; omega))
  have hrem_w : Std.U64.wrapping_sub core.num.U64.MAX count = rem := wrapSub _ _ _ hrem_ge hrem_v
  have hnle : ¬ (UScalar.cast .U64 incoming ≤ rem) := fun h => by
    have := (UScalar.le_equiv ..).mp h; rw [hcast_v, hrem_v, hmax_v] at this; omega
  let rtArg : core.fmt.rt.Argument := ()
  let fmtArg : core.fmt.Arguments := ()
  have hnd : ∀ (T : Type) (inst : core.fmt.Display T) (v : T),
      hasher_api.core.fmt.rt.Argument.new_display inst v = ok rtArg := fun _ _ _ => rfl
  have han : ∀ {n m : Usize} (p : Std.Array U8 n) (a : Std.Array core.fmt.rt.Argument m),
      hasher_api.core.fmt.Arguments.new p a = ok fmtArg := fun _ _ => rfl
  simp only [incremental.check_input_room, Std.lift, bind_ok, And.intro hrem_ok hrem_w, hnle, ↓reduceIte,
             hnd, han]

/-- **Theorem (`HasherVerify.mark_finishing_exact`):** `Hasher::mark_finishing` fail-stops
    if `POISONED` (`512#u16`, `#465`), otherwise sets `FINISHING_BIT` (`256#u16`) while
    preserving the low `HintCode` byte, returning `true` iff `FINISHING_BIT` was already set. -/
theorem mark_finishing_exact [rt : HasherRuntime] (hc : RuntimeContract rt) (h : incremental.Hasher) :
    (h.state = 512#u16 → incremental.Hasher.mark_finishing h = fail .panic) ∧
    (h.state ≠ 512#u16 →
      incremental.Hasher.mark_finishing h =
        ok (decide ((h.state &&& 256#u16) ≠ 0#u16), { h with state := h.state ||| 256#u16 })) := by
  have hfin : incremental.HasherState.FINISHING_BIT = 256#u16 := by
    unfold incremental.HasherState.FINISHING_BIT; rfl
  constructor
  · intro hp
    have hfail := (hc.assert_not_poisoned_exact h).2 hp
    simp only [incremental.Hasher.mark_finishing, incremental.Hasher.assert_not_poisoned, hfail, bind_fail]
  · intro hnp
    have hok := (hc.assert_not_poisoned_exact h).1 hnp
    simp only [incremental.Hasher.mark_finishing, incremental.Hasher.assert_not_poisoned, hok, bind_ok,
               hfin, Std.lift]
    congr 1; congr 1
    by_cases hz : (h.state &&& 256#u16) = 0#u16
    · simp [hz]
    · simp [hz]

/-- **Theorem (`HasherVerify.clear_finishing_exact`):** `Hasher::clear_finishing` clears
    only `FINISHING_BIT` (`256#u16`), preserving every `HintCode` on rollback (so
    `clear_finishing (mark_finishing h) = ok h` for every `Ready` hasher) and never
    un-poisoning a `POISONED` (`512#u16`) hasher. -/
theorem clear_finishing_exact [rt : HasherRuntime] (hc : RuntimeContract rt) (h : incremental.Hasher) :
    incremental.Hasher.clear_finishing h = ok { h with state := h.state &&& ~~~256#u16 } ∧
    ((h.state &&& 256#u16) = 0#u16 → h.state ≠ 512#u16 →
      (do let (was, h1) ← incremental.Hasher.mark_finishing h
          let h2 ← incremental.Hasher.clear_finishing h1
          ok (was, h2)) = ok (false, h)) ∧
    (h.state = 512#u16 → incremental.Hasher.clear_finishing h = ok h) := by
  have hfin : incremental.HasherState.FINISHING_BIT = 256#u16 := by
    unfold incremental.HasherState.FINISHING_BIT; rfl
  have hcl : incremental.Hasher.clear_finishing h = ok { h with state := h.state &&& ~~~256#u16 } := by
    simp only [incremental.Hasher.clear_finishing, hfin, Std.lift, bind_ok]
  refine ⟨hcl, ?_, ?_⟩
  · intro hready hnp
    rw [(mark_finishing_exact hc h).2 hnp, bind_ok, decide_eq_false (not_not.mpr hready)]
    have hrest : (h.state ||| 256#u16) &&& ~~~256#u16 = h.state := by
      apply uscalar_eq_of_bv
      have hr : h.state.bv &&& 256#16 = 0#16 := congrArg UScalar.bv hready
      change (h.state.bv ||| 256#16) &&& ~~~256#16 = h.state.bv
      ext i hi
      rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, bv256_bit i hi]
      by_cases h8 : i = 8
      · subst h8
        have hbit := congrArg (fun v : BitVec 16 => v[8]) hr
        simp [BitVec.getElem_and] at hbit
        simp [hbit]
      · simp [h8]
    change (do let h2 ← incremental.Hasher.clear_finishing { h with state := h.state ||| 256#u16 }
               ok (false, h2)) = ok (false, h)
    simp only [incremental.Hasher.clear_finishing, hfin, Std.lift, bind_ok, hrest]
  · intro hp
    rw [hcl]
    have h512 : h.state &&& ~~~256#u16 = h.state := by
      rw [hp]; decide
    rw [h512]

/-- **Theorem (`HasherVerify.domain_is_plain_exact`):** `Domain::is_plain` returns `true` iff
    `flags = 0#u8`. -/
theorem domain_is_plain_exact [HasherRuntime] (d : domain.Domain) :
    domain.Domain.is_plain d = ok (decide (d.flags = 0#u8)) := rfl

/-- Helper: `ChunkState::count` exact value (`64 * blocks_compressed + buf_len`). -/
theorem chunk_state_count_val [HasherRuntime] (cs : hasher.ChunkState)
    (hblk : cs.blocks_compressed.val ≤ 16) (hbuf : cs.buf_len.val ≤ 64) :
    ∃ r : Usize, hasher.ChunkState.count cs = ok r ∧
      r.val = 64 * cs.blocks_compressed.val + cs.buf_len.val := by
  have hb_v : (UScalar.cast .Usize cs.blocks_compressed).val = cs.blocks_compressed.val := by
    rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by omega)
  have hf_v : (UScalar.cast .Usize cs.buf_len).val = cs.buf_len.val := by
    rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by omega)
  have h64 : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
  obtain ⟨m, hm_ok, hm_v⟩ := Checked.succeeds (UScalar.mul_spec
    (x := BLOCK_LEN) (y := UScalar.cast .Usize cs.blocks_compressed)
    (by rw [h64, lit, hb_v]; have := usize_max_ge; omega))
  have hm_w : Std.Usize.wrapping_mul BLOCK_LEN (UScalar.cast .Usize cs.blocks_compressed) = m :=
    wrapMulAny _ _ _ hm_v
  rw [h64, lit, hb_v] at hm_v
  obtain ⟨s, hs_ok, hs_v⟩ := Checked.succeeds (UScalar.add_spec
    (x := m) (y := UScalar.cast .Usize cs.buf_len)
    (by rw [hm_v, hf_v]; have := usize_max_ge; omega))
  have hs_w : Std.Usize.wrapping_add m (UScalar.cast .Usize cs.buf_len) = s := wrapAdd _ _ _ hs_v
  rw [hm_v, hf_v] at hs_v
  refine ⟨s, ?_, hs_v⟩
  simp only [hasher.ChunkState.count, Std.lift, bind_ok, And.intro hm_ok hm_w, And.intro hs_ok hs_w]

/-- **Theorem (`HasherVerify.hasher_core_count_exact`):** For any valid chunk state within
    BLAKE3's `2^64 - 1` byte domain (`chunk_counter * 1024 + chunk.count < 2^64`),
    `HasherCore::count` returns `chunk_counter * 1024 + chunk.count` with zero overflow,
    identically in `dev` and `release`. -/
theorem hasher_core_count_exact [HasherRuntime] (core : incremental.HasherCore)
    (hblk : core.chunk_state.blocks_compressed.val ≤ 16)
    (hbuf : core.chunk_state.buf_len.val ≤ 64)
    (hdom : core.chunk_state.chunk_counter.val * 1024 +
      (64 * core.chunk_state.blocks_compressed.val + core.chunk_state.buf_len.val) < 2 ^ 64) :
    ∃ r : U64, incremental.HasherCore.count core = ok r ∧
      r.val = core.chunk_state.chunk_counter.val * 1024 +
        (64 * core.chunk_state.blocks_compressed.val + core.chunk_state.buf_len.val) := by
  have h1024_eq : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have h1024 : (UScalar.cast .U64 CHUNK_LEN).val = 1024 := by
    rw [h1024_eq, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, lit]; decide
  obtain ⟨m, hm_ok, hm_v⟩ := Checked.succeeds (UScalar.mul_spec
    (x := core.chunk_state.chunk_counter) (y := UScalar.cast .U64 CHUNK_LEN)
    (by rw [h1024, UScalar.max, UScalarTy.U64_numBits_eq]; omega))
  have hm_w : Std.U64.wrapping_mul core.chunk_state.chunk_counter (UScalar.cast .U64 CHUNK_LEN) = m :=
    wrapMulAny _ _ _ hm_v
  rw [h1024] at hm_v
  obtain ⟨cc, hcc_ok, hcc_v⟩ := chunk_state_count_val core.chunk_state hblk hbuf
  have hcc64_v : (UScalar.cast .U64 cc).val = cc.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt_2_64 cc)
  obtain ⟨tot, htot_ok, htot_v⟩ := Checked.succeeds (UScalar.add_spec
    (x := m) (y := UScalar.cast .U64 cc)
    (by rw [hm_v, hcc64_v, hcc_v, UScalar.max, UScalarTy.U64_numBits_eq]; omega))
  have htot_w : Std.U64.wrapping_add m (UScalar.cast .U64 cc) = tot := wrapAdd _ _ _ htot_v
  rw [hm_v, hcc64_v, hcc_v] at htot_v
  refine ⟨tot, ?_, htot_v⟩
  simp only [incremental.HasherCore.count, hasher.ChunkState.impl.chunk_counter, Std.lift, bind_ok,
             And.intro hm_ok hm_w, hcc_ok, And.intro htot_ok htot_w]

/-- **Theorem (`HasherVerify.hasher_count_exact`):** `Hasher::count` returns the exact total
    incorporated byte count `core.count + stage.len` without overflow when `< 2^64`. -/
theorem hasher_count_exact [rt : HasherRuntime] (hc : RuntimeContract rt) (h : incremental.Hasher)
    (hblk : h.core.chunk_state.blocks_compressed.val ≤ 16)
    (hbuf : h.core.chunk_state.buf_len.val ≤ 64)
    (hroom : h.core.chunk_state.chunk_counter.val * 1024 +
      (64 * h.core.chunk_state.blocks_compressed.val + h.core.chunk_state.buf_len.val) +
      h.stage.staged_len.val < 2 ^ 64) :
    ∃ r : U64, incremental.Hasher.count h = ok r ∧
      r.val = h.core.chunk_state.chunk_counter.val * 1024 +
        (64 * h.core.chunk_state.blocks_compressed.val + h.core.chunk_state.buf_len.val) +
        h.stage.staged_len.val := by
  obtain ⟨c0, hc0_ok, hc0_v⟩ :=
    hasher_core_count_exact h.core hblk hbuf (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hroom)
  have hst_v : (UScalar.cast .U64 h.stage.staged_len).val = h.stage.staged_len.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt_2_64 h.stage.staged_len)
  obtain ⟨tot, htot_ok, htot_v⟩ := Checked.succeeds (UScalar.add_spec
    (x := c0) (y := UScalar.cast .U64 h.stage.staged_len)
    (by rw [hc0_v, hst_v, UScalar.max, UScalarTy.U64_numBits_eq]; omega))
  have htot_w : Std.U64.wrapping_add c0 (UScalar.cast .U64 h.stage.staged_len) = tot :=
    wrapAdd _ _ _ htot_v
  rw [hc0_v, hst_v] at htot_v
  refine ⟨tot, ?_, htot_v⟩
  simp only [incremental.Hasher.count, hc0_ok, bind_ok, incremental.stage.Stage.len,
             hc.stage_len_exact, Std.lift, And.intro htot_ok htot_w]

/-- **Theorem (`HasherVerify.is_plain_single_chunk_staged_exact`):**
    `Hasher::is_plain_single_chunk_staged` returns `true` iff `stage.len ≤ 1024`,
    `core.count = 0`, and `domain.flags = 0` (plain mode). -/
theorem is_plain_single_chunk_staged_exact [rt : HasherRuntime] (hc : RuntimeContract rt)
    (h : incremental.Hasher)
    (hblk : h.core.chunk_state.blocks_compressed.val ≤ 16)
    (hbuf : h.core.chunk_state.buf_len.val ≤ 64)
    (hdom : h.core.chunk_state.chunk_counter.val * 1024 +
      (64 * h.core.chunk_state.blocks_compressed.val + h.core.chunk_state.buf_len.val) < 2 ^ 64) :
    incremental.Hasher.is_plain_single_chunk_staged h =
      ok (decide (h.stage.staged_len.val ≤ 1024 ∧
        h.core.chunk_state.chunk_counter.val = 0 ∧
        h.core.chunk_state.blocks_compressed.val = 0 ∧
        h.core.chunk_state.buf_len.val = 0 ∧
        h.core.domain.flags = 0#u8)) := by
  have h1024_eq : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have h1024 : (CHUNK_LEN).val = 1024 := by rw [h1024_eq, lit]
  by_cases hst : h.stage.staged_len.val ≤ 1024
  · have hst' : h.stage.staged_len ≤ CHUNK_LEN := (UScalar.le_equiv ..).mpr (by rw [h1024]; exact hst)
    obtain ⟨c0, hc0_ok, hc0_v⟩ := hasher_core_count_exact h.core hblk hbuf hdom
    have hc0_zero : (c0 = 0#u64) ↔
        (h.core.chunk_state.chunk_counter.val = 0 ∧
         h.core.chunk_state.blocks_compressed.val = 0 ∧
         h.core.chunk_state.buf_len.val = 0) := by
      constructor
      · intro heq; have := congrArg UScalar.val heq; rw [hc0_v, lit] at this; omega
      · rintro ⟨h1, h2, h3⟩; apply UScalar.eq_of_val_eq; rw [hc0_v, h1, h2, h3, lit]
    simp only [incremental.Hasher.is_plain_single_chunk_staged, incremental.stage.Stage.len,
               hc.stage_len_exact, bind_ok, hst', ↓reduceIte, hc0_ok, domain.Domain.is_plain]
    by_cases hz : c0 = 0#u64
    · obtain ⟨h1, h2, h3⟩ := hc0_zero.mp hz
      simp [hz, hst, h1, h2, h3]
    · have hnz : ¬ (h.core.chunk_state.chunk_counter.val = 0 ∧
          h.core.chunk_state.blocks_compressed.val = 0 ∧
          h.core.chunk_state.buf_len.val = 0) := fun t => hz (hc0_zero.mpr t)
      simp only [hz, ↓reduceIte]
      congr 1; symm; rw [decide_eq_false_iff_not]; intro ⟨_, h1, h2, h3, _⟩; exact hnz ⟨h1, h2, h3⟩
  · have hnst : ¬ (h.stage.staged_len ≤ CHUNK_LEN) :=
      fun t => hst (by have := (UScalar.le_equiv ..).mp t; rw [h1024] at this; exact this)
    simp only [incremental.Hasher.is_plain_single_chunk_staged, incremental.stage.Stage.len,
               hc.stage_len_exact, bind_ok, hnst, ↓reduceIte]
    congr 1; symm; rw [decide_eq_false_iff_not]; intro ⟨hs, _⟩; exact hst hs

end HasherVerify
