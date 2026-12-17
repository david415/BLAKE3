import Contract

/-! Construction, key extraction, and 16 KiB SIMD group-push proofs for
    `blake3_servil_core::incremental::{Hasher, HasherCore}`:
    - `Hasher::{from_core_state, from_core, is_plain, fresh_key, take_held}`
    - `HasherCore::{count, merge_cv_stack, push_cv, push_group}` -/
open Aeneas Aeneas.Std Result inc_api Checked
namespace IncVerify

theorem stage_len_eq : incremental.STAGE_LEN = ok 16384#usize := by
  have hmax := usize_max_ge
  obtain ⟨c, hc, hcv⟩ := Checked.succeeds (UScalar.mul_spec (x := 16#usize) (y := 1024#usize) (by
    change 16 * 1024 ≤ UScalar.max .Usize; omega))
  have hceq : c = 16384#usize := UScalar.eq_of_val_eq (by simpa using hcv)
  subst hceq
  simp only [incremental.STAGE_LEN, CHUNK_LEN, hc]

theorem push_group_chunks_eq : incremental.HasherCore.push_group.CHUNKS = ok 16#u64 := by
  have hdiv : 16384#usize / 1024#usize = ok 16#usize := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := 16384#usize) (y := 1024#usize) (by decide)
    have hqeq : q = 16#usize := UScalar.eq_of_val_eq (by simpa using hqv)
    subst hqeq; exact hq
  have hcast : UScalar.cast .U64 16#usize = 16#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; decide)
  simp only [incremental.HasherCore.push_group.CHUNKS, stage_len_eq, CHUNK_LEN, hdiv, hcast, bind_ok]

theorem hasher_ones_exact (x : U64) :
    ∃ n : Usize, hasher.ones x = ok n ∧ n.val = popcount64 x := by
  have hpc := popcount64_le x
  have hnb := usize_numBits_ge32
  let u32 : U32 := UScalar.ofNatCore (popcount64 x) (by rw [UScalarTy.U32_numBits_eq]; omega)
  refine ⟨UScalar.cast .Usize u32, by simp only [hasher.ones, core.num.U64.count_ones, bind_ok]; rfl, ?_⟩
  rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : popcount64 x < 2 ^ 32)
    (Nat.pow_le_pow_right (by decide) hnb))

theorem core_count_exact [rt : IncRuntime] (hc : IncContract rt) (c : incremental.HasherCore)
    (hwf : CoreWF c) :
    ∃ n : U64, incremental.HasherCore.count c = ok n ∧
      n.val = 1024 * c.chunk_state.counter.val + c.chunk_state.buf.length := by
  have h1024 : (UScalar.cast .U64 CHUNK_LEN).val = 1024 := by
    rw [CHUNK_LEN, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; decide
  obtain ⟨b, hb_ok, hb_v⟩ := hc.chunk_count_exact c.chunk_state hwf.buf_le
  have hb_cast : (UScalar.cast .U64 b).val = c.chunk_state.buf.length := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hb_v]; exact Nat.mod_eq_of_lt (by have := hwf.buf_le; omega)
  obtain ⟨m, ⟨hm_ok, hm_w⟩, hm_v⟩ := mul_u64_both c.chunk_state.counter (UScalar.cast .U64 CHUNK_LEN)
    (by rw [h1024]; have := hwf.total_lt; omega)
  obtain ⟨tot, ⟨ht_ok, ht_w⟩, ht_v⟩ := add_u64_both m (UScalar.cast .U64 b)
    (by rw [hm_v, h1024, hb_cast]; have := hwf.total_lt; omega)
  refine ⟨tot, ?_, by rw [ht_v, hm_v, h1024, hb_cast]; omega⟩
  simp only [incremental.HasherCore.count, hasher.ChunkState.chunk_counter, hc.chunk_counter_exact,
             hasher.ChunkState.count, hb_ok, Std.lift, And.intro hm_ok hm_w,
             And.intro ht_ok ht_w, bind_ok]

theorem check_input_room_ok (count : U64) (incoming : Usize)
    (hroom : count.val + incoming.val < 2 ^ 64) :
    incremental.check_input_room count incoming = ok () := by
  have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
  have hle : count.val ≤ core.num.U64.MAX.val := by
    have hb := count.hBounds; rw [UScalarTy.U64_numBits_eq] at hb; omega
  obtain ⟨rem, ⟨hr_ok, hr_w⟩, hr_v⟩ := sub_u64_both core.num.U64.MAX count hle
  have hin : (UScalar.cast .U64 incoming).val = incoming.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt_u64 incoming)
  have hcmp : UScalar.cast .U64 incoming ≤ rem := by
    change (UScalar.cast .U64 incoming).val ≤ rem.val
    rw [hin, hr_v, hmax]; omega
  simp only [incremental.check_input_room, Std.lift, And.intro hr_ok hr_w, hcmp, ↓reduceIte, bind_ok]

theorem check_input_room_overflow (count : U64) (incoming : Usize)
    (hover : 2 ^ 64 ≤ count.val + incoming.val) :
    incremental.check_input_room count incoming = fail .panic := by
  have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
  have hle : count.val ≤ core.num.U64.MAX.val := by
    have hb := count.hBounds; rw [UScalarTy.U64_numBits_eq] at hb; omega
  obtain ⟨rem, ⟨hr_ok, hr_w⟩, hr_v⟩ := sub_u64_both core.num.U64.MAX count hle
  have hin : (UScalar.cast .U64 incoming).val = incoming.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt_u64 incoming)
  have hcmp : ¬ (UScalar.cast .U64 incoming ≤ rem) := by
    intro h; change (UScalar.cast .U64 incoming).val ≤ rem.val at h
    rw [hin, hr_v, hmax] at h; omega
  let rtArg : core.fmt.rt.Argument := ()
  let fmtArg : core.fmt.Arguments := ()
  have hnd : ∀ (T : Type) (inst : core.fmt.Display T) (v : T),
      core.fmt.rt.Argument.new_display inst v = ok rtArg := fun _ _ _ => rfl
  have han : ∀ {n m : Usize} (p : Std.Array U8 n) (a : Std.Array core.fmt.rt.Argument m),
      core.fmt.Arguments.new p a = ok fmtArg := fun _ _ => rfl
  simp only [incremental.check_input_room, Std.lift, And.intro hr_ok hr_w, hcmp, ↓reduceIte,
             hnd, han, bind_ok]

/-- **Theorem (`IncVerify.from_core_state_exact`):** `Hasher::from_core_state`
    initializes an empty stage with the supplied `core` and `state`. -/
theorem from_core_state_exact [rt : IncRuntime] (hc : IncContract rt)
    (core : incremental.HasherCore) (state : incremental.HasherState) :
    incremental.Hasher.from_core_state core state = ok ⟨core, ⟨[]⟩, state⟩ := by
  simp only [incremental.Hasher.from_core_state, incremental.stage.Stage.new, hc.stage_new_exact, bind_ok]

/-- **Theorem (`IncVerify.from_core_exact`):** `Hasher::from_core` initializes
    an empty stage and `READY_NONE` (`0#u16`) state. -/
theorem from_core_exact [rt : IncRuntime] (hc : IncContract rt)
    (core : incremental.HasherCore) :
    incremental.Hasher.from_core core = ok ⟨core, ⟨[]⟩, 0#u16⟩ := by
  simp only [incremental.Hasher.from_core, incremental.HasherState.READY_NONE,
             incremental.HasherState.encode, incremental.HintCode.NONE,
             incremental.Hasher.from_core_state, incremental.stage.Stage.new, hc.stage_new_exact,
             Std.lift, bind_ok]
  rfl

/-- **Theorem (`IncVerify.is_plain_exact`):** `Hasher::is_plain` returns `true`
    iff `core.domain.flags = 0#u8`. -/
theorem is_plain_exact [IncRuntime] (h : incremental.Hasher) :
    incremental.Hasher.is_plain h = ok (decide (h.core.domain.flags = 0#u8)) := by
  simp only [incremental.Hasher.is_plain, domain.Domain.is_plain]

/-- **Theorem (`IncVerify.fresh_key_ok`):** On a fresh core (`count = 0`),
    `Hasher::fresh_key` returns `core.domain.key`. -/
theorem fresh_key_ok [rt : IncRuntime] (hc : IncContract rt) (h : incremental.Hasher)
    (hwf : CoreWF h.core) (hctr : h.core.chunk_state.counter.val = 0)
    (hbuf : h.core.chunk_state.buf = []) :
    incremental.Hasher.fresh_key h = ok h.core.domain.key := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc h.core hwf
  have hcnt0 : cnt = 0#u64 := UScalar.eq_of_val_eq (by rw [hcnt_v, hctr, hbuf]; rfl)
  simp only [incremental.Hasher.fresh_key, hcnt_ok, hcnt0, bind_ok, ↓reduceIte,
             hasher.ChunkState.cv, hc.chunk_cv_fresh _ hctr hbuf, hwf.key_eq]

/-- **Theorem (`IncVerify.fresh_key_nonfresh_refused`):** On any non-fresh core
    (`count > 0`), `Hasher::fresh_key` fails closed with `panic`. -/
theorem fresh_key_nonfresh_refused [rt : IncRuntime] (hc : IncContract rt) (h : incremental.Hasher)
    (hwf : CoreWF h.core)
    (hpos : 0 < 1024 * h.core.chunk_state.counter.val + h.core.chunk_state.buf.length) :
    incremental.Hasher.fresh_key h = fail .panic := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc h.core hwf
  have hne : cnt ≠ 0#u64 := by
    intro heq; rw [heq] at hcnt_v; change 0 = _ at hcnt_v; omega
  let fmtArg : core.fmt.Arguments := ()
  have hfs : ∀ s : Str, core.fmt.Arguments.from_str s = ok fmtArg := fun _ => rfl
  simp only [incremental.Hasher.fresh_key, hcnt_ok, hne, ↓reduceIte, hfs, bind_ok]

/-- **Theorem (`IncVerify.push_group_overflow_refused`):** `HasherCore::push_group`
    refuses any group that would reach or exceed `2^64` total message bytes. -/
theorem push_group_overflow_refused [rt : IncRuntime] (hc : IncContract rt)
    (c : incremental.HasherCore) (hwf : CoreWF c) (res : A U8 64#usize)
    (hover : 2 ^ 64 ≤ 1024 * c.chunk_state.counter.val + c.chunk_state.buf.length + 16384) :
    incremental.HasherCore.push_group c res = fail .panic := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc c hwf
  have hroom := check_input_room_overflow cnt 16384#usize (by rw [hcnt_v]; change 2 ^ 64 ≤ _ + 16384; omega)
  simp only [incremental.HasherCore.push_group, hcnt_ok, stage_len_eq, hroom, bind_ok, bind_fail]

/-- **Theorem (`IncVerify.push_group_nonempty_chunk_refused`):** `HasherCore::push_group`
    fails closed with `assertionFailure` if the active chunk buffer is non-empty (`dev` and `release`). -/
theorem push_group_nonempty_chunk_refused [rt : IncRuntime] (hc : IncContract rt)
    (c : incremental.HasherCore) (hwf : CoreWF c) (res : A U8 64#usize)
    (hroom : 1024 * c.chunk_state.counter.val + c.chunk_state.buf.length + 16384 < 2 ^ 64)
    (hnonempty : 0 < c.chunk_state.buf.length) :
    incremental.HasherCore.push_group c res = fail .assertionFailure := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc c hwf
  have hr := check_input_room_ok cnt 16384#usize (by rw [hcnt_v]; change _ + 16384 < 2 ^ 64; omega)
  obtain ⟨b, hb_ok, hb_v⟩ := hc.chunk_count_exact c.chunk_state hwf.buf_le
  have hbne : b ≠ 0#usize := by intro heq; rw [heq] at hb_v; change 0 = _ at hb_v; omega
  simp only [incremental.HasherCore.push_group, hcnt_ok, stage_len_eq, hr,
             hasher.ChunkState.chunk_counter, hc.chunk_counter_exact,
             hasher.ChunkState.count, hb_ok, massert, hbne, ↓reduceIte, bind_ok, bind_fail]

/-- **Theorem (`IncVerify.push_group_unaligned_counter_refused`):** `HasherCore::push_group`
    fails closed with `assertionFailure` if `chunk_counter % 16 ≠ 0` (`dev` and `release`). -/
theorem push_group_unaligned_counter_refused [rt : IncRuntime] (hc : IncContract rt)
    (c : incremental.HasherCore) (hwf : CoreWF c) (res : A U8 64#usize)
    (hroom : 1024 * c.chunk_state.counter.val + 16384 < 2 ^ 64)
    (hempty : c.chunk_state.buf = [])
    (hunaligned : c.chunk_state.counter.val % 16 ≠ 0) :
    incremental.HasherCore.push_group c res = fail .assertionFailure := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc c hwf
  have hr := check_input_room_ok cnt 16384#usize (by rw [hcnt_v, hempty]; simp; change _ + 16384 < 2 ^ 64; omega)
  obtain ⟨b, hb_ok, hb_v⟩ := hc.chunk_count_exact c.chunk_state hwf.buf_le
  have hb0 : b = 0#usize := UScalar.eq_of_val_eq (by rw [hb_v, hempty]; rfl)
  obtain ⟨rem, hrem_ok, hrem_v⟩ := Checked.succeeds (UScalar.rem_spec (x := c.chunk_state.counter) (y := 16#u64) (by decide))
  have hrem_ne : rem ≠ 0#u64 := by intro heq; rw [heq] at hrem_v; change 0 = c.chunk_state.counter.val % 16 at hrem_v; omega
  simp only [incremental.HasherCore.push_group, hcnt_ok, stage_len_eq, hr,
             hasher.ChunkState.chunk_counter, hc.chunk_counter_exact,
             hasher.ChunkState.count, hb_ok, hb0, massert, ↓reduceIte,
             push_group_chunks_eq, hrem_ok, hrem_ne, bind_ok, bind_fail]

private theorem slice_lo_32 (res : A U8 64#usize) :
    ∃ (s : S U8) (a : A U8 32#usize),
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) res { «end» := OUT_LEN } = ok s ∧
      core.array.TryFromSharedArraySlice.try_from 32#usize s = ok (.Ok a) ∧
      a.val = res.val.take 32 := by
  have hlen : res.val.length = 64 := res.property
  have hle : (32#usize : Usize).val ≤ (Std.Array.to_slice res).length := by
    simp [Std.Array.to_slice, Slice.length, hlen]
  have hidx_eq : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) res { «end» := OUT_LEN } =
      ok (Slice.from (List.slice 0 32 (Std.Array.to_slice res).val) (by
        have h1 : (List.slice 0 32 (Std.Array.to_slice res).val).length ≤ (Std.Array.to_slice res).val.length := by
          simp [List.slice, List.length_take]
        exact le_trans h1 (Std.Array.to_slice res).property)) := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
               core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
               core.slice.index.SliceIndexRangeToUsizeSlice.index, OUT_LEN]
    rw [ite_eq_left hle]; rfl
  let s : S U8 := Slice.from (List.slice 0 32 (Std.Array.to_slice res).val) (by
    have h1 : (List.slice 0 32 (Std.Array.to_slice res).val).length ≤ (Std.Array.to_slice res).val.length := by
      simp [List.slice, List.length_take]
    exact le_trans h1 (Std.Array.to_slice res).property)
  have hs_val : s.val = res.val.take 32 := by simp [s, Std.Array.to_slice, List.slice]
  have hlen32 : s.val.length = 32 := by rw [hs_val, List.length_take, hlen]; decide
  have hslen : s.len = 32#usize := UScalar.eq_of_val_eq (by
    rw [Slice.len, UScalar.ofNatCore_val_eq]; exact hlen32)
  refine ⟨s, Std.Array.from s.val hlen32, hidx_eq, ?_, by rw [Std.Array.from_val, hs_val]⟩
  simp only [core.array.TryFromSharedArraySlice.try_from, hslen, ↓reduceDIte]

private theorem slice_hi_32 (res : A U8 64#usize) :
    ∃ (s : S U8) (a : A U8 32#usize),
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) res { start := OUT_LEN } = ok s ∧
      core.array.TryFromSharedArraySlice.try_from 32#usize s = ok (.Ok a) ∧
      a.val = res.val.drop 32 := by
  have hlen : res.val.length = 64 := res.property
  have hle : (32#usize : Usize).val ≤ (Std.Array.to_slice res).length := by
    simp [Std.Array.to_slice, Slice.length, hlen]
  let s : S U8 := (Std.Array.to_slice res).drop 32#usize
  have hidx_eq : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) res { start := OUT_LEN } = ok s := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
               core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice,
               core.slice.index.SliceIndexRangeFromUsizeSlice.index, OUT_LEN]
    rw [ite_eq_left hle]
  have hs_val : s.val = res.val.drop 32 := by simp [s, Std.Array.to_slice, Slice.drop]
  have hlen32 : s.val.length = 32 := by rw [hs_val, List.length_drop, hlen]
  have hslen : s.len = 32#usize := UScalar.eq_of_val_eq (by
    rw [Slice.len, UScalar.ofNatCore_val_eq]; exact hlen32)
  refine ⟨s, Std.Array.from s.val hlen32, hidx_eq, ?_, by rw [Std.Array.from_val, hs_val]⟩
  simp only [core.array.TryFromSharedArraySlice.try_from, hslen, ↓reduceDIte]

/-- **Theorem (`IncVerify.push_group_first_group_two_halves`):** At `counter = 0`
    (with an empty stack and empty chunk), `HasherCore::push_group` pushes BOTH
    halves `res[0..32]` (at chunk `0`) and `res[32..64]` (at chunk `8`) in exact
    left-then-right order and advances `chunk_counter` to `16`. -/
theorem push_group_first_group_two_halves [rt : IncRuntime] (hc : IncContract rt)
    (c : incremental.HasherCore) (hwf : CoreWF c) (res : A U8 64#usize)
    (hctr0 : c.chunk_state.counter = 0#u64) (hbuf : c.chunk_state.buf = [])
    (hstack : c.cv_stack.entries = []) :
    ∃ c', incremental.HasherCore.push_group c res = ok c' ∧
      c'.domain = c.domain ∧
      c'.chunk_state.counter.val = 16 ∧
      c'.chunk_state.buf = [] ∧
      c'.cv_stack.entries.map (·.val) = [res.val.take 32, res.val.drop 32] := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc c hwf
  have hr := check_input_room_ok cnt 16384#usize (by rw [hcnt_v, hctr0, hbuf]; decide)
  obtain ⟨b, hb_ok, hb_v⟩ := hc.chunk_count_exact c.chunk_state hwf.buf_le
  have hb0 : b = 0#usize := UScalar.eq_of_val_eq (by rw [hb_v, hbuf]; rfl)
  have hrem0 : 0#u64 % 16#u64 = ok 0#u64 := by
    obtain ⟨q, hq, hqv⟩ := Checked.succeeds (UScalar.rem_spec (x := 0#u64) (y := 16#u64) (by decide))
    have : q = 0#u64 := UScalar.eq_of_val_eq (by simpa using hqv); subst this; exact hq
  have hdiv8 : 16#u64 / 2#u64 = ok 8#u64 := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := 16#u64) (y := 2#u64) (by decide)
    have : q = 8#u64 := UScalar.eq_of_val_eq (by simpa using hqv); subst this; exact hq
  obtain ⟨sl0, a0, hsl0_ok, ha0_ok, ha0_v⟩ := slice_lo_32 res
  obtain ⟨sl1, a1, hsl1_ok, ha1_ok, ha1_v⟩ := slice_hi_32 res
  obtain ⟨o0, ho0_ok, ho0_v⟩ := hasher_ones_exact 0#u64
  have hpc0 : popcount64 0#u64 = 0 := by decide
  obtain ⟨s0, hs0_ok, _, hs0_len, hs0_eq⟩ := hc.cvstack_merge_exact c.cv_stack
    ⟨c.domain.key, c.domain.flags, c.chunk_state.platform⟩ o0
  have hs0_nil : s0.entries = [] := by
    rw [hs0_eq (by rw [hstack]; exact Nat.zero_le _), hstack]
  obtain ⟨o8, ho8_ok, ho8_v⟩ := hasher_ones_exact 8#u64
  have hpc8 : popcount64 8#u64 = 1 := by decide
  obtain ⟨s1, hs1_ok, _, _, hs1_eq⟩ := hc.cvstack_merge_exact ⟨s0.entries ++ [a0], s0.data⟩
    ⟨c.domain.key, c.domain.flags, c.chunk_state.platform⟩ o8
  have hs1_single : s1.entries = [a0] := by
    rw [hs1_eq (by rw [hs0_nil, ho8_v, hpc8]; simp), hs0_nil]; rfl
  obtain ⟨ch', hch_ok, _, _, _, hch_buf, hch_ctr⟩ := hc.chunk_advance_exact c.chunk_state 16#u64
    (by rw [hctr0]; decide)
  have hpush0 : incremental.HasherCore.push_cv c a0 0#u64 = ok { c with cv_stack := ⟨s0.entries ++ [a0], s0.data⟩ } := by
    simp only [incremental.HasherCore.push_cv, incremental.HasherCore.merge_cv_stack, ho0_ok,
               inc_api.hasher.ChunkState.platform, hc.chunk_platform_exact, incremental.kernels_on,
               hc.kernels_on_exact, hasher.CvStack.merge, hs0_ok, hasher.CvStack.push,
               hc.cvstack_push_exact, bind_ok]
  have hpush1 : incremental.HasherCore.push_cv { c with cv_stack := ⟨s0.entries ++ [a0], s0.data⟩ } a1 8#u64 =
      ok { c with cv_stack := ⟨s1.entries ++ [a1], s1.data⟩ } := by
    simp only [incremental.HasherCore.push_cv, incremental.HasherCore.merge_cv_stack, ho8_ok,
               inc_api.hasher.ChunkState.platform, hc.chunk_platform_exact, incremental.kernels_on,
               hc.kernels_on_exact, hasher.CvStack.merge, hs1_ok, hasher.CvStack.push,
               hc.cvstack_push_exact, bind_ok]
  refine ⟨{ c with chunk_state := ch', cv_stack := ⟨s1.entries ++ [a1], s1.data⟩ }, ?_, rfl,
          by rw [hch_ctr, hctr0]; rfl, by rw [hch_buf, hbuf],
          by rw [hs1_single]; simp [ha0_v, ha1_v]⟩
  simp only [incremental.HasherCore.push_group, hcnt_ok, stage_len_eq, hr,
             hasher.ChunkState.chunk_counter, hc.chunk_counter_exact,
             hasher.ChunkState.count, hb_ok, hb0, massert, ↓reduceIte,
             push_group_chunks_eq, hctr0, hrem0, hsl0_ok, ha0_ok,
             core.result.Result.unwrap, hpush0, hsl1_ok, ha1_ok, hdiv8, hpush1,
             hasher.ChunkState.advance_chunks, hch_ok, bind_ok]

/-- **Theorem (`IncVerify.push_group_later_group_single_cv`):** For any aligned
    `counter > 0` (`counter % 16 = 0`) with empty chunk and room `< 2^64`,
    `HasherCore::push_group` merges `cv_stack` to `popcount64 counter`, pushes
    the single 32-byte CV `res[0..32]`, and advances `chunk_counter` by `16`. -/
theorem push_group_later_group_single_cv [rt : IncRuntime] (hc : IncContract rt)
    (c : incremental.HasherCore) (hwf : CoreWF c) (res : A U8 64#usize)
    (hpos : 0 < c.chunk_state.counter.val)
    (haligned : c.chunk_state.counter.val % 16 = 0)
    (hbuf : c.chunk_state.buf = [])
    (hroom : 1024 * c.chunk_state.counter.val + 16384 < 2 ^ 64) :
    ∃ c', incremental.HasherCore.push_group c res = ok c' ∧
      c'.domain = c.domain ∧
      c'.chunk_state.counter.val = c.chunk_state.counter.val + 16 ∧
      c'.cv_stack.entries.length = min c.cv_stack.entries.length (popcount64 c.chunk_state.counter) + 1 ∧
      c'.cv_stack.entries.getLast?.map (·.val) = some (res.val.take 32) := by
  obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := core_count_exact hc c hwf
  have hr := check_input_room_ok cnt 16384#usize (by rw [hcnt_v, hbuf]; simp; change _ + 16384 < 2 ^ 64; omega)
  obtain ⟨b, hb_ok, hb_v⟩ := hc.chunk_count_exact c.chunk_state hwf.buf_le
  have hb0 : b = 0#usize := UScalar.eq_of_val_eq (by rw [hb_v, hbuf]; rfl)
  obtain ⟨rem, hrem_ok, hrem_v⟩ := Checked.succeeds (UScalar.rem_spec (x := c.chunk_state.counter) (y := 16#u64) (by decide))
  have hrem0 : rem = 0#u64 := UScalar.eq_of_val_eq (by simpa [haligned] using hrem_v)
  have hne0 : c.chunk_state.counter ≠ 0#u64 := by intro heq; rw [heq] at hpos; simp at hpos
  obtain ⟨sl0, a0, hsl0_ok, ha0_ok, ha0_v⟩ := slice_lo_32 res
  obtain ⟨oc, hoc_ok, hoc_v⟩ := hasher_ones_exact c.chunk_state.counter
  obtain ⟨sm, hsm_ok, _, hsm_len, _⟩ := hc.cvstack_merge_exact c.cv_stack
    ⟨c.domain.key, c.domain.flags, c.chunk_state.platform⟩ oc
  obtain ⟨ch', hch_ok, _, _, _, _, hch_ctr⟩ := hc.chunk_advance_exact c.chunk_state 16#u64
    (by change c.chunk_state.counter.val + 16 < 2 ^ 64; omega)
  have hpush : incremental.HasherCore.push_cv c a0 c.chunk_state.counter =
      ok { c with cv_stack := ⟨sm.entries ++ [a0], sm.data⟩ } := by
    simp only [incremental.HasherCore.push_cv, incremental.HasherCore.merge_cv_stack, hoc_ok,
               inc_api.hasher.ChunkState.platform, hc.chunk_platform_exact, incremental.kernels_on,
               hc.kernels_on_exact, hasher.CvStack.merge, hsm_ok, hasher.CvStack.push,
               hc.cvstack_push_exact, bind_ok]
  refine ⟨{ c with chunk_state := ch', cv_stack := ⟨sm.entries ++ [a0], sm.data⟩ }, ?_, rfl,
          by rw [hch_ctr]; rfl, by simp [hsm_len, hoc_v], by simp [ha0_v]⟩
  simp only [incremental.HasherCore.push_group, hcnt_ok, stage_len_eq, hr,
             hasher.ChunkState.chunk_counter, hc.chunk_counter_exact,
             hasher.ChunkState.count, hb_ok, hb0, massert, ↓reduceIte,
             push_group_chunks_eq, hrem_ok, hrem0, hne0, hsl0_ok, ha0_ok,
             core.result.Result.unwrap, hpush, hasher.ChunkState.advance_chunks, hch_ok, bind_ok]

/-- **Theorem (`IncVerify.take_held_exact`):** When `stage` holds a full 16 KiB
    group (`stage.buf.length = 16384`), `Hasher::take_held` clears `stage` to
    empty and delegates directly to `HasherCore::push_group`. -/
theorem take_held_exact [rt : IncRuntime] (hc : IncContract rt) (h : incremental.Hasher)
    (res : A U8 64#usize) (hfull : h.stage.buf.length = 16384)
    {c' : incremental.HasherCore} (hpg : incremental.HasherCore.push_group h.core res = ok c') :
    incremental.Hasher.take_held h res = ok { h with core := c', stage := ⟨[]⟩ } := by
  obtain ⟨sl, hsl_ok, hsl_v⟩ := hc.stage_len_exact h.stage (by omega)
  have hsl_eq : sl = 16384#usize := UScalar.eq_of_val_eq (by rw [hsl_v, hfull]; rfl)
  simp only [incremental.Hasher.take_held, incremental.stage.Stage.len, hsl_ok,
             stage_len_eq, hsl_eq, ↓reduceIte, incremental.stage.Stage.clear,
             hc.stage_clear_exact, hpg, bind_ok]

/-- **Theorem (`IncVerify.take_held_short_stage_refused`):** Calling
    `Hasher::take_held` when `stage.buf.length < 16384` fails closed with `panic`. -/
theorem take_held_short_stage_refused [rt : IncRuntime] (hc : IncContract rt)
    (h : incremental.Hasher) (res : A U8 64#usize) (hshort : h.stage.buf.length < 16384) :
    incremental.Hasher.take_held h res = fail .panic := by
  obtain ⟨sl, hsl_ok, hsl_v⟩ := hc.stage_len_exact h.stage (by omega)
  have hne : sl ≠ 16384#usize := by intro heq; rw [heq] at hsl_v; change 16384 = _ at hsl_v; omega
  let fmtArg : core.fmt.Arguments := ()
  have hfs : ∀ s : Str, core.fmt.Arguments.from_str s = ok fmtArg := fun _ => rfl
  simp only [incremental.Hasher.take_held, incremental.stage.Stage.len, hsl_ok,
             stage_len_eq, hne, ↓reduceIte, hfs, bind_ok]

end IncVerify
