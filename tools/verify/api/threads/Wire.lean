import Contract

/-! Proofs for `threads/src/pipeline_wire.rs`, `threads/src/pipeline.rs::slot_tier`,
    and `threads/src/park.rs::split`:
    - `IndexRing::{is_empty, front, push_back, pop_front}` exact FIFO queue semantics
    - `RoomRefword::{from_raw, is_closing, credits}` exact `#494` disjoint bitfield split
    - `ActionExec::{from_flags, is_custom, is_sme2}` exact 4-state bijection
    - `pipeline::slot_tier` exact power-of-two slot tier
    - `park::split` exact zero-lost-wakeup fanout split -/
open Aeneas Aeneas.Std Result threads_api Checked
namespace ThreadsVerify

/-- Structural invariant for `IndexRing`: capacity fits in `u32::MAX / 2` and
    `head`/`len` stay strictly within `buf.len`. -/
def ValidRing (r : pipeline_wire.IndexRing) : Prop :=
  r.buf.val.length ≤ 2 ^ 31 - 1 ∧
  r.len.val ≤ r.buf.val.length ∧
  (r.buf.val.length = 0 → r.head.val = 0) ∧
  (0 < r.buf.val.length → r.head.val < r.buf.val.length)

/-- Logical FIFO sequence stored in an `IndexRing`. -/
def ringView (r : pipeline_wire.IndexRing) : List U32 :=
  if hcap : 0 < r.buf.val.length then
    (List.range r.len.val).map fun k =>
      r.buf.val[(r.head.val + k) % r.buf.val.length]'(Nat.mod_lt _ hcap)
  else []

theorem ringView_length (r : pipeline_wire.IndexRing) (hv : ValidRing r) :
    (ringView r).length = r.len.val := by
  unfold ringView
  by_cases hcap : 0 < r.buf.val.length
  · rw [dite_eq_left hcap, List.length_map, List.length_range]
  · rw [dite_eq_right hcap]
    have h0 : r.buf.val.length = 0 := by omega
    have := hv.2.1; simp only [List.length_nil]; omega

/-- **Theorem (`ThreadsVerify.index_ring_is_empty_exact`):** `IndexRing::is_empty`
    returns `true` iff `r.len = 0`. -/
theorem index_ring_is_empty_exact [ThreadsRuntime] (r : pipeline_wire.IndexRing) :
    pipeline_wire.IndexRing.is_empty r = ok (decide (r.len.val = 0)) := by
  by_cases empty : r.len = 0#u32
  · simp only [pipeline_wire.IndexRing.is_empty,empty,lit,decide_true]
  · have nonzero : ¬r.len.val = 0 := fun h => empty (UScalar.eq_of_val_eq h)
    simp only [pipeline_wire.IndexRing.is_empty,empty,nonzero,decide_false]

/-- **Theorem (`ThreadsVerify.index_ring_front_exact`):** For any valid `IndexRing`,
    `front` returns `ringView r |>.head?` (`none` iff empty, `some (ringView r)[0]` otherwise). -/
theorem index_ring_front_exact [ThreadsRuntime] (r : pipeline_wire.IndexRing) (hv : ValidRing r) :
    pipeline_wire.IndexRing.front r = ok (ringView r).head? := by
  by_cases h0 : r.len = 0#u32
  · have hlen0 : r.len.val = 0 := by rw [h0]; rfl
    have hview : ringView r = [] := List.eq_nil_of_length_eq_zero (by rw [ringView_length r hv, hlen0])
    simp only [pipeline_wire.IndexRing.front, h0, ↓reduceIte, hview, List.head?_nil]
  · have hlen_pos : 0 < r.len.val := by
      have : r.len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      omega
    have hcap_pos : 0 < r.buf.val.length := by have := hv.2.1; omega
    have hhead_lt : r.head.val < r.buf.val.length := hv.2.2.2 hcap_pos
    have hcast : (UScalar.cast .Usize r.head).val = r.head.val := by
      rw [UScalar.cast_val_eq]
      have hnb := usize_numBits_ge32
      have : r.head.val < 2 ^ UScalarTy.Usize.numBits :=
        Nat.lt_of_lt_of_le r.head.hBounds (Nat.pow_le_pow_right (by decide) hnb)
      exact Nat.mod_eq_of_lt this
    have hidx_ok : Slice.index_usize r.buf (UScalar.cast .Usize r.head) =
        ok (r.buf.val[r.head.val]'hhead_lt) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hcast, List.getElem?_eq_getElem hhead_lt]
    have hview_head : (ringView r).head? = some (r.buf.val[r.head.val]'hhead_lt) := by
      unfold ringView
      rw [dite_eq_left hcap_pos]
      cases hm : r.len.val with
      | zero => omega
      | succ m =>
        rw [List.range_succ_eq_map, List.map_cons, List.head?_cons]
        simp [Nat.mod_eq_of_lt hhead_lt]
    simp only [pipeline_wire.IndexRing.front, h0, ↓reduceIte, Std.lift, hidx_ok, bind_ok, hview_head]

/-- **Theorem (`ThreadsVerify.index_ring_push_back_exact`):** Pushing `item` into
    a non-full valid `IndexRing` preserves `ValidRing` and appends `item` to the
    end of `ringView` (handling both non-wrap and wraparound identically in `dev`
    and `release`). -/
theorem index_ring_push_back_exact [ThreadsRuntime] (r : pipeline_wire.IndexRing)
    (hv : ValidRing r) (hroom : r.len.val < r.buf.val.length) (item : U32) :
    ∃ r' : pipeline_wire.IndexRing,
      pipeline_wire.IndexRing.push_back r item = ok r' ∧
      ValidRing r' ∧
      ringView r' = ringView r ++ [item] := by
  have hcap_pos : 0 < r.buf.val.length := by omega
  have hhead_lt : r.head.val < r.buf.val.length := hv.2.2.2 hcap_pos
  have hcap_bound := hv.1
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  have hcap_val : (Slice.len r.buf).val = r.buf.val.length := by simp [Slice.len]
  have hlen_cast : (UScalar.cast .Usize r.len).val = r.len.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.len.hBounds (Nat.pow_le_pow_right (by decide) hnb))
  have hhead_cast : (UScalar.cast .Usize r.head).val = r.head.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.head.hBounds (Nat.pow_le_pow_right (by decide) hnb))
  have hlt_cap : UScalar.cast .Usize r.len < Slice.len r.buf := by
    change (UScalar.cast .Usize r.len).val < (Slice.len r.buf).val
    rw [hlen_cast, hcap_val]; exact hroom
  obtain ⟨idx, ⟨hidx_ok, hidx_w⟩, hidx_v⟩ :=
    add_usize_both (UScalar.cast .Usize r.head) (UScalar.cast .Usize r.len)
      (by rw [hhead_cast, hlen_cast]; omega)
  have hidx_nat : idx.val = r.head.val + r.len.val := by rw [hidx_v, hhead_cast, hlen_cast]
  obtain ⟨idx1, hidx1_dev, hidx1_rel, hidx1_nat⟩ :
      ∃ idx1 : Usize,
        (if idx >= Slice.len r.buf then idx - Slice.len r.buf else ok idx) = ok idx1 ∧
        (if idx >= Slice.len r.buf then ok (Std.Usize.wrapping_sub idx (Slice.len r.buf)) else ok idx) = ok idx1 ∧
        idx1.val = (r.head.val + r.len.val) % r.buf.val.length := by
    by_cases hge : idx >= Slice.len r.buf
    · have hge_nat : r.buf.val.length ≤ idx.val := by rw [← hcap_val]; exact hge
      obtain ⟨d, ⟨hd_ok, hd_w⟩, hd_v⟩ := sub_usize_both idx (Slice.len r.buf) hge_nat
      refine ⟨d, by simp [hge, hd_ok], by simp [hge, hd_w], ?_⟩
      rw [hd_v, hidx_nat, hcap_val]
      have hsub_lt : r.head.val + r.len.val - r.buf.val.length < r.buf.val.length := by omega
      have hrew : r.head.val + r.len.val = (r.head.val + r.len.val - r.buf.val.length) + r.buf.val.length := by omega
      conv_rhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    · have hlt_nat : r.head.val + r.len.val < r.buf.val.length := by
        rw [← hidx_nat, ← hcap_val]; exact Nat.lt_of_not_ge hge
      refine ⟨idx, by simp [hge], by simp [hge], ?_⟩
      rw [hidx_nat, Nat.mod_eq_of_lt hlt_nat]
  have hidx1_lt : idx1.val < r.buf.val.length := by rw [hidx1_nat]; exact Nat.mod_lt _ hcap_pos
  obtain ⟨s, hs_ok, hs_val⟩ :
      ∃ s : Slice U32, Slice.update r.buf idx1 item = ok s ∧ s.val = r.buf.val.set idx1.val item := by
    refine ⟨Slice.from (r.buf.val.set idx1.val item) (by rw [List.length_set]; exact r.buf.property), ?_, ?_⟩
    · simp only [Slice.update, List.getElem?_eq_getElem hidx1_lt]
    · exact Slice.from_val _ _
  obtain ⟨len1, ⟨hlen1_ok, hlen1_w⟩, hlen1_v⟩ :=
    add_u32_both r.len 1#u32 (by change r.len.val + 1 < _; omega)
  have hlen1_nat : len1.val = r.len.val + 1 := by simpa using hlen1_v
  let r' : pipeline_wire.IndexRing := { buf := s, head := r.head, len := len1 }
  have hs_len : s.val.length = r.buf.val.length := by rw [hs_val, List.length_set]
  have hv' : ValidRing r' := ⟨by simpa [r', hs_len] using hcap_bound,
    by simpa [r', hs_len, hlen1_nat] using hroom,
    fun h => by rw [hs_len] at h; omega,
    fun _ => by simpa [r', hs_len] using hhead_lt⟩
  have hview' : ringView r' = ringView r ++ [item] := by
    have hvr' : ringView r' = (List.range r'.len.val).map fun k =>
        r'.buf.val[(r'.head.val + k) % r'.buf.val.length]'(Nat.mod_lt _ (by dsimp [r']; rw [hs_len]; exact hcap_pos)) := by
      unfold ringView; rw [dite_eq_left (by dsimp [r']; rw [hs_len]; exact hcap_pos)]
    have hvr : ringView r = (List.range r.len.val).map fun k =>
        r.buf.val[(r.head.val + k) % r.buf.val.length]'(Nat.mod_lt _ hcap_pos) := by
      unfold ringView; rw [dite_eq_left hcap_pos]
    rw [hvr', hvr]
    apply List.ext_getElem
    · simp [r', hlen1_nat]
    · intro k hk1 hk2
      have hk_lt : k < r.len.val + 1 := by simpa [r', hlen1_nat] using hk1
      simp only [List.getElem_map, List.getElem_range]
      by_cases hkl : k < r.len.val
      · have hne : (r.head.val + k) % r.buf.val.length ≠ idx1.val := by
          rw [hidx1_nat]
          intro heq
          have hmod_k := Nat.mod_eq_of_lt (by omega : k < r.buf.val.length)
          have hmod_l := Nat.mod_eq_of_lt hroom
          have h1 : (r.head.val + k) % r.buf.val.length = (r.head.val + r.len.val) % r.buf.val.length := heq
          by_cases ha : r.head.val + k < r.buf.val.length <;> by_cases hb : r.head.val + r.len.val < r.buf.val.length
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
          · have : (r.head.val + r.len.val) % r.buf.val.length = r.head.val + r.len.val - r.buf.val.length := by
              have hrew : r.head.val + r.len.val = (r.head.val + r.len.val - r.buf.val.length) + r.buf.val.length := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt ha, this] at h1; omega
          · omega
          · have h1a : (r.head.val + k) % r.buf.val.length = r.head.val + k - r.buf.val.length := by
              have hrew : r.head.val + k = (r.head.val + k - r.buf.val.length) + r.buf.val.length := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h1b : (r.head.val + r.len.val) % r.buf.val.length = r.head.val + r.len.val - r.buf.val.length := by
              have hrew : r.head.val + r.len.val = (r.head.val + r.len.val - r.buf.val.length) + r.buf.val.length := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1a, h1b] at h1; omega
        rw [List.getElem_append_left (by rw [List.length_map, List.length_range]; exact hkl)]
        simp only [List.getElem_map, List.getElem_range, r', hs_val, List.length_set,
                   List.getElem_set_ne (Ne.symm hne)]
      · have hkeq : k = r.len.val := by omega
        rw [List.getElem_append_right (by rw [List.length_map, List.length_range]; omega)]
        simp only [List.length_map, List.length_range, hkeq, Nat.sub_self, List.getElem_singleton,
                   r', hs_val, List.length_set, ← hidx1_nat, List.getElem_set_self]
  refine ⟨r', ?_, hv', hview'⟩
  simp only [pipeline_wire.IndexRing.push_back, Std.lift, massert, hlt_cap, ↓reduceIte,
             And.intro hidx_ok hidx_w, And.intro hidx1_dev hidx1_rel, hs_ok,
             And.intro hlen1_ok hlen1_w, bind_ok, r']

/-- **Theorem (`ThreadsVerify.index_ring_push_back_full_refused`):** Pushing into
    a full `IndexRing` (`len = buf.len`) panics with `assertionFailure`. -/
theorem index_ring_push_back_full_refused [ThreadsRuntime] (r : pipeline_wire.IndexRing)
    (hfull : r.len.val = r.buf.val.length) (item : U32) :
    pipeline_wire.IndexRing.push_back r item = fail .assertionFailure := by
  have hnb := usize_numBits_ge32
  have hlen_cast : (UScalar.cast .Usize r.len).val = r.len.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.len.hBounds (Nat.pow_le_pow_right (by decide) hnb))
  have hnlt : ¬ (UScalar.cast .Usize r.len < Slice.len r.buf) := by
    change ¬ ((UScalar.cast .Usize r.len).val < (Slice.len r.buf).val)
    rw [hlen_cast]; simp [Slice.len, hfull]
  simp only [pipeline_wire.IndexRing.push_back, Std.lift, massert, hnlt, ↓reduceIte, bind_ok, bind_fail]

/-- **Theorem (`ThreadsVerify.index_ring_pop_front_exact`):** Popping from a
    valid `IndexRing` returns `none` iff empty; otherwise returns `some x` and
    `r'` satisfying `ValidRing r'` and `ringView r = x :: ringView r'` (handling
    head wraparound identically in `dev` and `release`). -/
theorem index_ring_pop_front_exact [ThreadsRuntime] (r : pipeline_wire.IndexRing)
    (hv : ValidRing r) :
    (r.len.val = 0 → pipeline_wire.IndexRing.pop_front r = ok (none, r)) ∧
    (0 < r.len.val → ∃ (x : U32) (r' : pipeline_wire.IndexRing),
      pipeline_wire.IndexRing.pop_front r = ok (some x, r') ∧
      ValidRing r' ∧
      ringView r = x :: ringView r') := by
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · have hlen0 : r.len = 0#u32 := UScalar.eq_of_val_eq h0
    simp only [pipeline_wire.IndexRing.pop_front, hlen0, ↓reduceIte]
  · have hne0 : r.len ≠ 0#u32 := by
      intro h; have hv0 : r.len.val = 0 := by rw [h]; rfl
      omega
    have hcap_pos : 0 < r.buf.val.length := by have := hv.2.1; omega
    have hhead_lt : r.head.val < r.buf.val.length := hv.2.2.2 hcap_pos
    have hcap_bound := hv.1
    have hnb := usize_numBits_ge32
    have hhead_cast : (UScalar.cast .Usize r.head).val = r.head.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.head.hBounds (Nat.pow_le_pow_right (by decide) hnb))
    have hidx_ok : Slice.index_usize r.buf (UScalar.cast .Usize r.head) =
        ok (r.buf.val[r.head.val]'hhead_lt) := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hhead_cast, List.getElem?_eq_getElem hhead_lt]
    obtain ⟨nxt, ⟨hnxt_ok, hnxt_w⟩, hnxt_v⟩ :=
      add_u32_both r.head 1#u32 (by change r.head.val + 1 < _; omega)
    have hnxt_nat : nxt.val = r.head.val + 1 := by simpa using hnxt_v
    have hnxt_cast : (UScalar.cast .Usize nxt).val = r.head.val + 1 := by
      rw [UScalar.cast_val_eq, hnxt_nat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by rw [← hnxt_nat]; exact nxt.hBounds) (Nat.pow_le_pow_right (by decide) hnb))
    let next1 : U32 := if UScalar.cast .Usize nxt = Slice.len r.buf then 0#u32 else nxt
    have hnext1_nat : next1.val = (r.head.val + 1) % r.buf.val.length := by
      dsimp only [next1]
      by_cases heq : UScalar.cast .Usize nxt = Slice.len r.buf
      · have h1 : r.head.val + 1 = r.buf.val.length := by
          have := congrArg UScalar.val heq; rw [hnxt_cast] at this; simpa [Slice.len] using this
        rw [ite_eq_left heq, h1, Nat.mod_self]; rfl
      · have h1 : r.head.val + 1 ≠ r.buf.val.length := by
          intro h; apply heq; apply UScalar.eq_of_val_eq; rw [hnxt_cast]; simpa [Slice.len] using h
        rw [ite_eq_right heq, hnxt_nat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨len1, ⟨hlen1_ok, hlen1_w⟩, hlen1_v⟩ :=
      sub_u32_both r.len 1#u32 (by change 1 ≤ r.len.val; omega)
    have hlen1_nat : len1.val = r.len.val - 1 := by simpa using hlen1_v
    let r' : pipeline_wire.IndexRing := { buf := r.buf, head := next1, len := len1 }
    have hv' : ValidRing r' := ⟨hcap_bound, by have := hv.2.1; dsimp [r']; omega,
      fun h => by dsimp [r'] at h; omega,
      fun _ => by dsimp [r']; rw [hnext1_nat]; exact Nat.mod_lt _ hcap_pos⟩
    have hview : ringView r = (r.buf.val[r.head.val]'hhead_lt) :: ringView r' := by
      have hvr : ringView r = (List.range r.len.val).map fun k =>
          r.buf.val[(r.head.val + k) % r.buf.val.length]'(Nat.mod_lt _ hcap_pos) := by
        unfold ringView; rw [dite_eq_left hcap_pos]
      have hvr' : ringView r' = (List.range r'.len.val).map fun k =>
          r'.buf.val[(r'.head.val + k) % r'.buf.val.length]'(Nat.mod_lt _ hcap_pos) := by
        unfold ringView; rw [dite_eq_left hcap_pos]
      rw [hvr, hvr']
      apply List.ext_getElem
      · simp [r', hlen1_nat]; omega
      · intro k hk1 hk2
        cases k with
        | zero =>
          simp only [List.getElem_map, List.getElem_range, Nat.add_zero, List.getElem_cons_zero]
          congr 1; exact Nat.mod_eq_of_lt hhead_lt
        | succ k' =>
          simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ, r']
          congr 1
          rw [hnext1_nat, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k']
    refine ⟨r.buf.val[r.head.val]'hhead_lt, r', ?_, hv', hview⟩
    have hite : (if UScalar.cast .Usize nxt = Slice.len r.buf then ok 0#u32 else ok nxt) = ok next1 := by
      dsimp only [next1]; split <;> rfl
    simp only [pipeline_wire.IndexRing.pop_front, hne0, ↓reduceIte, Std.lift, hidx_ok,
               And.intro hnxt_ok hnxt_w, hite, And.intro hlen1_ok hlen1_w, bind_ok, r']

/-- **Theorem (`ThreadsVerify.index_ring_fifo_roundtrip`):** Pushing `item` into
    an empty valid `IndexRing` with positive capacity and immediately popping
    returns `some item` and restores an empty ring. -/
theorem index_ring_fifo_roundtrip [ThreadsRuntime] (r : pipeline_wire.IndexRing)
    (hv : ValidRing r) (hcap : 0 < r.buf.val.length) (hempty : r.len.val = 0) (item : U32) :
    ∃ r' : pipeline_wire.IndexRing,
      (do let r1 ← pipeline_wire.IndexRing.push_back r item
          pipeline_wire.IndexRing.pop_front r1) = ok (some item, r') ∧
      r'.len.val = 0 ∧ ringView r' = [] := by
  obtain ⟨r1, hpush, hv1, hview1⟩ := index_ring_push_back_exact r hv (by omega) item
  have hview0 : ringView r = [] := List.eq_nil_of_length_eq_zero (by rw [ringView_length r hv, hempty])
  rw [hview0, List.nil_append] at hview1
  have hr1_len : r1.len.val = 1 := by
    have := ringView_length r1 hv1; rw [hview1] at this; simpa using this.symm
  obtain ⟨x, r2, hpop, hv2, hview2⟩ := (index_ring_pop_front_exact r1 hv1).2 (by omega)
  rw [hview1] at hview2
  injection hview2 with hx hnil
  subst hx
  have hr2_len : r2.len.val = 0 := by
    have := ringView_length r2 hv2; rw [← hnil] at this; simpa using this.symm
  refine ⟨r2, ?_, hr2_len, hnil.symm⟩
  simp only [hpush, hpop, bind_ok]

private theorem room_closing_bit_eq :
    ∃ cb : Usize, pipeline_wire.ROOM_CLOSING_BIT = ok cb ∧
      cb.val = 2 ^ (UScalarTy.Usize.numBits - 1) := by
  unfold pipeline_wire.ROOM_CLOSING_BIT
  have hnb := usize_numBits_ge32
  have hbits_eq : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    rw [core.num.Usize.BITS, UScalar.ofNatCore_val_eq]
  obtain ⟨s, ⟨hs_ok, _⟩, hs_v⟩ := sub_u32_both core.num.Usize.BITS 1#u32 (by rw [hbits_eq]; change 1 ≤ _; omega)
  have hs_nat : s.val = UScalarTy.Usize.numBits - 1 := by rw [hs_v, hbits_eq]; rfl
  obtain ⟨cb, hcb_ok, hcb_v, _⟩ := Checked.succeeds (UScalar.ShiftLeft_spec 1#usize s _ (by rw [hs_nat]; omega) rfl)
  refine ⟨cb, ?_, ?_⟩
  · simp only [hs_ok, hcb_ok, bind_ok]
  · rw [hcb_v, hs_nat, UScalar.size, Nat.shiftLeft_eq]
    have hp : 2 ^ (UScalarTy.Usize.numBits - 1) < 2 ^ UScalarTy.Usize.numBits :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    change (1 * 2 ^ (UScalarTy.Usize.numBits - 1)) % 2 ^ UScalarTy.Usize.numBits = _
    rw [Nat.one_mul, Nat.mod_eq_of_lt hp]

/-- **Theorem (`ThreadsVerify.room_refword_disjoint`):** `RoomRefword::is_closing`
    and `RoomRefword::credits` partition any raw atomic refword into its high
    `ROOM_CLOSING_BIT` flag and its disjoint lower credit count (`credits < 2^(BITS-1)`),
    with exact reconstruction `(if closing then 2^(BITS-1) else 0) + credits = raw`. -/
theorem room_refword_disjoint [ThreadsRuntime] (raw : Usize) :
    ∃ (closing : Bool) (cred : Usize),
      (do let rw ← pipeline_wire.RoomRefword.from_raw raw
          let c ← pipeline_wire.RoomRefword.is_closing rw
          let k ← pipeline_wire.RoomRefword.credits rw
          ok (c, k)) = ok (closing, cred) ∧
      closing = decide (2 ^ (UScalarTy.Usize.numBits - 1) ≤ raw.val) ∧
      cred.val = raw.val % 2 ^ (UScalarTy.Usize.numBits - 1) ∧
      cred.val < 2 ^ (UScalarTy.Usize.numBits - 1) ∧
      (if closing then 2 ^ (UScalarTy.Usize.numBits - 1) else 0) + cred.val = raw.val := by
  obtain ⟨cb, hcb_ok, hcb_v⟩ := room_closing_bit_eq
  have hnb := usize_numBits_ge32
  set m := UScalarTy.Usize.numBits - 1
  have hm_eq : UScalarTy.Usize.numBits = m + 1 := by omega
  have hraw_lt : raw.val < 2 * 2 ^ m := by
    have := raw.hBounds; rw [hm_eq, Nat.pow_succ, Nat.mul_comm] at this; exact this
  have hcb_bv : cb.bv = BitVec.ofNat UScalarTy.Usize.numBits (2 ^ m) := by
    apply BitVec.eq_of_toNat_eq
    change cb.val = (BitVec.ofNat UScalarTy.Usize.numBits (2 ^ m)).toNat
    rw [hcb_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  have hnot_bv : (~~~ cb).bv = BitVec.ofNat UScalarTy.Usize.numBits (2 ^ m - 1) := by
    apply BitVec.eq_of_toNat_eq
    change (~~~ cb.bv).toNat = (BitVec.ofNat UScalarTy.Usize.numBits (2 ^ m - 1)).toNat
    rw [BitVec.toNat_not, show cb.bv.toNat = 2 ^ m from hcb_v, BitVec.toNat_ofNat]
    have hp : 2 ^ System.Platform.numBits = 2 * 2 ^ m := by
      rw [← UScalarTy.Usize_numBits_eq, hm_eq, Nat.pow_succ, Nat.mul_comm]
    have hp2 : 2 ^ UScalarTy.Usize.numBits = 2 * 2 ^ m := by
      rw [hm_eq, Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [hp, hp2, Nat.mod_eq_of_lt (by omega)]; omega
  have hand_cred : (raw &&& ~~~ cb).val = raw.val % 2 ^ m := by
    change (raw.bv &&& (~~~ cb).bv).toNat = raw.val % 2 ^ m
    rw [hnot_bv, BitVec.toNat_and]
    have hof : (BitVec.ofNat UScalarTy.Usize.numBits (2 ^ m - 1)).toNat = 2 ^ m - 1 := by
      rw [BitVec.toNat_ofNat]
      have : 2 ^ m < 2 ^ UScalarTy.Usize.numBits := Nat.pow_lt_pow_right (by decide) (by omega)
      exact Nat.mod_eq_of_lt (by omega)
    rw [hof]
    exact Nat.and_two_pow_sub_one_eq_mod raw.val m
  have hand_bit : (raw &&& cb).val = if 2 ^ m ≤ raw.val then 2 ^ m else 0 := by
    change (raw.bv &&& cb.bv).toNat = _
    rw [hcb_bv, BitVec.toNat_and]
    have hof : (BitVec.ofNat UScalarTy.Usize.numBits (2 ^ m)).toNat = 2 ^ m := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [hof, show raw.bv.toNat = raw.val from rfl, Nat.and_two_pow]
    by_cases hge : 2 ^ m ≤ raw.val
    · have htb : raw.val.testBit m = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : raw.val / 2 ^ m = 1 := by
          have h1 : 1 ≤ raw.val / 2 ^ m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by omega)
          have h2 : raw.val / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by omega)
          omega
        simp [this]
      simp [hge, htb]
    · have htb : raw.val.testBit m = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hge)
      simp [hge, htb]
  have hcl_eq : ((raw &&& cb) != 0#usize) = decide (2 ^ m ≤ raw.val) := by
    by_cases hge : 2 ^ m ≤ raw.val
    · have hne : (raw &&& cb) ≠ 0#usize := by
        intro h0; have : (raw &&& cb).val = 0 := by rw [h0]; rfl
        rw [hand_bit, ite_eq_left hge] at this; have := Nat.two_pow_pos m; omega
      simp [hge, hne]
    · have heq : (raw &&& cb) = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [hand_bit, ite_eq_right hge]; rfl
      simp [hge, heq]
  refine ⟨(raw &&& cb) != 0#usize, raw &&& ~~~ cb, ?_, hcl_eq, hand_cred,
          by rw [hand_cred]; exact Nat.mod_lt _ (Nat.two_pow_pos m), ?_⟩
  · simp only [pipeline_wire.RoomRefword.from_raw, pipeline_wire.RoomRefword.is_closing,
               pipeline_wire.RoomRefword.credits, hcb_ok, Std.lift, bind_ok]
  · rw [hcl_eq, hand_cred]
    by_cases hge : 2 ^ m ≤ raw.val
    · simp only [hge, decide_true, ↓reduceIte]
      have hrew : raw.val = (raw.val - 2 ^ m) + 2 ^ m := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)

/-- **Theorem (`ThreadsVerify.action_exec_roundtrip`):** `ActionExec::{from_flags,
    is_custom, is_sme2}` is an exact 4-state bijection with `Bool × Bool`. -/
theorem action_exec_roundtrip [ThreadsRuntime] (custom sme2 : Bool) :
    (do let ex ← pipeline_wire.ActionExec.from_flags custom sme2
        let c ← pipeline_wire.ActionExec.is_custom ex
        let s ← pipeline_wire.ActionExec.is_sme2 ex
        ok (c, s)) = ok (custom, sme2) := by
  cases custom <;> cases sme2 <;>
    simp [pipeline_wire.ActionExec.from_flags, pipeline_wire.ActionExec.is_custom,
          pipeline_wire.ActionExec.is_sme2]

/-- **Theorem (`ThreadsVerify.slot_tier_exact`):** For any power-of-two capacity
    `cap = 2^(k + 10)` with `k + 10 < USIZE_BITS`, `pipeline::slot_tier cap = ok k`. -/
theorem slot_tier_exact [ThreadsRuntime] (cap : Usize) (k : Nat)
    (hk : k + 10 < UScalarTy.Usize.numBits) (hcap : cap.val = 2 ^ (k + 10)) :
    ∃ tier : Usize, pipeline.slot_tier cap = ok tier ∧ tier.val = k := by
  have hpos : 0 < cap.val := by rw [hcap]; exact Nat.two_pow_pos _
  have hnz : cap.bv ≠ 0 := by
    intro h0; change 0 < cap.bv.toNat at hpos; rw [h0] at hpos; exact Nat.lt_irrefl _ hpos
  have hone := BitVec.getLsbD_true_ctz_of_ne_zero hnz
  change cap.val.testBit cap.bv.ctz.toNat = true at hone
  rw [hcap, Nat.testBit_two_pow, decide_eq_true_eq] at hone
  have hnb64 : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h32 | h64
    · rw [h32]; omega
    · rw [h64]
  have htz_val : (⟨BitVec.ofNat 32 cap.bv.ctz.toNat⟩ : U32).val = k + 10 := by
    change (BitVec.ofNat 32 cap.bv.ctz.toNat).toNat = k + 10
    rw [← hone, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmin : pipeline.MIN_SLOT_SHIFT = 10#u32 := by unfold pipeline.MIN_SLOT_SHIFT; rfl
  obtain ⟨diff, ⟨hd_ok, hd_w⟩, hd_v⟩ :=
    sub_u32_both ⟨BitVec.ofNat 32 cap.bv.ctz.toNat⟩ pipeline.MIN_SLOT_SHIFT
      (by rw [htz_val, hmin]; change 10 ≤ k + 10; omega)
  have hd_nat : diff.val = k := by rw [hd_v, htz_val, hmin]; change k + 10 - 10 = k; omega
  have hcast : (UScalar.cast .Usize diff).val = k := by
    rw [UScalar.cast_val_eq, hd_nat]
    have hnb := usize_numBits_ge32
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : k < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb))
  refine ⟨UScalar.cast .Usize diff, ?_, hcast⟩
  have hd_lift : Std.lift (Std.U32.wrapping_sub ⟨BitVec.ofNat 32 cap.bv.ctz.toNat⟩ pipeline.MIN_SLOT_SHIFT) = ok diff :=
    congrArg ok hd_w
  simp only [pipeline.slot_tier, core.num.Usize.trailing_zeros,
             And.intro hd_ok hd_lift, bind_ok]

/-- **Theorem (`ThreadsVerify.park_split_exact`):** `park::split need fanout`
    returns `(now, owed)` with `now = min need fanout`, `now ≤ fanout`, and
    `now + owed = need` — zero lost wakeups in `dev` and `release`. -/
theorem park_split_exact [ThreadsRuntime] (need fanout : Usize) :
    ∃ now owed : Usize,
      park.split need fanout = ok (now, owed) ∧
      now.val = min need.val fanout.val ∧
      now.val ≤ fanout.val ∧
      now.val + owed.val = need.val := by
  have hmin_v : (core.cmp.impls.OrdUsize.min need fanout).val = min need.val fanout.val := by
    by_cases h : fanout.val < need.val <;> simp [core.cmp.impls.OrdUsize.min, h] <;> omega
  obtain ⟨owed, ⟨ho_ok, ho_w⟩, ho_v⟩ :=
    sub_usize_both need (core.cmp.impls.OrdUsize.min need fanout) (by rw [hmin_v]; omega)
  refine ⟨core.cmp.impls.OrdUsize.min need fanout, owed, ?_, hmin_v,
          by rw [hmin_v]; omega, by rw [ho_v, hmin_v]; omega⟩
  simp only [park.split, Std.lift, And.intro ho_ok ho_w, bind_ok]

/-! ### 6. `wrappers::OutputReader` XOF wrapper (`threads/src/wrappers.rs`) -/

/-- **Theorem (`ThreadsVerify.output_reader_from_core_exact`):** `wrappers::OutputReader::from_core`
    is the exact identity wrapper around `blake3_servil_core::OutputReader`. -/
theorem output_reader_from_core_exact [ThreadsRuntime] (inner : blake3_servil_core.OutputReader) :
    wrappers.OutputReader.from_core inner = ok inner := rfl

/-- **Theorem (`ThreadsVerify.output_reader_position_remaining_exact`):** `OutputReader::position`
    returns `r.pos`, and `OutputReader::remaining` returns `u64::MAX - r.pos` with
    `position + remaining = 2^64 - 1` identically in `dev` and `release`. -/
theorem output_reader_position_remaining_exact [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (r : wrappers.OutputReader) :
    wrappers.OutputReader.position r = ok r.pos ∧
    ∃ rem : U64, wrappers.OutputReader.remaining r = ok rem ∧
      rem.val = (2 ^ 64 - 1) - r.pos.val ∧
      r.pos.val + rem.val = 2 ^ 64 - 1 := by
  have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
  have hle : r.pos.val ≤ core.num.U64.MAX.val := by
    have hb := r.pos.hBounds; rw [UScalarTy.U64_numBits_eq] at hb; omega
  obtain ⟨rem, ⟨hrem_ok, hrem_w⟩, hrem_v⟩ := sub_u64_both core.num.U64.MAX r.pos hle
  refine ⟨by simp only [wrappers.OutputReader.position, blake3_servil_core.OutputReader.position,
                        hc.xof_position_exact],
          rem, ?_, by rw [hrem_v, hmax], by rw [hrem_v, hmax]; omega⟩
  simp only [wrappers.OutputReader.remaining, wrappers.OutputReader.position,
             blake3_servil_core.OutputReader.position, hc.xof_position_exact,
             And.intro hrem_ok hrem_w, bind_ok]

/-- **Theorem (`ThreadsVerify.output_reader_set_position_exact`):** `OutputReader::set_position`
    updates the cursor to `pos` while leaving the underlying XOF stream unchanged. -/
theorem output_reader_set_position_exact [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (r : wrappers.OutputReader) (pos : U64) :
    wrappers.OutputReader.set_position r pos = ok { r with pos := pos } := by
  simp only [wrappers.OutputReader.set_position, blake3_servil_core.OutputReader.set_position,
             hc.xof_set_position_exact, bind_ok]

/-- **Theorem (`ThreadsVerify.output_reader_fill_c2sp`):** For `r.pos + buf.len < 2^64`,
    `wrappers::OutputReader::fill` fills `buf` with the exact XOF slice
    `[r.pos .. r.pos + buf.len)` and advances `r.pos` by `buf.len`. -/
theorem output_reader_fill_c2sp [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (r : wrappers.OutputReader) (buf : Slice U8)
    (hroom : r.pos.val + buf.val.length < 2 ^ 64) :
    ∃ (r' : wrappers.OutputReader) (buf' : Slice U8),
      wrappers.OutputReader.fill r buf = ok (r', buf') ∧
      r'.stream = r.stream ∧
      r'.pos.val = r.pos.val + buf.val.length ∧
      buf'.val.length = buf.val.length ∧
      buf'.val.map byte = (List.range buf.val.length).map fun i => r.stream (r.pos.val + i) := by
  obtain ⟨r', buf', hok, hst, hpos, hlen, hbytes⟩ := hc.xof_fill_exact r buf hroom
  refine ⟨r', buf', ?_, hst, hpos, hlen, hbytes⟩
  simp only [wrappers.OutputReader.fill, blake3_servil_core.OutputReader.fill, hok,
             bind_ok, uncurry_apply_pair]

end ThreadsVerify
