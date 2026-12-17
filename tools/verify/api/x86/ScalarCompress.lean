import Bytes
import Checked

/-! Complete cryptographic equivalence proof of the shipped pure-Rust x86-64
    compression function `Platform::compress_in_place_x86_scalar_le32`
    (`src/platform.rs`) against the definitive C2SP specification
    `Blake3.BLAKE3_COMPRESS` (`c2sp/BLAKE3/Blake3.lean`), with ZERO native
    assembly hypotheses. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Checked
namespace X86Scalar

abbrev State := A U32 16#usize

def arr16 (v : Vector Blake3.Word 16) : State :=
  .from (v.toList.map fun x => ⟨x.toBitVec⟩) (by rw [List.length_map, Vector.length_toList]; rfl)

private theorem u32_eq_of_bv {a b : U32} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

private theorem array_idx {T : Type} {n : Usize} (a : A T n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  obtain ⟨x, hx, hxv⟩ := succeeds (Array.index_usize_spec a i (by rw [Array.length, a.property]; exact hi))
  rw [hx, hxv]

private theorem index_arr16 (v : Vector Blake3.Word 16) (i : Usize) (hi : i.val < 16) :
    Array.index_usize (arr16 v) i = ok ⟨v[i.val].toBitVec⟩ := by
  have hi' : i.val < (16#usize).val := by rw [lit]; exact hi
  rw [array_idx (arr16 v) i hi']
  simp only [arr16, Array.from_val, List.getElem_map, Vector.getElem_toList]

private theorem array_upd {T : Type} {n : Usize} (a : A T n) (i : Usize) (hi : i.val < n.val) (x : T) :
    Array.update a i x = ok (Std.Array.set a i x) := by
  obtain ⟨u, hu, huv⟩ := succeeds (Array.update_spec a i x (by rw [Array.length, a.property]; exact hi))
  rw [hu, huv]

private theorem update_arr16 (v : Vector Blake3.Word 16) (i : Usize) (hi : i.val < 16) (x : Blake3.Word) :
    Array.update (arr16 v) i ⟨x.toBitVec⟩ = ok (arr16 (v.set i.val x hi)) := by
  rw [array_upd (arr16 v) i (by rw [lit]; exact hi) ⟨x.toBitVec⟩]
  apply congrArg ok; apply Std.Array.ext
  simp only [Array.set_val_eq, arr16, Array.from_val, Vector.toList_set, List.map_set]

private theorem add32 (x y : Blake3.Word) :
    core.num.U32.wrapping_add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ = ⟨(x + y).toBitVec⟩ :=
  u32_eq_of_bv rfl

private theorem xor32 (x y : Blake3.Word) :
    ((⟨x.toBitVec⟩ : U32) ^^^ ⟨y.toBitVec⟩) = ⟨(x ^^^ y).toBitVec⟩ :=
  u32_eq_of_bv rfl

private theorem rotr32 (x : Blake3.Word) (n : Nat) (hn : n = 16 ∨ n = 12 ∨ n = 8 ∨ n = 7) :
    core.num.U32.rotate_right ⟨x.toBitVec⟩ ⟨BitVec.ofNat 32 n⟩ = ⟨(Blake3.rotr x n).toBitVec⟩ := by
  apply u32_eq_of_bv
  unfold core.num.U32.rotate_right UScalar.rotate_right
  rcases hn with rfl | rfl | rfl | rfl <;> (
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
           j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
           j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
           j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
                     rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Blake3.rotr, UScalar.val])

/-- Quarter-round `g` matches C2SP `Blake3.G` symbolically for every state,
    indices `a b c d < 16`, and message words `mx, my`. -/
private theorem g_eq (v : Vector Blake3.Word 16) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16)
    (mx my : Blake3.Word) :
    platform.Platform.compress_x86_scalar_le32_state.g
      (arr16 v) a b c d ⟨mx.toBitVec⟩ ⟨my.toBitVec⟩ =
    ok (arr16 (Blake3.G v ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ mx my)) := by
  have r16 (w : Blake3.Word) : core.num.U32.rotate_right ⟨w.toBitVec⟩ 16#u32 = ⟨(Blake3.rotr w 16).toBitVec⟩ :=
    rotr32 w 16 (.inl rfl)
  have r12 (w : Blake3.Word) : core.num.U32.rotate_right ⟨w.toBitVec⟩ 12#u32 = ⟨(Blake3.rotr w 12).toBitVec⟩ :=
    rotr32 w 12 (.inr (.inl rfl))
  have r8 (w : Blake3.Word) : core.num.U32.rotate_right ⟨w.toBitVec⟩ 8#u32 = ⟨(Blake3.rotr w 8).toBitVec⟩ :=
    rotr32 w 8 (.inr (.inr (.inl rfl)))
  have r7 (w : Blake3.Word) : core.num.U32.rotate_right ⟨w.toBitVec⟩ 7#u32 = ⟨(Blake3.rotr w 7).toBitVec⟩ :=
    rotr32 w 7 (.inr (.inr (.inr rfl)))
  unfold platform.Platform.compress_x86_scalar_le32_state.g Blake3.G
  simp only [Id.run, pure, Std.lift, bind_ok,
    index_arr16 _ _ ha, index_arr16 _ _ hb, index_arr16 _ _ hc, index_arr16 _ _ hd,
    update_arr16 _ _ ha, update_arr16 _ _ hb, update_arr16 _ _ hc, update_arr16 _ _ hd,
    add32, xor32, r16, r12, r8, r7]
  rfl

private def blake3Round (v m : Vector Blake3.Word 16) : Vector Blake3.Word 16 :=
  let v := Blake3.G v 0 4 8 12 m[0] m[1]
  let v := Blake3.G v 1 5 9 13 m[2] m[3]
  let v := Blake3.G v 2 6 10 14 m[4] m[5]
  let v := Blake3.G v 3 7 11 15 m[6] m[7]
  let v := Blake3.G v 0 5 10 15 m[8] m[9]
  let v := Blake3.G v 1 6 11 12 m[10] m[11]
  let v := Blake3.G v 2 7 8 13 m[12] m[13]
  Blake3.G v 3 4 9 14 m[14] m[15]

private theorem array_idx_16 {T : Type} (a : A T 16#usize) (i : Usize) (hi : i.val < 16) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property, lit]; exact hi)) :=
  array_idx a i (by rw [lit]; exact hi)

private theorem perm_eval (m : Vector Blake3.Word 16) (j : Nat) (hj : j < 16) :
    (Blake3.PERMUTE m)[j] = m[(Blake3.PERMUTATION[j]).val] := by
  simp [Blake3.PERMUTE]

private theorem perm_rows (m : Vector Blake3.Word 16) :
    (Blake3.PERMUTE^[1] m = #v[m[2], m[6], m[3], m[10], m[7], m[0], m[4], m[13],
      m[1], m[11], m[12], m[5], m[9], m[14], m[15], m[8]]) ∧
    (Blake3.PERMUTE^[2] m = #v[m[3], m[4], m[10], m[12], m[13], m[2], m[7], m[14],
      m[6], m[5], m[9], m[0], m[11], m[15], m[8], m[1]]) ∧
    (Blake3.PERMUTE^[3] m = #v[m[10], m[7], m[12], m[9], m[14], m[3], m[13], m[15],
      m[4], m[0], m[11], m[2], m[5], m[8], m[1], m[6]]) ∧
    (Blake3.PERMUTE^[4] m = #v[m[12], m[13], m[9], m[11], m[15], m[10], m[14], m[8],
      m[7], m[2], m[5], m[3], m[0], m[1], m[6], m[4]]) ∧
    (Blake3.PERMUTE^[5] m = #v[m[9], m[14], m[11], m[5], m[8], m[12], m[15], m[1],
      m[13], m[3], m[0], m[10], m[2], m[6], m[4], m[7]]) ∧
    (Blake3.PERMUTE^[6] m = #v[m[11], m[15], m[5], m[0], m[1], m[9], m[8], m[6],
      m[14], m[10], m[2], m[12], m[3], m[4], m[7], m[13]]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply Vector.ext; intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Function.iterate_succ_apply', perm_eval, Blake3.PERMUTATION])

private theorem round_eq (v m : Vector Blake3.Word 16) (r : Usize) (hr : r.val < 7) :
    platform.Platform.compress_x86_scalar_le32_state.round (arr16 v) (arr16 m) r =
      ok (arr16 (blake3Round v (Blake3.PERMUTE^[r.val] m))) := by
  have hcases : r = 0#usize ∨ r = 1#usize ∨ r = 2#usize ∨ r = 3#usize ∨
      r = 4#usize ∨ r = 5#usize ∨ r = 6#usize := by
    have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
        r.val = 4 ∨ r.val = 5 ∨ r.val = 6 := by omega
    rcases this with h|h|h|h|h|h|h
    · exact .inl (UScalar.eq_of_val_eq (by rw [lit]; exact h))
    · exact .inr (.inl (UScalar.eq_of_val_eq (by rw [lit]; exact h)))
    · exact .inr (.inr (.inl (UScalar.eq_of_val_eq (by rw [lit]; exact h))))
    · exact .inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by rw [lit]; exact h)))))
    · exact .inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by rw [lit]; exact h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by rw [lit]; exact h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (UScalar.eq_of_val_eq (by rw [lit]; exact h)))))))
  have row_idx (a : A Usize 16#usize) (i : Usize) (hi : i.val < 16) :
      Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property, lit]; exact hi)) :=
    array_idx_16 a i hi
  have sched_row (k : Usize) (hk : k.val < 7) (row : A Usize 16#usize)
      (hrow : platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE.val[k.val]'(by
        rw [platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE.property, lit]; exact hk) = row) :
      Array.index_usize platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE k = ok row := by
    rw [array_idx _ k (by rw [lit]; exact hk), hrow]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := perm_rows m
  have step (k : Usize) (hk : k.val < 7) (w : Vector Blake3.Word 16) (hw : Blake3.PERMUTE^[k.val] m = w) :
      (platform.Platform.compress_x86_scalar_le32_state.round (arr16 v) (arr16 m) k =
        ok (arr16 (blake3Round v w))) →
      platform.Platform.compress_x86_scalar_le32_state.round (arr16 v) (arr16 m) k =
        ok (arr16 (blake3Round v (Blake3.PERMUTE^[k.val] m))) := fun h => hw.symm ▸ h
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply step 0#usize (by decide) m rfl
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 0#usize (by decide) (Array.make 16#usize [0#usize,1#usize,2#usize,3#usize,4#usize,5#usize,6#usize,7#usize,8#usize,9#usize,10#usize,11#usize,12#usize,13#usize,14#usize,15#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl
  · apply step 1#usize (by decide) _ p1
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 1#usize (by decide) (Array.make 16#usize [2#usize,6#usize,3#usize,10#usize,7#usize,0#usize,4#usize,13#usize,1#usize,11#usize,12#usize,5#usize,9#usize,14#usize,15#usize,8#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl
  · apply step 2#usize (by decide) _ p2
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 2#usize (by decide) (Array.make 16#usize [3#usize,4#usize,10#usize,12#usize,13#usize,2#usize,7#usize,14#usize,6#usize,5#usize,9#usize,0#usize,11#usize,15#usize,8#usize,1#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl
  · apply step 3#usize (by decide) _ p3
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 3#usize (by decide) (Array.make 16#usize [10#usize,7#usize,12#usize,9#usize,14#usize,3#usize,13#usize,15#usize,4#usize,0#usize,11#usize,2#usize,5#usize,8#usize,1#usize,6#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl
  · apply step 4#usize (by decide) _ p4
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 4#usize (by decide) (Array.make 16#usize [12#usize,13#usize,9#usize,11#usize,15#usize,10#usize,14#usize,8#usize,7#usize,2#usize,5#usize,3#usize,0#usize,1#usize,6#usize,4#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl
  · apply step 5#usize (by decide) _ p5
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 5#usize (by decide) (Array.make 16#usize [9#usize,14#usize,11#usize,5#usize,8#usize,12#usize,15#usize,1#usize,13#usize,3#usize,0#usize,10#usize,2#usize,6#usize,4#usize,7#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl
  · apply step 6#usize (by decide) _ p6
    unfold platform.Platform.compress_x86_scalar_le32_state.round
    rw [sched_row 6#usize (by decide) (Array.make 16#usize [11#usize,15#usize,5#usize,0#usize,1#usize,9#usize,8#usize,6#usize,14#usize,10#usize,2#usize,12#usize,3#usize,4#usize,7#usize,13#usize]) (by unfold platform.Platform.compress_x86_scalar_le32_state.MSG_SCHEDULE; rfl)]
    simp (disch := (try rw [lit]); decide) only [row_idx, Array.make_val, bind_ok]
    simp (disch := (try rw [lit]); decide) only [index_arr16, g_eq, bind_ok, blake3Round, lit]; rfl

private theorem u32_from_to_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes UScalar.val
  rw [BitVec.toNat_cast]
  have e : (core.num.U32.to_le_bytes x).val.map U8.bv = x.bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes, Function.comp_def]
  rw [e, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

private theorem u64_to_le_bytes_get (t : U64) (k : Nat) (hk : k < 8) :
    ((core.num.U64.to_le_bytes t).val[k]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; exact hk)).bv =
      (t.bv >>> (8 * k)).setWidth 8 := by
  have heq : (core.num.U64.to_le_bytes t).val = t.bv.toLEBytes.map (fun b : Byte => (⟨b⟩ : U8)) := by
    simp [core.num.U64.to_le_bytes]
  have h1 : t.bv.toLEBytes =
      [(t.bv >>> 0).setWidth 8, (t.bv >>> 8).setWidth 8,
       (t.bv >>> 16).setWidth 8, (t.bv >>> 24).setWidth 8,
       (t.bv >>> 32).setWidth 8, (t.bv >>> 40).setWidth 8,
       (t.bv >>> 48).setWidth 8, (t.bv >>> 56).setWidth 8] := by
    rw [BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
      BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
      BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
      BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
      BitVec.toLEBytes.eq_1, ite_eq_right (by decide)]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp (disch := omega) [← Nat.add_assoc]
  have h2 : (core.num.U64.to_le_bytes t).val =
      ([(⟨(t.bv >>> 0).setWidth 8⟩ : U8), ⟨(t.bv >>> 8).setWidth 8⟩,
        ⟨(t.bv >>> 16).setWidth 8⟩, ⟨(t.bv >>> 24).setWidth 8⟩,
        ⟨(t.bv >>> 32).setWidth 8⟩, ⟨(t.bv >>> 40).setWidth 8⟩,
        ⟨(t.bv >>> 48).setWidth 8⟩, ⟨(t.bv >>> 56).setWidth 8⟩] : List U8) := by
    rw [heq, h1]; rfl
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [h2, List.getElem_cons_zero, List.getElem_cons_succ]

private theorem u32_to_le_bytes_eq (w : U32) :
    (core.num.U32.to_le_bytes w).val =
      [(⟨(w.bv >>> 0).setWidth 8⟩ : U8), (⟨(w.bv >>> 8).setWidth 8⟩ : U8),
       (⟨(w.bv >>> 16).setWidth 8⟩ : U8), (⟨(w.bv >>> 24).setWidth 8⟩ : U8)] := by
  have heq : (core.num.U32.to_le_bytes w).val = w.bv.toLEBytes.map (fun b : Byte => (⟨b⟩ : U8)) := by
    simp [core.num.U32.to_le_bytes]
  rw [heq, BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
    BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
    BitVec.toLEBytes.eq_1, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UScalar.eq_of_val_eq; apply BitVec.toNat_inj.mpr
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UScalarTy.U8_numBits_eq] at hi
    simp (disch := omega) [← Nat.add_assoc])

private theorem u64_lo_hi (t : U64) :
    let c := core.num.U64.to_le_bytes t
    (core.num.U32.from_le_bytes (Array.make 4#usize [
        c.val[0]'(by rw [c.property, lit]; decide), c.val[1]'(by rw [c.property, lit]; decide),
        c.val[2]'(by rw [c.property, lit]; decide), c.val[3]'(by rw [c.property, lit]; decide)]) =
      ⟨(Blake3.low t.val.toUInt64).toBitVec⟩) ∧
    (core.num.U32.from_le_bytes (Array.make 4#usize [
        c.val[4]'(by rw [c.property, lit]; decide), c.val[5]'(by rw [c.property, lit]; decide),
        c.val[6]'(by rw [c.property, lit]; decide), c.val[7]'(by rw [c.property, lit]; decide)]) =
      ⟨(Blake3.high t.val.toUInt64).toBitVec⟩) := by
  dsimp only
  have ht : t.val.toUInt64.toBitVec = t.bv := by
    apply BitVec.eq_of_toNat_eq
    change t.bv.toNat % 2^64 = t.bv.toNat
    exact Nat.mod_eq_of_lt t.bv.isLt
  have hlo : (Blake3.low t.val.toUInt64).toBitVec = t.bv.setWidth 32 := by
    show (t.val.toUInt64.toUInt32).toBitVec = t.bv.setWidth 32
    rw [UInt64.toBitVec_toUInt32, ht]
  have hhi : (Blake3.high t.val.toUInt64).toBitVec = (t.bv >>> 32).setWidth 32 := by
    show ((t.val.toUInt64 >>> 32).toUInt32).toBitVec = (t.bv >>> 32).setWidth 32
    rw [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, ht]; rfl
  have byteEq (k : Nat) (hk : k < 8) (v : BitVec 8)
      (h : (t.bv >>> (8 * k)).setWidth 8 = v) :
      ((core.num.U64.to_le_bytes t).val[k]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; exact hk)) =
      (⟨v⟩ : U8) := by
    apply UScalar.eq_of_val_eq; apply BitVec.toNat_inj.mpr
    exact (u64_to_le_bytes_get t k hk).trans h
  constructor
  · let lo : U32 := ⟨(Blake3.low t.val.toUInt64).toBitVec⟩
    have eq : Array.make 4#usize [
        (core.num.U64.to_le_bytes t).val[0]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide),
        (core.num.U64.to_le_bytes t).val[1]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide),
        (core.num.U64.to_le_bytes t).val[2]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide),
        (core.num.U64.to_le_bytes t).val[3]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide)] =
        core.num.U32.to_le_bytes lo := by
      apply Std.Array.ext; rw [Array.make_val, u32_to_le_bytes_eq]
      simp only [List.cons.injEq, and_true]
      refine ⟨byteEq 0 (by decide) _ ?_, byteEq 1 (by decide) _ ?_,
              byteEq 2 (by decide) _ ?_, byteEq 3 (by decide) _ ?_⟩ <;> (
        change _ = BitVec.setWidth 8 ((Blake3.low t.val.toUInt64).toBitVec >>> _)
        rw [hlo]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp (disch := omega))
    rw [eq, u32_from_to_roundtrip]
  · let hiw : U32 := ⟨(Blake3.high t.val.toUInt64).toBitVec⟩
    have eq : Array.make 4#usize [
        (core.num.U64.to_le_bytes t).val[4]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide),
        (core.num.U64.to_le_bytes t).val[5]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide),
        (core.num.U64.to_le_bytes t).val[6]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide),
        (core.num.U64.to_le_bytes t).val[7]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; decide)] =
        core.num.U32.to_le_bytes hiw := by
      apply Std.Array.ext; rw [Array.make_val, u32_to_le_bytes_eq]
      simp only [List.cons.injEq, and_true]
      refine ⟨byteEq 4 (by decide) _ ?_, byteEq 5 (by decide) _ ?_,
              byteEq 6 (by decide) _ ?_, byteEq 7 (by decide) _ ?_⟩ <;> (
        change _ = BitVec.setWidth 8 ((Blake3.high t.val.toUInt64).toBitVec >>> _)
        rw [hhi]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp (disch := omega) [← Nat.add_assoc])
    rw [eq, u32_from_to_roundtrip]

private theorem decode_block_word (b : Block) (i : Fin 8) :
    core.num.U32.from_le_bytes (Array.make 4#usize [
      b.val[4*i.val]'(by rw [b.property, lit]; omega),
      b.val[4*i.val+1]'(by rw [b.property, lit]; omega),
      b.val[4*i.val+2]'(by rw [b.property, lit]; omega),
      b.val[4*i.val+3]'(by rw [b.property, lit]; omega)]) =
    ⟨((Blake3.wordsLE (bytes b.val) 0 16)[i.val]).toBitVec⟩ := by
  let k : Key := .from (b.val.take 32) (by rw [List.length_take, b.property, lit, lit]; rfl)
  have h1 := OneBlock.decode (Array.make 4#usize [
      b.val[4*i.val]'(by rw [b.property, lit]; omega),
      b.val[4*i.val+1]'(by rw [b.property, lit]; omega),
      b.val[4*i.val+2]'(by rw [b.property, lit]; omega),
      b.val[4*i.val+3]'(by rw [b.property, lit]; omega)]) k i (by
    have hbl : b.val.length = 64 := by rw [b.property, lit]
    have hkl : k.val.length = 32 := by rw [k.property, lit]
    rw [Array.make_val]
    apply List.ext_getElem (by rw [List.length_take, List.length_drop, hkl]; simp; omega)
    intro j hj _
    have hj4 : j < 4 := by simpa using hj
    rw [List.getElem_take, List.getElem_drop]
    have h4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl <;> (
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, k, Array.from_val, List.getElem_take]
      congr 1; omega))
  have same (j : Nat) (hj : j < 32) : (bytes k.val).get! j = (bytes b.val).get! j := by
    have hbl : b.val.length = 64 := by rw [b.property, lit]
    have hkl : k.val.length = 32 := by rw [k.property, lit]
    rw [OneBlock.get, OneBlock.get, List.getElem?_eq_getElem (by rw [List.length_map, hkl]; omega),
      List.getElem?_eq_getElem (by rw [List.length_map, hbl]; omega)]
    simp [k, List.getElem_take]
  have hw : (Blake3.wordsLE (bytes k.val) 0 8)[i.val] = (Blake3.wordsLE (bytes b.val) 0 16)[i.val] := by
    simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
    rw [same _ (by omega), same _ (by omega), same _ (by omega), same _ (by omega)]
  rw [hw] at h1
  exact u32_eq_of_bv (congrArg UInt32.toBitVec h1)

private theorem zero_tail_word (b : Block)
    (hz : ∀ j : Nat, 32 ≤ j → (hj : j < 64) → b.val[j]'(by rw [b.property, lit]; exact hj) = 0#u8)
    (i : Fin 8) : (Blake3.wordsLE (bytes b.val) 0 16)[i.val + 8] = 0 := by
  have hbl : b.val.length = 64 := by rw [b.property, lit]
  have zb (j : Nat) (h1 : 32 ≤ j) (h2 : j < 64) : (bytes b.val).get! j = 0 := by
    rw [OneBlock.get, List.getElem?_eq_getElem (by rw [List.length_map, hbl]; exact h2)]
    simp [hz j h1 h2, byte]
  simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
  rw [zb _ (by omega) (by omega), zb _ (by omega) (by omega),
      zb _ (by omega) (by omega), zb _ (by omega) (by omega)]
  rfl

private theorem compress_for7 (step : Vector Blake3.Word 16 → Vector Blake3.Word 16 → Vector Blake3.Word 16)
    (v m : Vector Blake3.Word 16) :
    (forIn [:7] (v, m) fun _ s => pure (ForInStep.yield (step s.1 s.2, Blake3.PERMUTE s.2)) : Id _).run.1 =
      step (step (step (step (step (step (step v m) (Blake3.PERMUTE^[1] m))
        (Blake3.PERMUTE^[2] m)) (Blake3.PERMUTE^[3] m))
        (Blake3.PERMUTE^[4] m)) (Blake3.PERMUTE^[5] m)) (Blake3.PERMUTE^[6] m) := by
  simp [ForIn.forIn]; rfl

private theorem compress_ff (h : Vector Blake3.Word 8) (v : Vector Blake3.Word 16) :
    Blake3.first8 (forIn (List.finRange 8) v fun i s =>
      let s := s.set (Blake3.lo i) (s[Blake3.lo i] ^^^ s[Blake3.hi i])
      let s := s.set (Blake3.hi i) (s[Blake3.hi i] ^^^ h[i])
      pure (ForInStep.yield s) : Id _).run =
      #v[v[0] ^^^ v[8], v[1] ^^^ v[9], v[2] ^^^ v[10], v[3] ^^^ v[11],
         v[4] ^^^ v[12], v[5] ^^^ v[13], v[6] ^^^ v[14], v[7] ^^^ v[15]] := by
  unfold Blake3.first8
  apply Vector.ext; intro i hi
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, ForIn.forIn, List.forIn'_cons,
    List.forIn'_nil, Id.run, Bind.bind, pure, Blake3.lo, Blake3.hi, Vector.getElem_ofFn]
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem init16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Blake3.Word) :
    ((((((((((((((((Vector.replicate 16 (0 : Blake3.Word)).set 0 a0 (by decide)).set 1 a1 (by decide)).set
      2 a2 (by decide)).set 3 a3 (by decide)).set 4 a4 (by decide)).set 5 a5 (by decide)).set
      6 a6 (by decide)).set 7 a7 (by decide)).set 8 a8 (by decide)).set 9 a9 (by decide)).set
      10 a10 (by decide)).set 11 a11 (by decide)).set 12 a12 (by decide)).set 13 a13 (by decide)).set
      14 a14 (by decide)).set 15 a15 (by decide) =
    #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  apply Vector.ext; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem compress_spec (h : Vector Blake3.Word 8) (m : Vector Blake3.Word 16)
    (t : Blake3.Counter) (len flags : Blake3.Word) :
    Blake3.first8 (Blake3.BLAKE3_COMPRESS h m t len flags) =
      let s0 := #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
                   Blake3.IV[0], Blake3.IV[1], Blake3.IV[2], Blake3.IV[3],
                   Blake3.low t, Blake3.high t, len, flags]
      let s1 := blake3Round s0 m
      let s2 := blake3Round s1 (Blake3.PERMUTE^[1] m)
      let s3 := blake3Round s2 (Blake3.PERMUTE^[2] m)
      let s4 := blake3Round s3 (Blake3.PERMUTE^[3] m)
      let s5 := blake3Round s4 (Blake3.PERMUTE^[4] m)
      let s6 := blake3Round s5 (Blake3.PERMUTE^[5] m)
      let s7 := blake3Round s6 (Blake3.PERMUTE^[6] m)
      #v[s7[0] ^^^ s7[8], s7[1] ^^^ s7[9], s7[2] ^^^ s7[10], s7[3] ^^^ s7[11],
         s7[4] ^^^ s7[12], s7[5] ^^^ s7[13], s7[6] ^^^ s7[14], s7[7] ^^^ s7[15]] := by
  unfold Blake3.BLAKE3_COMPRESS
  dsimp only [Id.run, Bind.bind, pure]
  rw [init16]
  have h7 := compress_for7 blake3Round
    #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
       Blake3.IV[0], Blake3.IV[1], Blake3.IV[2], Blake3.IV[3],
       Blake3.low t, Blake3.high t, len, flags] m
  have hff := compress_ff h
  exact (hff _).trans (congrArg (fun s =>
    #v[s[0] ^^^ s[8], s[1] ^^^ s[9], s[2] ^^^ s[10], s[3] ^^^ s[11],
       s[4] ^^^ s[12], s[5] ^^^ s[13], s[6] ^^^ s[14], s[7] ^^^ s[15]]) h7)

/-- **Main Pure-Rust Cryptographic Theorem:** For every chaining value `cv`,
    every 64-byte block `b` whose upper half `b[32..64]` is zero (the BLAKE3
    padding invariant for `block_len ≤ 32`), every `block_len : U8`, every
    `counter : U64`, and every `flags : U8`, the shipped pure-Rust
    `Platform::compress_in_place_x86_scalar_le32` returns the exact low 8 words
    of C2SP `Blake3.BLAKE3_COMPRESS`. Holds in both `dev` and `release` with
    ZERO assembly hypotheses. -/
theorem compress_eq (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8)
    (hz : ∀ j : Nat, 32 ≤ j → (hj : j < 64) → b.val[j]'(by rw [b.property, lit]; exact hj) = 0#u8) :
    platform.Platform.compress_in_place_x86_scalar_le32 cv b n t f =
      ok (rust (Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv)
        (Blake3.wordsLE (bytes b.val) 0 16) t.val.toUInt64 n.val.toUInt32 f.val.toUInt32))) := by
  let m := Blake3.wordsLE (bytes b.val) 0 16
  let v0 : Vector Blake3.Word 16 :=
    #v[(words cv)[0], (words cv)[1], (words cv)[2], (words cv)[3],
       (words cv)[4], (words cv)[5], (words cv)[6], (words cv)[7],
       Blake3.IV[0], Blake3.IV[1], Blake3.IV[2], Blake3.IV[3],
       Blake3.low t.val.toUInt64, Blake3.high t.val.toUInt64, n.val.toUInt32, f.val.toUInt32]
  let s0 := v0
  let s1 := blake3Round s0 m
  let s2 := blake3Round s1 (Blake3.PERMUTE^[1] m)
  let s3 := blake3Round s2 (Blake3.PERMUTE^[2] m)
  let s4 := blake3Round s3 (Blake3.PERMUTE^[3] m)
  let s5 := blake3Round s4 (Blake3.PERMUTE^[4] m)
  let s6 := blake3Round s5 (Blake3.PERMUTE^[5] m)
  let s7 := blake3Round s6 (Blake3.PERMUTE^[6] m)
  have hm_eq : Array.make 16#usize [
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[0]'(by rw [b.property, lit]; decide), b.val[1]'(by rw [b.property, lit]; decide),
        b.val[2]'(by rw [b.property, lit]; decide), b.val[3]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[4]'(by rw [b.property, lit]; decide), b.val[5]'(by rw [b.property, lit]; decide),
        b.val[6]'(by rw [b.property, lit]; decide), b.val[7]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[8]'(by rw [b.property, lit]; decide), b.val[9]'(by rw [b.property, lit]; decide),
        b.val[10]'(by rw [b.property, lit]; decide), b.val[11]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[12]'(by rw [b.property, lit]; decide), b.val[13]'(by rw [b.property, lit]; decide),
        b.val[14]'(by rw [b.property, lit]; decide), b.val[15]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[16]'(by rw [b.property, lit]; decide), b.val[17]'(by rw [b.property, lit]; decide),
        b.val[18]'(by rw [b.property, lit]; decide), b.val[19]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[20]'(by rw [b.property, lit]; decide), b.val[21]'(by rw [b.property, lit]; decide),
        b.val[22]'(by rw [b.property, lit]; decide), b.val[23]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[24]'(by rw [b.property, lit]; decide), b.val[25]'(by rw [b.property, lit]; decide),
        b.val[26]'(by rw [b.property, lit]; decide), b.val[27]'(by rw [b.property, lit]; decide)]),
      core.num.U32.from_le_bytes (Array.make 4#usize [
        b.val[28]'(by rw [b.property, lit]; decide), b.val[29]'(by rw [b.property, lit]; decide),
        b.val[30]'(by rw [b.property, lit]; decide), b.val[31]'(by rw [b.property, lit]; decide)]),
      0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32] = arr16 m := by
    apply Std.Array.ext
    rw [Array.make_val, arr16, Array.from_val]
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [List.getElem_map, Vector.getElem_toList]
    have h16 : j < 16 := by simp at hj; exact hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact decode_block_word b ⟨0, by decide⟩
    · exact decode_block_word b ⟨1, by decide⟩
    · exact decode_block_word b ⟨2, by decide⟩
    · exact decode_block_word b ⟨3, by decide⟩
    · exact decode_block_word b ⟨4, by decide⟩
    · exact decode_block_word b ⟨5, by decide⟩
    · exact decode_block_word b ⟨6, by decide⟩
    · exact decode_block_word b ⟨7, by decide⟩
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨0, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨1, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨2, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨3, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨4, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨5, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨6, by decide⟩]; rfl
    · change 0#u32 = _; rw [zero_tail_word b hz ⟨7, by decide⟩]; rfl
  have hv0_eq : Array.make 16#usize [
      cv.val[0]'(by rw [cv.property, lit]; decide), cv.val[1]'(by rw [cv.property, lit]; decide),
      cv.val[2]'(by rw [cv.property, lit]; decide), cv.val[3]'(by rw [cv.property, lit]; decide),
      cv.val[4]'(by rw [cv.property, lit]; decide), cv.val[5]'(by rw [cv.property, lit]; decide),
      cv.val[6]'(by rw [cv.property, lit]; decide), cv.val[7]'(by rw [cv.property, lit]; decide),
      1779033703#u32, 3144134277#u32, 1013904242#u32, 2773480762#u32,
      ⟨(Blake3.low t.val.toUInt64).toBitVec⟩, ⟨(Blake3.high t.val.toUInt64).toBitVec⟩,
      core.convert.num.FromU32U8.from n, core.convert.num.FromU32U8.from f] = arr16 v0 := by
    apply Std.Array.ext
    have hu (u : U8) : core.convert.num.FromU32U8.from u = ⟨u.val.toUInt32.toBitVec⟩ := by
      apply UScalar.eq_of_val_eq
      simp only [core.convert.num.FromU32U8.from, UScalar.val, BitVec.toNat_setWidth,
        UScalarTy.U32_numBits_eq, Nat.toUInt32]
      rfl
    simp only [arr16, v0, Array.make_val, Array.from_val, Vector.toList_mk, List.map_cons,
      List.map_nil, Blake3.IV, Vector.getElem_mk, words, Vector.getElem_ofFn, elt, as32, hu]
    rfl
  rw [compress_spec]
  dsimp only
  unfold platform.Platform.compress_in_place_x86_scalar_le32 platform.Platform.compress_x86_scalar_le32_state
  have idx_cv (k : Usize) (hk : k.val < 8) : Array.index_usize cv k = ok (cv.val[k.val]'(by rw [cv.property, lit]; exact hk)) :=
    array_idx cv k (by rw [lit]; exact hk)
  have idx_iv (k : Usize) (hk : k.val < 8) : Array.index_usize IV k = ok (IV.val[k.val]'(by rw [IV.property, lit]; exact hk)) :=
    array_idx IV k (by rw [lit]; exact hk)
  have idx_c (k : Usize) (hk : k.val < 8) : Array.index_usize (core.num.U64.to_le_bytes t) k =
      ok ((core.num.U64.to_le_bytes t).val[k.val]'(by rw [(core.num.U64.to_le_bytes t).property, lit]; exact hk)) :=
    array_idx (core.num.U64.to_le_bytes t) k (by rw [lit]; exact hk)
  have idx_b (k : Usize) (hk : k.val < 64) : Array.index_usize b k = ok (b.val[k.val]'(by rw [b.property, lit]; exact hk)) :=
    array_idx b k (by rw [lit]; exact hk)
  have idx_m8 (a : A U32 8#usize) (k : Usize) (hk : k.val < 8) : Array.index_usize a k = ok (a.val[k.val]'(by rw [a.property, lit]; exact hk)) :=
    array_idx a k (by rw [lit]; exact hk)
  simp only [Std.lift, bind_ok, lit,
    idx_cv 0#usize (by decide), idx_cv 1#usize (by decide), idx_cv 2#usize (by decide), idx_cv 3#usize (by decide),
    idx_cv 4#usize (by decide), idx_cv 5#usize (by decide), idx_cv 6#usize (by decide), idx_cv 7#usize (by decide),
    idx_iv 0#usize (by decide), idx_iv 1#usize (by decide), idx_iv 2#usize (by decide), idx_iv 3#usize (by decide),
    idx_c 0#usize (by decide), idx_c 1#usize (by decide), idx_c 2#usize (by decide), idx_c 3#usize (by decide),
    idx_c 4#usize (by decide), idx_c 5#usize (by decide), idx_c 6#usize (by decide), idx_c 7#usize (by decide),
    idx_b 0#usize (by decide), idx_b 1#usize (by decide), idx_b 2#usize (by decide), idx_b 3#usize (by decide),
    idx_b 4#usize (by decide), idx_b 5#usize (by decide), idx_b 6#usize (by decide), idx_b 7#usize (by decide),
    idx_b 8#usize (by decide), idx_b 9#usize (by decide), idx_b 10#usize (by decide), idx_b 11#usize (by decide),
    idx_b 12#usize (by decide), idx_b 13#usize (by decide), idx_b 14#usize (by decide), idx_b 15#usize (by decide),
    idx_b 16#usize (by decide), idx_b 17#usize (by decide), idx_b 18#usize (by decide), idx_b 19#usize (by decide),
    idx_b 20#usize (by decide), idx_b 21#usize (by decide), idx_b 22#usize (by decide), idx_b 23#usize (by decide),
    idx_b 24#usize (by decide), idx_b 25#usize (by decide), idx_b 26#usize (by decide), idx_b 27#usize (by decide),
    idx_b 28#usize (by decide), idx_b 29#usize (by decide), idx_b 30#usize (by decide), idx_b 31#usize (by decide),
    show IV.val[0]'(by rw [IV.property, lit]; decide) = 1779033703#u32 by rw [IV]; rfl,
    show IV.val[1]'(by rw [IV.property, lit]; decide) = 3144134277#u32 by rw [IV]; rfl,
    show IV.val[2]'(by rw [IV.property, lit]; decide) = 1013904242#u32 by rw [IV]; rfl,
    show IV.val[3]'(by rw [IV.property, lit]; decide) = 2773480762#u32 by rw [IV]; rfl,
    idx_m8 _ 0#usize (by decide), idx_m8 _ 1#usize (by decide), idx_m8 _ 2#usize (by decide), idx_m8 _ 3#usize (by decide),
    idx_m8 _ 4#usize (by decide), idx_m8 _ 5#usize (by decide), idx_m8 _ 6#usize (by decide), idx_m8 _ 7#usize (by decide),
    Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ,
    (u64_lo_hi t).1, (u64_lo_hi t).2, hv0_eq, hm_eq]
  rw [round_eq s0 m 0#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s0 (Blake3.PERMUTE^[0#usize.val] m) = s1 from rfl]
  rw [round_eq s1 m 1#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s1 (Blake3.PERMUTE^[1#usize.val] m) = s2 from rfl]
  rw [round_eq s2 m 2#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s2 (Blake3.PERMUTE^[2#usize.val] m) = s3 from rfl]
  rw [round_eq s3 m 3#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s3 (Blake3.PERMUTE^[3#usize.val] m) = s4 from rfl]
  rw [round_eq s4 m 4#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s4 (Blake3.PERMUTE^[4#usize.val] m) = s5 from rfl]
  rw [round_eq s5 m 5#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s5 (Blake3.PERMUTE^[5#usize.val] m) = s6 from rfl]
  rw [round_eq s6 m 6#usize (by rw [lit]; decide)]
  simp only [bind_ok, show blake3Round s6 (Blake3.PERMUTE^[6#usize.val] m) = s7 from rfl]
  have upd_cv (a : CV) (k : Usize) (hk : k.val < 8) (x : U32) :
      Array.update a k x = ok (Std.Array.set a k x) := array_upd a k (by rw [lit]; exact hk) x
  simp only [bind_ok,
    index_arr16 s7 0#usize (by decide), index_arr16 s7 1#usize (by decide),
    index_arr16 s7 2#usize (by decide), index_arr16 s7 3#usize (by decide),
    index_arr16 s7 4#usize (by decide), index_arr16 s7 5#usize (by decide),
    index_arr16 s7 6#usize (by decide), index_arr16 s7 7#usize (by decide),
    index_arr16 s7 8#usize (by decide), index_arr16 s7 9#usize (by decide),
    index_arr16 s7 10#usize (by decide), index_arr16 s7 11#usize (by decide),
    index_arr16 s7 12#usize (by decide), index_arr16 s7 13#usize (by decide),
    index_arr16 s7 14#usize (by decide), index_arr16 s7 15#usize (by decide),
    xor32, lit,
    upd_cv _ 0#usize (by decide), upd_cv _ 1#usize (by decide),
    upd_cv _ 2#usize (by decide), upd_cv _ 3#usize (by decide),
    upd_cv _ 4#usize (by decide), upd_cv _ 5#usize (by decide),
    upd_cv _ 6#usize (by decide), upd_cv _ 7#usize (by decide)]
  apply congrArg ok; apply Std.Array.ext
  have hlen : cv.val.length = 8 := by rw [cv.property, lit]
  simp only [Array.set_val_eq, rust, Array.from_val, lit]
  apply List.ext_getElem (by simp [hlen])
  intro j hj _
  have hj8 : j < 8 := by simp [hlen] at hj; exact hj
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [hlen, s7, s6, s5, s4, s3, s2, s1, s0, v0, m]
end X86Scalar
