import Kernel

/-! Seekable XOF streaming proof (`Output::root_output_block`, `OutputReader::new`,
    `position`, `remaining`, `set_position`, `fill_one_block`, `fill`).

    Proves across BOTH `dev` and `release` profiles:
    1. Exact position & remaining arithmetic over `0 .. 2^64 - 1` (zero `u64` wraparound).
    2. Exact refusal past `2^64 - 1` (reproducing and closing historical bug `BLAKE3#423`).
    3. Exact C2SP `Blake3.output` byte equivalence for arbitrary seek positions and
       arbitrary multi-call streaming splits (`fill(a); fill(b) == fill(a ++ b)`),
       including cached partial-block prefix, `xof_many` middle, and cached partial tail. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Stream.Xof
open OneBlock

/-- C2SP `Node` represented by a Rust `hasher.Output` (independent of `counter`,
    which `OutputReader` advances as it streams XOF blocks). -/
def toNode (o : hasher.Output) : Blake3.Node :=
  { h := words o.input_chaining_value
    m := Blake3.wordsLE (bytes o.block.val) 0 16
    t := 0
    len := o.block_len.val.toUInt32
    flags := o.flags.val.toUInt32 }

/-- Byte `i` of the C2SP BLAKE3 XOF stream for `node`. -/
def xofByte (node : Blake3.Node) (i : Nat) : UInt8 :=
  (xofBlockBytes node.h node.m (i / 64) node.len (node.flags ||| Blake3.ROOT))[i % 64]'(by
    rw [xofBlockBytes_length]; exact Nat.mod_lt i (by decide))

/-- Exact C2SP XOF window `[pos, pos + len)`. -/
def xofWindow (node : Blake3.Node) (pos len : Nat) : List UInt8 :=
  (List.range len).map fun k => xofByte node (pos + k)

theorem xofWindow_length (node : Blake3.Node) (pos len : Nat) :
    (xofWindow node pos len).length = len := by
  simp [xofWindow]

theorem xofWindow_zero (node : Blake3.Node) (pos : Nat) :
    xofWindow node pos 0 = [] := rfl

theorem xofWindow_append (node : Blake3.Node) (pos a b : Nat) :
    xofWindow node pos (a + b) = xofWindow node pos a ++ xofWindow node (pos + a) b := by
  apply List.ext_getElem
  · simp [xofWindow]
  · intro i hi _
    simp only [xofWindow_length] at hi
    simp only [xofWindow, List.getElem_map, List.getElem_range]
    by_cases hlt : i < a
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1; omega

private theorem flatMap_flatten_eq {α β : Type _} (f : α → List β) (xss : List (List α)) :
    xss.flatten.flatMap f = (xss.map (List.flatMap f)).flatten := by
  induction xss with
  | nil => rfl
  | cons hd tl ih => simp [List.flatMap_append, ih]

/-- `xofWindow` agrees with C2SP `Blake3.output` for every `pos` and `len`. -/
theorem xofWindow_eq_c2sp (node : Blake3.Node) (pos len : Nat) :
    xofWindow node pos len = (Blake3.output node (pos + len)).data.toList.drop pos := by
  let f := fun i : Nat =>
    (Blake3.BLAKE3_COMPRESS node.h node.m i.toUInt64 node.len (node.flags ||| Blake3.ROOT)).toList
  let nblocks := (pos + len + 63) / 64
  have hflat :
      (((List.range nblocks).map f).flatten.flatMap Walk.octets) =
        xofBlocks node.h node.m 0 nblocks node.len (node.flags ||| Blake3.ROOT) := by
    unfold xofBlocks
    rw [flatMap_flatten_eq, List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def, Nat.zero_add, f, xofBlockBytes, Blake3.bytesLE, List.toList_toArray]
    rfl
  have hget_blocks (m : Nat) (k : Nat) (hk : k < 64 * m) :
      (xofBlocks node.h node.m 0 m node.len (node.flags ||| Blake3.ROOT))[k]'(by
        rw [xofBlocks_length]; exact hk) = xofByte node k := by
    induction m with
    | zero => omega
    | succ m ih =>
      have hsplit :
          xofBlocks node.h node.m 0 (m + 1) node.len (node.flags ||| Blake3.ROOT) =
          xofBlocks node.h node.m 0 m node.len (node.flags ||| Blake3.ROOT) ++
          xofBlockBytes node.h node.m m node.len (node.flags ||| Blake3.ROOT) := by
        simp [xofBlocks, List.range_succ, List.map_append, List.flatten_append]
      simp only [hsplit]
      by_cases hlt : k < 64 * m
      · rw [List.getElem_append_left (by rw [xofBlocks_length]; exact hlt)]
        exact ih hlt
      · rw [List.getElem_append_right (by rw [xofBlocks_length]; omega)]
        have hlen := xofBlocks_length node.h node.m 0 m node.len (node.flags ||| Blake3.ROOT)
        have hd : k / 64 = m := by omega
        have hm : k % 64 = k - 64 * m := by omega
        simp only [xofByte, hd, hm, hlen]
  unfold Blake3.output Blake3.bytesLE
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.toList_toArray, Nat.sub_zero, List.drop_zero, List.drop_take, Nat.add_sub_cancel_left]
  change xofWindow node pos len =
    ((((List.range nblocks).map f).flatten.flatMap Walk.octets).drop pos).take len
  rw [hflat]
  apply List.ext_getElem
  · rw [xofWindow_length, List.length_take, List.length_drop, xofBlocks_length]; omega
  · intro i hi _
    rw [xofWindow_length] at hi
    simp only [xofWindow, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    exact (hget_blocks nblocks (pos + i) (by omega)).symm

theorem xofWindow_single_block (node : Blake3.Node) (t off take : Nat) (h : off + take ≤ 64) :
    xofWindow node (64 * t + off) take =
      ((xofBlockBytes node.h node.m t node.len (node.flags ||| Blake3.ROOT)).drop off).take take := by
  apply List.ext_getElem
  · rw [xofWindow_length, List.length_take, List.length_drop, xofBlockBytes_length]; omega
  · intro i hi _
    rw [xofWindow_length] at hi
    simp only [xofWindow, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    unfold xofByte
    have hd : (64 * t + off + i) / 64 = t := by omega
    have hm : (64 * t + off + i) % 64 = off + i := by omega
    simp only [hd, hm]

theorem xofWindow_full_blocks (node : Blake3.Node) (t cnt : Nat) :
    xofWindow node (64 * t) (64 * cnt) =
      xofBlocks node.h node.m t cnt node.len (node.flags ||| Blake3.ROOT) := by
  induction cnt with
  | zero => simp [xofWindow, xofBlocks]
  | succ cnt ih =>
    have hstep : 64 * (t + cnt) = 64 * t + 64 * cnt := by omega
    rw [Nat.mul_succ, xofWindow_append, ih, ← hstep]
    have hsb := xofWindow_single_block node (t + cnt) 0 64 (by decide)
    simp only [Nat.add_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq (xofBlockBytes_length _ _ _ _ _))] at hsb
    rw [hsb]
    simp [xofBlocks, List.range_succ, List.map_append, List.flatten_append]

/-- Structural and cache-coherence invariant of `OutputReader` at byte offset `pos`. -/
structure ValidReader (r : OutputReader) (node : Blake3.Node) (pos : Nat) : Prop where
  pos_lt : pos < 2^64
  node_eq : toNode r.inner = node
  block_len_le : r.inner.block_len.val ≤ 64
  counter_eq : r.inner.counter.val = pos / 64
  within_eq : r.position_within_block.val = pos % 64
  cache_mid_block : r.cache_valid = true → 0 < pos % 64
  cache_ok : r.cache_valid = true →
    r.cached_block.val.map byte =
      xofBlockBytes node.h node.m (pos / 64) node.len (node.flags ||| Blake3.ROOT)

private theorem flags_root (f : U8) :
    (f ||| 8#u8).val.toUInt32 = (f.val.toUInt32 ||| Blake3.ROOT) := by
  rw [u8_or_toUInt32]; rfl

private theorem cast_block_len_u64 : UScalar.cast .U64 BLOCK_LEN = 64#u64 := by
  apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, BLOCK_LEN, lit, lit]; rfl

theorem new_spec (o : hasher.Output) (hc : o.counter = 0#u64) (hl : o.block_len.val ≤ 64) :
    ∃ r, OutputReader.new o = ok r ∧ ValidReader r (toNode o) 0 := by
  refine ⟨_, rfl, ⟨by decide, rfl, hl, by simp [hc], rfl, (fun h => by cases h), (fun h => by cases h)⟩⟩

theorem position_spec (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) :
    r.position = ok (word pos) := by
  have hm : r.inner.counter.val * (64#u64).val < 2^UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq, hr.counter_eq, lit]; have := hr.pos_lt; omega
  have hcast : (UScalar.cast .U64 r.position_within_block).val = pos % 64 := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hr.within_eq, Nat.mod_eq_of_lt (by omega)]
  have hmul := mul_u64 r.inner.counter 64#u64 hm
  have hadd : (word (r.inner.counter.val * (64#u64).val) : U64).val +
      (UScalar.cast .U64 r.position_within_block).val = pos := by
    rw [wval hm, hcast, hr.counter_eq, lit]; omega
  have hsum := add_u64 (word (r.inner.counter.val * (64#u64).val))
    (UScalar.cast .U64 r.position_within_block) (by rw [hadd, UScalarTy.U64_numBits_eq]; exact hr.pos_lt)
  simp only [OutputReader.position, Std.lift, cast_block_len_u64, bind_ok, hmul, hsum, hadd]

theorem remaining_spec (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) :
    r.remaining = ok (word (2^64 - 1 - pos)) := by
  have hp := position_spec r node pos hr
  have hpos_val : (word pos : U64).val = pos := wval (by rw [UScalarTy.U64_numBits_eq]; exact hr.pos_lt)
  have hmax : (core.num.U64.MAX : U64).val = 2^64 - 1 := by rfl
  have hsub := sub_u64 core.num.U64.MAX (word pos) (by rw [hmax, hpos_val]; have := hr.pos_lt; omega)
  simp only [OutputReader.remaining, hp, bind_ok, hsub, hmax, hpos_val]

theorem set_position_spec (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) (target : U64) :
    ∃ r', r.set_position target = ok r' ∧ ValidReader r' node target.val ∧ r'.cache_valid = false := by
  have hrem := rem_exact target 64#u64 (by decide)
  have hdiv := div_exact target 64#u64 (by decide)
  have hrem_val : (word (target.val % (64#u64).val) : U64).val = target.val % 64 := by
    rw [wval (by rw [UScalarTy.U64_numBits_eq, lit]; omega), lit]
  have hconv := u8_from_u64 (word (target.val % (64#u64).val)) (by rw [hrem_val]; exact Nat.mod_lt _ (by decide))
  refine ⟨{ r with
      inner := { r.inner with counter := word (target.val / (64#u64).val) }
      position_within_block := word (word (target.val % (64#u64).val) : U64).val
      cache_valid := false }, ?_,
    ⟨by simpa [UScalarTy.U64_numBits_eq] using target.hBounds,
      hr.node_eq, hr.block_len_le, ?_, ?_, (fun h => by cases h), (fun h => by cases h)⟩, rfl⟩
  · simp only [OutputReader.set_position, Std.lift, cast_block_len_u64, bind_ok,
      hrem, hconv, core.result.Result.expect, hdiv]
  · rw [wval (by rw [UScalarTy.U64_numBits_eq, lit]; have := target.hBounds; rw [UScalarTy.U64_numBits_eq] at this; omega), lit]
  · rw [hrem_val]; exact wval (by rw [UScalarTy.U8_numBits_eq]; omega)

private theorem cast_buf_len_u64 (buf : Slice U8) :
    (UScalar.cast .U64 buf.len).val = buf.val.length := by
  have hlen : buf.len.val = buf.val.length := by simp [Slice.len]
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hlen, Nat.mod_eq_of_lt (slice_len_lt_u64 buf)]

private theorem is_empty_true (s : Slice U8) (h : s.val.length = 0) :
    core.slice.Slice.is_empty s = ok true := by
  have hl : s.val = [] := List.eq_nil_of_length_eq_zero h
  simp [core.slice.Slice.is_empty, hl]

private theorem is_empty_false (s : Slice U8) (h : s.val.length ≠ 0) :
    core.slice.Slice.is_empty s = ok false := by
  have hl : s.val ≠ [] := fun heq => h (by simp [heq])
  simp [core.slice.Slice.is_empty, hl]

variable [host : Runtime]

/-- `Output::root_output_block` equals the exact C2SP 64-byte XOF block at `o.counter`. -/
theorem root_output_block_spec (xof : C_xof host) (o : hasher.Output) (hl : o.block_len.val ≤ 64) :
    o.root_output_block =
      ok (packBlock
        (xofBlockBytes (toNode o).h (toNode o).m o.counter.val (toNode o).len ((toNode o).flags ||| Blake3.ROOT))
        (xofBlockBytes_length _ _ _ _ _)) := by
  have hr : ROOT = ok 8#u8 := by rw [ROOT]; rfl
  simp only [hasher.Output.root_output_block, trace.counted, hr, Std.lift, bind_ok]
  rw [compress_xof_ok xof o.platform o.input_chaining_value o.block o.block_len o.counter (o.flags ||| 8#u8) hl]
  simp only [xofBlock, toNode, flags_root]

/-- `OutputReader::fill_one_block` on a non-empty buffer fills `min(buf.len, 64 - pos % 64)`
    exact C2SP XOF bytes, advances position without `u64` overflow, and preserves `ValidReader`. -/
theorem fill_one_block_spec (xof : C_xof host) (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) (buf : Slice U8)
    (hne : 0 < buf.val.length) (hfit : pos + buf.val.length < 2^64) :
    ∃ (tail : Slice U8) (back : Slice U8 → Slice U8) (r' : OutputReader),
      r.fill_one_block buf = ok (tail, back, r') ∧
      let take := min buf.val.length (64 - pos % 64)
      tail.val.length = buf.val.length - take ∧
      ValidReader r' node (pos + take) ∧
      (∀ t' : Slice U8, t'.val.length = tail.val.length →
        (back t').val.length = buf.val.length ∧
        (back t').val.map byte = xofWindow node pos take ++ t'.val.map byte) := by
  have hwithin_lt : pos % 64 < 64 := Nat.mod_lt pos (by decide)
  have hcache :
      ∃ a : Block,
        (if r.cache_valid then ok (r.cached_block, r.cache_valid)
         else do let a1 ← r.inner.root_output_block; ok (a1, true)) = ok (a, true) ∧
        a.val.map byte = xofBlockBytes node.h node.m (pos / 64) node.len (node.flags ||| Blake3.ROOT) := by
    cases hcv : r.cache_valid
    · simp only [Bool.false_eq_true, ↓reduceIte, root_output_block_spec xof r.inner hr.block_len_le,
        hr.node_eq, hr.counter_eq, bind_ok]
      exact ⟨_, rfl, packBlock_bytes _ _⟩
    · simp only [↓reduceIte]
      exact ⟨r.cached_block, rfl, hr.cache_ok hcv⟩
  obtain ⟨a, ha_run, ha_bytes⟩ := hcache
  let startU : Usize := UScalar.cast .Usize r.position_within_block
  have hstart : startU.val = pos % 64 := by
    rw [UScalar.cast_val_eq, hr.within_eq, Nat.mod_eq_of_lt (small_usize (by omega))]
  obtain ⟨outBytes, hout_run, hout_val, hout_bytes_len⟩ :=
    array_drop_spec a startU (by rw [hstart, lit]; omega)
  rw [lit, hstart] at hout_bytes_len
  let takeN := min buf.val.length (64 - pos % 64)
  have htake_pos : 0 < takeN := by omega
  have htake_val : (word takeN : Usize).val = takeN := wval (small_usize (by omega))
  have hmin : core.cmp.min core.cmp.OrdUsize buf.len outBytes.len = ok (word takeN) := by
    unfold core.cmp.min core.cmp.OrdUsize core.cmp.impls.OrdUsize.min
    apply congrArg ok; apply UScalar.eq_of_val_eq
    rw [htake_val]
    dsimp only
    by_cases h : outBytes.len < buf.len
    · rw [ite_eq_left h]
      have hlt : 64 - pos % 64 < buf.val.length := by
        have := (UScalar.lt_equiv _ _).mp h
        simpa [Slice.len, hout_bytes_len] using this
      rw [show outBytes.len.val = 64 - pos % 64 by simp [Slice.len, hout_bytes_len]]
      exact (Nat.min_eq_right (Nat.le_of_lt hlt)).symm
    · rw [ite_eq_right h]
      have hle : buf.val.length ≤ 64 - pos % 64 := by
        have : ¬ (64 - pos % 64 < buf.val.length) := by
          intro hlt; apply h; rw [UScalar.lt_equiv]; simpa [Slice.len, hout_bytes_len] using hlt
        omega
      rw [show buf.len.val = buf.val.length by simp [Slice.len]]
      exact (Nat.min_eq_left hle).symm
  have hle_buf : (word takeN : Usize).val ≤ buf.val.length := by rw [htake_val]; exact Nat.min_le_left _ _
  obtain ⟨⟨⟨head, tail⟩, split_back⟩, hsplit_run, hhead_len, htail_len, hhead_eq, htail_eq, hsplit_back⟩ :=
    Checked.succeeds (core.slice.Slice.split_at_mut.spec buf (word takeN) (by simpa [Slice.length] using hle_buf))
  simp only [Slice.length, htake_val] at hhead_len htail_len
  obtain ⟨s, hs_run, hs_val, hs_len⟩ :=
    slice_take_spec outBytes (word takeN) (by rw [htake_val, hout_bytes_len]; exact Nat.min_le_right _ _)
  rw [htake_val] at hs_len
  have hcp := copy head s (by rw [hhead_len, hs_len])
  have hs_bytes : s.val.map byte = xofWindow node pos takeN := by
    rw [hs_val, hout_val, List.map_take, List.map_drop, ha_bytes, hstart, htake_val]
    have hp : pos = 64 * (pos / 64) + pos % 64 := (Nat.div_add_mod pos 64).symm
    conv => rhs; rw [hp]
    exact (xofWindow_single_block node (pos / 64) (pos % 64) takeN (by omega)).symm
  have hconv := u8_from_usize (word takeN) (by rw [htake_val]; omega)
  have hadd8 := add_u8 r.position_within_block (word takeN) (by
    rw [UScalarTy.U8_numBits_eq, hr.within_eq, wval (by rw [UScalarTy.U8_numBits_eq]; omega)]; omega)
  have hi4_val : (word (r.position_within_block.val + (word takeN : U8).val) : U8).val = pos % 64 + takeN := by
    rw [wval (by rw [UScalarTy.U8_numBits_eq, hr.within_eq, wval (by rw [UScalarTy.U8_numBits_eq]; omega)]; omega),
      hr.within_eq, wval (by rw [UScalarTy.U8_numBits_eq]; omega)]
  have hi5_val : (core.convert.num.FromUsizeU8.from
      (word (r.position_within_block.val + (word takeN : U8).val) : U8)).val = pos % 64 + takeN := by
    change (UScalar.cast .Usize _).val = _
    rw [UScalar.cast_val_eq, hi4_val, Nat.mod_eq_of_lt (small_usize (by omega))]
  have hback_spec : ∀ t' : Slice U8, t'.val.length = tail.val.length →
      (split_back (s, t')).val.length = buf.val.length ∧
      (split_back (s, t')).val.map byte = xofWindow node pos takeN ++ t'.val.map byte := by
    intro t' ht'
    obtain ⟨hsb_val, hsb_len⟩ := hsplit_back s t'
      (by simpa [Slice.length, htake_val] using hs_len)
      (by simpa [Slice.length, htake_val] using ht'.trans htail_len)
    exact ⟨by simpa [Slice.length] using hsb_len, by rw [hsb_val, List.map_append, hs_bytes]⟩
  by_cases hhit : pos % 64 + takeN = 64
  · have hdiv_next : (pos + takeN) / 64 = pos / 64 + 1 := by omega
    have hmod_next : (pos + takeN) % 64 = 0 := by omega
    have hc_lt : r.inner.counter.val + (1#u64).val < 2^UScalarTy.U64.numBits := by
      rw [UScalarTy.U64_numBits_eq, hr.counter_eq, lit]; omega
    have hadd64 := add_u64 r.inner.counter 1#u64 hc_lt
    have heq64 : core.convert.num.FromUsizeU8.from
        (word (r.position_within_block.val + (word takeN : U8).val) : U8) = BLOCK_LEN :=
      UScalar.eq_of_val_eq (by rw [hi5_val, BLOCK_LEN, lit, hhit])
    refine ⟨tail, fun s1 => split_back (s, s1),
      { inner := { r.inner with counter := word (r.inner.counter.val + (1#u64).val) }
        position_within_block := 0#u8, cached_block := a, cache_valid := false },
      ?_, htail_len, ?_, hback_spec⟩
    · simp only [OutputReader.fill_one_block, ha_run, bind_ok, uncurry_apply_pair, Std.lift,
        show UScalar.cast .Usize r.position_within_block = startU from rfl,
        hout_run, hmin, hsplit_run, hs_run, hcp, hconv, htake_val,
        core.result.Result.expect, hadd8, heq64, ↓reduceIte, hadd64]
    · refine ⟨by omega, hr.node_eq, hr.block_len_le, ?_, hmod_next.symm,
        (fun h => by cases h), (fun h => by cases h)⟩
      rw [wval hc_lt, hr.counter_eq, lit, hdiv_next]
  · have hdiv_same : (pos + takeN) / 64 = pos / 64 := by omega
    have hmod_same : (pos + takeN) % 64 = pos % 64 + takeN := by omega
    have hne64 : core.convert.num.FromUsizeU8.from
        (word (r.position_within_block.val + (word takeN : U8).val) : U8) ≠ BLOCK_LEN := by
      intro heq
      have := congrArg UScalar.val heq
      rw [hi5_val, BLOCK_LEN, lit] at this; exact hhit this
    refine ⟨tail, fun s1 => split_back (s, s1),
      { r with position_within_block := word (r.position_within_block.val + (word takeN : U8).val)
               cached_block := a, cache_valid := true },
      ?_, htail_len, ?_, hback_spec⟩
    · simp only [OutputReader.fill_one_block, ha_run, bind_ok, uncurry_apply_pair, Std.lift,
        show UScalar.cast .Usize r.position_within_block = startU from rfl,
        hout_run, hmin, hsplit_run, hs_run, hcp, hconv, htake_val,
        core.result.Result.expect, hadd8, hne64, ↓reduceIte]
    · refine ⟨by omega, hr.node_eq, hr.block_len_le, by rw [hr.counter_eq, hdiv_same],
        by rw [hi4_val, hmod_same], fun _ => by omega, fun _ => by rw [hdiv_same]; exact ha_bytes⟩

/-- **Historical Bug `BLAKE3#423` Prevention Theorem (both `dev` and `release`):**
    Any non-empty `OutputReader::fill` requesting bytes past `2^64 - 1` fails
    closed with `assertionFailure`, never wrapping `inner.counter` back to `0`. -/
theorem fill_past_end_refused (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) (buf : Slice U8)
    (hne : 0 < buf.val.length) (hpast : 2^64 ≤ pos + buf.val.length) :
    r.fill buf = fail .assertionFailure := by
  have hne_b := is_empty_false buf (by omega)
  have hrem := remaining_spec r node pos hr
  have hcast := cast_buf_len_u64 buf
  have hrem_val : (word (2^64 - 1 - pos) : U64).val = 2^64 - 1 - pos :=
    wval (by rw [UScalarTy.U64_numBits_eq]; omega)
  have hng : ¬ (UScalar.cast .U64 buf.len ≤ (word (2^64 - 1 - pos) : U64)) := by
    rw [UScalar.le_equiv, hcast, hrem_val]; omega
  simp only [OutputReader.fill, hne_b, bind_ok, Bool.false_eq_true, ↓reduceIte,
    Std.lift, hrem, massert, hng, bind_fail]

private theorem fill_aligned_step (xof : C_xof host) (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) (halign : pos % 64 = 0)
    (buf : Slice U8) (hfit : pos + buf.val.length < 2^64) :
    let fb := buf.val.length / 64
    let flen := fb * 64
    ∃ (full rest full1 : Slice U8) (split_back : Slice U8 × Slice U8 → Slice U8) (rMid : OutputReader),
      buf.len / BLOCK_LEN = ok (word fb) ∧
      (word fb : Usize) * BLOCK_LEN = ok (word flen) ∧
      Usize.wrapping_mul (word fb) BLOCK_LEN = word flen ∧
      core.slice.Slice.split_at_mut buf (word flen) = ok ((full, rest), split_back) ∧
      platform.Platform.xof_many r.inner.platform r.inner.input_chaining_value
        r.inner.block r.inner.block_len r.inner.counter (r.inner.flags ||| 8#u8) full = ok full1 ∧
      r.inner.counter + UScalar.cast .U64 (word fb : Usize) = ok rMid.inner.counter ∧
      U64.wrapping_add r.inner.counter (UScalar.cast .U64 (word fb : Usize)) = rMid.inner.counter ∧
      rMid = { r with inner := { r.inner with counter := rMid.inner.counter } } ∧
      r.position_within_block = 0#u8 ∧
      full1.val.length = flen ∧
      rest.val.length = buf.val.length - flen ∧
      rest.val.length < 64 ∧
      ValidReader rMid node (pos + flen) ∧
      (∀ rest' : Slice U8, rest'.val.length = rest.val.length →
        (split_back (full1, rest')).val.length = buf.val.length ∧
        (split_back (full1, rest')).val.map byte = xofWindow node pos flen ++ rest'.val.map byte) := by
  intro fb flen
  have hbuf_lt := slice_len_lt_pow buf
  have hfb_lt : fb < 2^UScalarTy.Usize.numBits := lt_of_le_of_lt (Nat.div_le_self _ _) hbuf_lt
  have hflen_lt : flen < 2^UScalarTy.Usize.numBits := lt_of_le_of_lt (Nat.div_mul_le_self _ _) hbuf_lt
  have hfb_val : (word fb : Usize).val = fb := wval hfb_lt
  have hflen_val : (word flen : Usize).val = flen := wval hflen_lt
  have hdiv : buf.len / BLOCK_LEN = ok (word fb) := by
    simpa [BLOCK_LEN, lit, Slice.len, fb] using div_exact buf.len BLOCK_LEN (by rw [BLOCK_LEN, lit]; decide)
  have hmul := mul_usize (word fb) BLOCK_LEN (by rw [hfb_val, BLOCK_LEN, lit]; exact hflen_lt)
  have hmul_eq : (word ((word fb : Usize).val * (BLOCK_LEN : Usize).val) : Usize) = word flen := by
    apply UScalar.eq_of_val_eq
    rw [wval (by rw [hfb_val, BLOCK_LEN, lit]; exact hflen_lt), hfb_val, BLOCK_LEN, lit, hflen_val]
  rw [hmul_eq] at hmul
  have hpos0 : r.position_within_block = 0#u8 := UScalar.eq_of_val_eq (by rw [hr.within_eq, halign, lit])
  have hle_buf : (word flen : Usize).val ≤ buf.val.length := by rw [hflen_val]; exact Nat.div_mul_le_self _ _
  obtain ⟨⟨⟨full, rest⟩, split_back⟩, hsplit_run, hfull_len, hrest_len, _, _, hsplit_back⟩ :=
    Checked.succeeds (core.slice.Slice.split_at_mut.spec buf (word flen) (by simpa [Slice.length] using hle_buf))
  simp only [Slice.length, hflen_val] at hfull_len hrest_len
  obtain ⟨_, _, hxmany⟩ := xof
  have hfull_mod : full.val.length % 64 = 0 := by rw [hfull_len]; omega
  have hfull_div : full.val.length / 64 = fb := by rw [hfull_len]; omega
  have hcnt_bound : r.inner.counter.val + fb ≤ 2^58 := by rw [hr.counter_eq]; omega
  obtain ⟨full1, hxm_run, hfull1_len, hfull1_bytes⟩ :=
    hxmany r.inner.platform r.inner.input_chaining_value r.inner.block r.inner.block_len
      r.inner.counter (r.inner.flags ||| 8#u8) full hr.block_len_le hfull_mod (by rw [hfull_div]; exact hcnt_bound)
  have hfb_u64 : (UScalar.cast .U64 (word fb : Usize)).val = fb := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hfb_val, Nat.mod_eq_of_lt (by omega)]
  have hc_sum_lt : r.inner.counter.val + (UScalar.cast .U64 (word fb : Usize)).val < 2^UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq, hr.counter_eq, hfb_u64]; omega
  have hadd64 := add_u64 r.inner.counter (UScalar.cast .U64 (word fb : Usize)) hc_sum_lt
  have hfull1_win : full1.val.map byte = xofWindow node pos flen := by
    rw [hfull1_bytes, hfull_div, flags_root]
    have hp : pos = 64 * (pos / 64) := by omega
    conv => rhs; rw [hp, show flen = 64 * fb by omega]
    rw [xofWindow_full_blocks, ← hr.node_eq, hr.counter_eq]; rfl
  let cNew : U64 := word (r.inner.counter.val + (UScalar.cast .U64 (word fb : Usize)).val)
  let rMid : OutputReader := { r with inner := { r.inner with counter := cNew } }
  have hcache_false : r.cache_valid = false := by
    cases hcv : r.cache_valid
    · rfl
    · have := hr.cache_mid_block hcv; omega
  have hrMid_valid : ValidReader rMid node (pos + flen) := by
    refine ⟨by omega, hr.node_eq, hr.block_len_le, ?_, ?_, ?_, ?_⟩
    · change cNew.val = (pos + flen) / 64
      rw [wval hc_sum_lt, hr.counter_eq, hfb_u64]; omega
    · simp only [rMid, hr.within_eq]
      have hmod_add : (pos + flen) % 64 = pos % 64 := by omega
      exact hmod_add.symm
    · intro hcv; rw [show rMid.cache_valid = false from hcache_false] at hcv; cases hcv
    · intro hcv; rw [show rMid.cache_valid = false from hcache_false] at hcv; cases hcv
  refine ⟨full, rest, full1, split_back, rMid, hdiv, hmul.1, hmul.2.1, hsplit_run, hxm_run,
    hadd64.1, hadd64.2.1, rfl, hpos0, by rw [hfull1_len, hfull_len], hrest_len, by omega, hrMid_valid, ?_⟩
  intro rest' hrl
  obtain ⟨hsb_val, hsb_len⟩ := hsplit_back full1 rest'
    (by simpa [Slice.length, hflen_val] using hfull1_len.trans hfull_len)
    (by simpa [Slice.length, hflen_val] using hrl.trans hrest_len)
  exact ⟨by simpa [Slice.length] using hsb_len, by rw [hsb_val, List.map_append, hfull1_win]⟩

/-- **Full `OutputReader::fill` Correctness Theorem (both `dev` and `release`):**
    For any valid `OutputReader` at position `pos` and any buffer `buf` with
    `pos + buf.len < 2^64`, `r.fill(buf)` succeeds, fills `buf` with the exact
    C2SP BLAKE3 XOF bytes `xofWindow node pos buf.len`, and leaves a valid reader
    at `pos + buf.len`. -/
theorem fill_spec (xof : C_xof host) (r : OutputReader) (node : Blake3.Node) (pos : Nat)
    (hr : ValidReader r node pos) (buf : Slice U8) (hfit : pos + buf.val.length < 2^64) :
    ∃ r' buf', r.fill buf = ok (r', buf') ∧
      ValidReader r' node (pos + buf.val.length) ∧
      buf'.val.length = buf.val.length ∧
      buf'.val.map byte = xofWindow node pos buf.val.length := by
  by_cases hempty : buf.val.length = 0
  · have hb := is_empty_true buf hempty
    refine ⟨r, buf, ?_, by simpa [hempty] using hr, rfl, ?_⟩
    · simp only [OutputReader.fill, hb, bind_ok, ↓reduceIte]
    · cases h : buf.val with
      | nil => rfl
      | cons _ _ => simp [h] at hempty
  · have hne_b := is_empty_false buf hempty
    have hrem := remaining_spec r node pos hr
    have hcast := cast_buf_len_u64 buf
    have hrem_val : (word (2^64 - 1 - pos) : U64).val = 2^64 - 1 - pos :=
      wval (by rw [UScalarTy.U64_numBits_eq]; omega)
    have hle_rem : UScalar.cast .U64 buf.len ≤ (word (2^64 - 1 - pos) : U64) := by
      rw [UScalar.le_equiv, hcast, hrem_val]; omega
    have hroot : ROOT = ok 8#u8 := by rw [ROOT]; rfl
    by_cases hmid : pos % 64 = 0
    · have hne0 : (r.position_within_block != 0#u8) = false := by
        have hz : r.position_within_block = 0#u8 := UScalar.eq_of_val_eq (by rw [hr.within_eq, hmid, lit])
        simp [hz]
      obtain ⟨full, rest, full1, split_back, rMid, hdiv, hmul1, hmul2, hsplit, hxm,
        hadd1, hadd2, hrMid_eq, hpos0, _, hrest_len, hrest_lt, hrMid_v, hback⟩ :=
        fill_aligned_step xof r node pos hr hmid buf hfit
      have hadd := And.intro hadd1 hadd2
      by_cases hre : rest.val.length = 0
      · have hre_b := is_empty_true rest hre
        have hlen_eq : buf.val.length / 64 * 64 = buf.val.length := by omega
        obtain ⟨hbl, hbb⟩ := hback rest rfl
        have hrest_nil : rest.val = [] := List.eq_nil_of_length_eq_zero hre
        have hmul := And.intro hmul1 (And.intro hmul2
          (And.intro (show ((word (buf.val.length / 64) : Usize) = 0#usize || r.position_within_block = 0#u8) = true by simp [hpos0])
            (show (true || rest.len < BLOCK_LEN) = true from rfl)))
        refine ⟨rMid, split_back (full1, rest), ?_, by rwa [hlen_eq] at hrMid_v, hbl, ?_⟩
        · simp only [OutputReader.fill, hne_b, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
            Std.lift, hrem, massert, hle_rem, hne0, hdiv, hmul, hsplit, hroot, hxm,
            hadd, hre_b, ← hrMid_eq]
        · rw [hbb, hrest_nil, List.map_nil, List.append_nil, hlen_eq]
      · have hre_b := is_empty_false rest hre
        have hrest_lt_u : rest.len < BLOCK_LEN := by
          rw [UScalar.lt_equiv, BLOCK_LEN, lit]; simpa [Slice.len] using hrest_lt
        obtain ⟨tail, fob_back, rFinal, hfob, htail_len, hrFinal_v, hfob_back⟩ :=
          fill_one_block_spec xof rMid node (pos + buf.val.length / 64 * 64) hrMid_v rest (by omega) (by omega)
        have htake_eq : min rest.val.length (64 - (pos + buf.val.length / 64 * 64) % 64) = rest.val.length := by omega
        have htail_zero : tail.val.length = 0 := by rw [htail_len, htake_eq, Nat.sub_self]
        have htail_nil : tail.val = [] := List.eq_nil_of_length_eq_zero htail_zero
        have htail_b := is_empty_true tail htail_zero
        obtain ⟨hfb_len, hfb_bytes⟩ := hfob_back tail rfl
        obtain ⟨hbl, hbb⟩ := hback (fob_back tail) hfb_len
        have hpos_end : pos + buf.val.length / 64 * 64 +
            min rest.val.length (64 - (pos + buf.val.length / 64 * 64) % 64) = pos + buf.val.length := by omega
        have hmul := And.intro hmul1 (And.intro hmul2
          (And.intro (show ((word (buf.val.length / 64) : Usize) = 0#usize || r.position_within_block = 0#u8) = true by simp [hpos0])
            (And.intro (show (false || rest.len < BLOCK_LEN) = true by simp [hrest_lt_u]) htail_b)))
        refine ⟨rFinal, split_back (full1, fob_back tail), ?_, by rwa [hpos_end] at hrFinal_v, hbl, ?_⟩
        · simp only [OutputReader.fill, hne_b, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
            Std.lift, hrem, massert, hle_rem, hne0, hdiv, hmul, hsplit, hroot, hxm,
            hadd, hre_b, ← hrMid_eq, hfob]
        · rw [hbb, hfb_bytes, htail_nil, List.map_nil, List.append_nil, htake_eq,
            ← xofWindow_append, show buf.val.length / 64 * 64 + rest.val.length = buf.val.length by omega]
    · have hne0 : (r.position_within_block != 0#u8) = true := by
        have hnz : r.position_within_block ≠ 0#u8 := by
          intro heq; have := congrArg UScalar.val heq; rw [hr.within_eq, lit] at this; exact hmid this
        simp [bne_iff_ne, hnz]
      obtain ⟨buf1, fob_back1, r1, hfob1, hbuf1_len, hr1_v, hfob1_back⟩ :=
        fill_one_block_spec xof r node pos hr buf (by omega) hfit
      by_cases hb1e : buf1.val.length = 0
      · have hb1_b := is_empty_true buf1 hb1e
        have ht1_eq : min buf.val.length (64 - pos % 64) = buf.val.length := by omega
        have hb1_nil : buf1.val = [] := List.eq_nil_of_length_eq_zero hb1e
        obtain ⟨hbl, hbb⟩ := hfob1_back buf1 rfl
        refine ⟨r1, fob_back1 buf1, ?_, by rwa [ht1_eq] at hr1_v, hbl, ?_⟩
        · simp only [OutputReader.fill, hne_b, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
            Std.lift, hrem, massert, hle_rem, hne0, hfob1, hb1_b]
        · rw [hbb, hb1_nil, List.map_nil, List.append_nil, ht1_eq]
      · have hb1_b := is_empty_false buf1 hb1e
        have halign1 : (pos + min buf.val.length (64 - pos % 64)) % 64 = 0 := by omega
        obtain ⟨full, rest, full1, split_back, rMid, hdiv, hmul1, hmul2, hsplit, hxm,
          hadd1, hadd2, hrMid_eq, hpos0, _, hrest_len, hrest_lt, hrMid_v, hback⟩ :=
          fill_aligned_step xof r1 node (pos + min buf.val.length (64 - pos % 64)) hr1_v halign1 buf1 (by omega)
        have hadd := And.intro hadd1 hadd2
        have hcond1 : ((word (buf1.val.length / 64) : Usize) = 0#usize || r1.position_within_block = 0#u8) = true := by
          simp [hpos0]
        have hself2 : (if (word (buf1.val.length / 64) : Usize) = 0#usize then ok r1 else ok r1) = ok r1 :=
          ite_self _
        by_cases hre : rest.val.length = 0
        · have hre_b := is_empty_true rest hre
          have hrest_nil : rest.val = [] := List.eq_nil_of_length_eq_zero hre
          obtain ⟨hbl2, hbb2⟩ := hback rest rfl
          obtain ⟨hbl, hbb⟩ := hfob1_back (split_back (full1, rest)) hbl2
          have hpos_end : pos + min buf.val.length (64 - pos % 64) + buf1.val.length / 64 * 64 = pos + buf.val.length := by omega
          have hmul := And.intro hmul1 (And.intro hmul2
            (And.intro (show (true || rest.len < BLOCK_LEN) = true from rfl) (And.intro hcond1 hself2)))
          refine ⟨rMid, fob_back1 (split_back (full1, rest)), ?_, by rwa [hpos_end] at hrMid_v, hbl, ?_⟩
          · simp only [OutputReader.fill, hne_b, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
              Std.lift, hrem, massert, hle_rem, hne0, hfob1, hb1_b, hdiv, hmul, hsplit,
              hroot, hxm, hadd, hre_b, ← hrMid_eq]
          · rw [hbb, hbb2, hrest_nil, List.map_nil, List.append_nil, ← xofWindow_append,
              show min buf.val.length (64 - pos % 64) + buf1.val.length / 64 * 64 = buf.val.length by omega]
        · have hre_b := is_empty_false rest hre
          have hrest_lt_u : rest.len < BLOCK_LEN := by
            rw [UScalar.lt_equiv, BLOCK_LEN, lit]; simpa [Slice.len] using hrest_lt
          obtain ⟨tail, fob_back2, rFinal, hfob2, htail_len, hrFinal_v, hfob2_back⟩ :=
            fill_one_block_spec xof rMid node (pos + min buf.val.length (64 - pos % 64) + buf1.val.length / 64 * 64)
              hrMid_v rest (by omega) (by omega)
          have htake2_eq : min rest.val.length (64 - (pos + min buf.val.length (64 - pos % 64) + buf1.val.length / 64 * 64) % 64) = rest.val.length := by omega
          have htail_zero : tail.val.length = 0 := by rw [htail_len, htake2_eq, Nat.sub_self]
          have htail_nil : tail.val = [] := List.eq_nil_of_length_eq_zero htail_zero
          have htail_b := is_empty_true tail htail_zero
          obtain ⟨hfb2_len, hfb2_bytes⟩ := hfob2_back tail rfl
          obtain ⟨hbl2, hbb2⟩ := hback (fob_back2 tail) hfb2_len
          obtain ⟨hbl, hbb⟩ := hfob1_back (split_back (full1, fob_back2 tail)) hbl2
          have hpos_end : pos + min buf.val.length (64 - pos % 64) + buf1.val.length / 64 * 64 +
              min rest.val.length (64 - (pos + min buf.val.length (64 - pos % 64) + buf1.val.length / 64 * 64) % 64) =
              pos + buf.val.length := by omega
          have hmul := And.intro hmul1 (And.intro hmul2
            (And.intro (show (false || rest.len < BLOCK_LEN) = true by simp [hrest_lt_u])
              (And.intro hcond1 (And.intro hself2 htail_b))))
          refine ⟨rFinal, fob_back1 (split_back (full1, fob_back2 tail)), ?_,
            by rwa [hpos_end] at hrFinal_v, hbl, ?_⟩
          · simp only [OutputReader.fill, hne_b, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
              Std.lift, hrem, massert, hle_rem, hne0, hfob1, hb1_b, hdiv, hmul, hsplit,
              hroot, hxm, hadd, hre_b, ← hrMid_eq, hfob2]
          · rw [hbb, hbb2, hfb2_bytes, htail_nil, List.map_nil, List.append_nil, htake2_eq,
              ← xofWindow_append, ← xofWindow_append,
              show min buf.val.length (64 - pos % 64) + (buf1.val.length / 64 * 64 + rest.val.length) = buf.val.length by omega]

/-- **Multi-Call Streaming Invariance:** filling `a` then `b` from any position `pos`
    yields the exact same C2SP BLAKE3 XOF bytes and final position as filling `a ++ b`. -/
theorem streaming_split_invariant (xof : C_xof host) (r : OutputReader) (node : Blake3.Node)
    (pos : Nat) (hr : ValidReader r node pos) (a b : Slice U8)
    (hfit : pos + a.val.length + b.val.length < 2^64) :
    ∃ r1 a' r2 b',
      r.fill a = ok (r1, a') ∧
      r1.fill b = ok (r2, b') ∧
      ValidReader r2 node (pos + (a.val.length + b.val.length)) ∧
      a'.val.map byte ++ b'.val.map byte =
        (Blake3.output node (pos + (a.val.length + b.val.length))).data.toList.drop pos := by
  obtain ⟨r1, a', hfa, hr1, _, hab⟩ := fill_spec xof r node pos hr a (by omega)
  obtain ⟨r2, b', hfb, hr2, _, hbb⟩ := fill_spec xof r1 node (pos + a.val.length) hr1 b (by omega)
  refine ⟨r1, a', r2, b', hfa, hfb, by rwa [Nat.add_assoc] at hr2, ?_⟩
  rw [hab, hbb, ← xofWindow_append, xofWindow_eq_c2sp]

end Stream.Xof
