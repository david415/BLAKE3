import State

/-! Verification of `blake3_servil_core::hasher::{push, fill}`:
    - `hasher_push_exact`: exact lazy binary-counter Merkle-tree stack push
      (`stack.merge(k, popcount(counter - initial))` then `stack.push(cv)`).
    - `hasher_fill_empty_noop`: when `chunk.count = 0`, `hasher::fill` is a zero-cost
      no-op returning `(input, chunk, stack)` unchanged.
    - `hasher_fill_partial_no_rollover`: when `0 < chunk.count` and
      `chunk.count + input.len ≤ 1024`, `hasher::fill` updates `chunk` with `input`,
      leaves `stack` unchanged, and returns an empty remainder slice.
    - `hasher_fill_rollover_exact`: when `0 < chunk.count` and
      `chunk.count + input.len > 1024`, `hasher::fill` fills the remaining
      `1024 - chunk.count` bytes into `chunk`, pushes its `Output::chaining_value`
      onto `stack` at target height `popcount(counter - initial)`, rolls `chunk` over
      to `ChunkState::new k.key (counter + 1) k.flags k.platform`, and returns the
      exact remaining slice `input[1024 - chunk.count ..]`. -/
open Aeneas Aeneas.Std Result hasher_api Checked
namespace HasherVerify

/-- Helper: `hasher::ones x` equals `popcount64 x` (always `≤ 64`), identically in `dev`/`release`. -/
theorem hasher_ones_exact [HasherRuntime] (x : U64) :
    ∃ r : Usize, hasher.ones x = ok r ∧ r.val = popcount64 x := by
  have hle : popcount64 x ≤ 64 := popcount64_le x
  let c32 : U32 := UScalar.ofNatCore (popcount64 x) (by rw [UScalarTy.U32_numBits_eq]; omega)
  have hc32_v : c32.val = popcount64 x := by simp [c32, UScalar.ofNatCore_val_eq]
  let r : Usize := UScalar.cast .Usize c32
  have hr_v : r.val = popcount64 x := by
    rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, hc32_v]
    rcases System.Platform.numBits_eq with h | h
    · rw [h]; exact Nat.mod_eq_of_lt (by omega)
    · rw [h]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨r, ?_, hr_v⟩
  simp only [hasher.ones, core.num.U64.count_ones, bind_ok]; rfl

/-- **Theorem (`HasherVerify.hasher_push_exact`):** For any `initial ≤ counter`, `hasher::push`
    merges `stack` down to target `popcount64 (counter - initial)` entries and pushes `cv` onto
    the top (resulting stack length = `popcount64 (counter - initial) + 1` whenever
    `popcount64 (counter - initial) ≤ stack.length`), identically in `dev` and `release`. -/
theorem hasher_push_exact [rt : HasherRuntime] (hc : RuntimeContract rt)
    {H : Type _} (hi : hasher.Hooks H) (k : hasher.Kernels H)
    (stack : hasher.CvStack) (initial counter : U64) (hle : initial.val ≤ counter.val)
    (cv : CvBytes) :
    ∃ (diff : U64) (merged : hasher.CvStack),
      diff.val = counter.val - initial.val ∧
      hasher.push hi k stack initial cv counter = ok (merged ++ [cv]) ∧
      merged.length ≤ max (popcount64 diff) stack.length ∧
      (popcount64 diff ≤ stack.length → (merged ++ [cv]).length = popcount64 diff + 1) := by
  obtain ⟨diff, hdiff_ok, hdiff_v, hdiff_ge⟩ := Checked.succeeds (UScalar.sub_spec
    (x := counter) (y := initial) hle)
  have hdiff_w : Std.lift (Std.U64.wrapping_sub counter initial) = ok diff :=
    congrArg ok (wrapSub _ _ _ hdiff_ge hdiff_v)
  obtain ⟨target, hones_ok, hones_v⟩ := hasher_ones_exact diff
  obtain ⟨merged, hmerge_ok, hmlen_le, hmlen_eq⟩ := hc.cv_stack_merge_exact hi stack k target
  refine ⟨diff, merged, hdiff_v, ?_, by rw [← hones_v]; exact hmlen_le,
          fun h => by rw [List.length_append, List.length_singleton, hmlen_eq (by rw [hones_v]; exact h), hones_v]⟩
  simp only [hasher.push, And.intro hdiff_ok hdiff_w, bind_ok, hones_ok,
             hasher.CvStack.merge, hmerge_ok, hasher.CvStack.push, hc.cv_stack_push_exact]

/-- **Theorem (`HasherVerify.hasher_fill_empty_noop`):** When `chunk` is empty
    (`blocks_compressed = 0 ∧ buf_len = 0`), `hasher::fill` returns `(input, chunk, stack)`
    unchanged without performing any compression or stack mutation. -/
theorem hasher_fill_empty_noop [HasherRuntime]
    {H : Type _} (hi : hasher.Hooks H) (k : hasher.Kernels H)
    (chunk : hasher.ChunkState) (stack : hasher.CvStack) (initial : U64) (input : S U8)
    (hblk : chunk.blocks_compressed.val = 0) (hbuf : chunk.buf_len.val = 0) :
    hasher.fill hi k chunk stack initial input = ok (input, chunk, stack) := by
  obtain ⟨c, hc_ok, hc_v⟩ := chunk_state_count_val chunk (by omega) (by omega)
  have hc0 : c = 0#usize := by apply UScalar.eq_of_val_eq; rw [hc_v, hblk, hbuf, lit]
  subst hc0
  simp only [hasher.fill, hc_ok, bind_ok, ↓reduceIte]

/-- **Theorem (`HasherVerify.hasher_fill_partial_no_rollover`):** When `0 < chunk.count` and
    `chunk.count + input.len ≤ 1024`, `hasher::fill` updates `chunk` with the entire `input`,
    returns an empty remainder slice (`rest.val = []`), and leaves `stack` completely unchanged,
    identically in `dev` and `release`. -/
theorem hasher_fill_partial_no_rollover [HasherRuntime]
    {H : Type _} (hi : hasher.Hooks H) (k : hasher.Kernels H)
    (chunk chunk1 : hasher.ChunkState) (stack : hasher.CvStack) (initial : U64) (input : S U8)
    (hblk : chunk.blocks_compressed.val ≤ 16) (hbuf : chunk.buf_len.val ≤ 64)
    (hpos : 0 < 64 * chunk.blocks_compressed.val + chunk.buf_len.val)
    (hfit : 64 * chunk.blocks_compressed.val + chunk.buf_len.val + input.val.length ≤ 1024)
    (cs : hasher.ChunkState) (back : hasher.ChunkState → hasher.ChunkState)
    (hupd : hasher.ChunkState.update chunk input = ok (cs, back)) (hback : back cs = chunk1) :
    ∃ rest : S U8,
      hasher.fill hi k chunk stack initial input = ok (rest, chunk1, stack) ∧
      rest.val = [] := by
  obtain ⟨c, hc_ok, hc_v⟩ := chunk_state_count_val chunk hblk hbuf
  have hne0 : ¬ (c = 0#usize) := fun h => by have := congrArg UScalar.val h; rw [hc_v, lit] at this; omega
  have h1024_eq : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have h1024 : (CHUNK_LEN).val = 1024 := by rw [h1024_eq, lit]
  obtain ⟨room, hroom_ok, hroom_v, hroom_ge⟩ := Checked.succeeds (UScalar.sub_spec
    (x := CHUNK_LEN) (y := c) (by rw [h1024, hc_v]; omega))
  have hroom_w : Std.Usize.wrapping_sub CHUNK_LEN c = room := wrapSub _ _ _ hroom_ge hroom_v
  have hlen_val : input.len.val = input.val.length := Slice.len_val input
  have htake_eq : core.cmp.impls.OrdUsize.min room input.len = input.len := by
    unfold core.cmp.impls.OrdUsize.min
    by_cases hlt : input.len < room
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]; apply UScalar.eq_of_val_eq
      have hge : ¬ (input.len.val < room.val) := fun h => hlt ((UScalar.lt_equiv ..).mpr h)
      rw [hroom_v, h1024, hc_v, hlen_val] at hge ⊢; omega
  obtain ⟨s, hs_ok, hs_val, _⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := input.len } input
      (by change input.len.val ≤ input.val.length; rw [hlen_val]))
  have hs_eq : s = input := by
    apply Slice.ext; rw [hs_val, List.slice, List.drop_zero]; change input.val.take input.len.val = _
    rw [hlen_val]; exact List.take_of_length_le (Nat.le_refl _)
  rw [hs_eq] at hs_ok
  obtain ⟨rest, hr_ok, hr_val, _⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := input.len } input
      (by change input.len.val ≤ input.val.length; rw [hlen_val]))
  have hrest_nil : rest.val = [] := by
    rw [hr_val]; change input.val.drop input.len.val = _
    rw [hlen_val]; exact List.drop_of_length_le (Nat.le_refl _)
  have hrest_empty : core.slice.Slice.is_empty rest = ok true := by
    simp [core.slice.Slice.is_empty, hrest_nil]
  refine ⟨rest, ?_, hrest_nil⟩
  simp only [hasher.fill, hc_ok, bind_ok, hne0, ↓reduceIte, And.intro hroom_ok hroom_w,
             Std.lift, htake_eq, core.slice.index.Slice.index, hs_ok, hupd, uncurry_apply_pair,
             hback, hr_ok, hrest_empty]

/-- **Theorem (`HasherVerify.hasher_fill_rollover_exact`):** When `0 < chunk.count` and
    `chunk.count + input.len > 1024` (with `initial ≤ counter < 2^64 - 1`), `hasher::fill`
    updates `chunk` with the exact `1024 - chunk.count` bytes needed to finish the chunk,
    computes its `Output::chaining_value`, pushes it onto `stack` at target
    `popcount64 (counter - initial)`, rolls `chunk` over to
    `ChunkState::new k.key (counter + 1) k.flags k.platform`, and returns the exact tail
    `input.drop (1024 - chunk.count)`, identically in `dev` and `release`. -/
theorem hasher_fill_rollover_exact [rt : HasherRuntime] (hc : RuntimeContract rt)
    {H : Type _} (hi : hasher.Hooks H) (k : hasher.Kernels H)
    (chunk chunk1 : hasher.ChunkState) (stack : hasher.CvStack) (initial : U64) (input : S U8)
    (hblk : chunk.blocks_compressed.val ≤ 16) (hbuf : chunk.buf_len.val ≤ 64)
    (hpos : 0 < 64 * chunk.blocks_compressed.val + chunk.buf_len.val)
    (hgt : 1024 < 64 * chunk.blocks_compressed.val + chunk.buf_len.val + input.val.length)
    (hle_chunk : 64 * chunk.blocks_compressed.val + chunk.buf_len.val ≤ 1024)
    (hinit : initial.val ≤ chunk1.chunk_counter.val)
    (hctr_lt : chunk1.chunk_counter.val + 1 < 2 ^ 64)
    (out1 : hasher.Output) (cv1 : CvBytes)
    (hupd : ∀ s : S U8, s.val = input.val.take (1024 - (64 * chunk.blocks_compressed.val + chunk.buf_len.val)) →
      ∃ cs back, hasher.ChunkState.update chunk s = ok (cs, back) ∧ back cs = chunk1)
    (hout : hasher.ChunkState.output chunk1 = ok out1)
    (hcv : hasher.Output.chaining_value out1 = ok cv1) :
    ∃ (rest : S U8) (diff nextCtr : U64) (merged : hasher.CvStack) (chunk2 : hasher.ChunkState),
      diff.val = chunk1.chunk_counter.val - initial.val ∧
      nextCtr.val = chunk1.chunk_counter.val + 1 ∧
      rest.val = input.val.drop (1024 - (64 * chunk.blocks_compressed.val + chunk.buf_len.val)) ∧
      hasher.ChunkState.new k.key nextCtr k.flags k.platform = ok chunk2 ∧
      hasher.fill hi k chunk stack initial input = ok (rest, chunk2, merged ++ [cv1]) ∧
      (popcount64 diff ≤ stack.length → (merged ++ [cv1]).length = popcount64 diff + 1) := by
  obtain ⟨c, hc_ok, hc_v⟩ := chunk_state_count_val chunk hblk hbuf
  have hne0 : ¬ (c = 0#usize) := fun h => by have := congrArg UScalar.val h; rw [hc_v, lit] at this; omega
  have h1024_eq : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have h1024 : (CHUNK_LEN).val = 1024 := by rw [h1024_eq, lit]
  obtain ⟨room, hroom_ok, hroom_v, hroom_ge⟩ := Checked.succeeds (UScalar.sub_spec
    (x := CHUNK_LEN) (y := c) (by rw [h1024, hc_v]; omega))
  have hroom_w : Std.Usize.wrapping_sub CHUNK_LEN c = room := wrapSub _ _ _ hroom_ge hroom_v
  have hlen_val : input.len.val = input.val.length := Slice.len_val input
  have htake_eq : core.cmp.impls.OrdUsize.min room input.len = room := by
    unfold core.cmp.impls.OrdUsize.min
    have hnlt : ¬ (input.len < room) := fun h => by
      have := (UScalar.lt_equiv ..).mp h; rw [hroom_v, h1024, hc_v, hlen_val] at this; omega
    rw [ite_eq_right hnlt]
  obtain ⟨s, hs_ok, hs_val, _⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := room } input
      (by change room.val ≤ input.val.length; rw [hroom_v, h1024, hc_v]; omega))
  have hs_take : s.val = input.val.take (1024 - (64 * chunk.blocks_compressed.val + chunk.buf_len.val)) := by
    rw [hs_val, List.slice, List.drop_zero]; change input.val.take room.val = _; rw [hroom_v, h1024, hc_v]
  obtain ⟨cs, back, hupd_ok, hback⟩ := hupd s hs_take
  obtain ⟨rest, hr_ok, hr_val, _⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := room } input
      (by change room.val ≤ input.val.length; rw [hroom_v, h1024, hc_v]; omega))
  have hrest_drop : rest.val = input.val.drop (1024 - (64 * chunk.blocks_compressed.val + chunk.buf_len.val)) := by
    rw [hr_val]; change input.val.drop room.val = _; rw [hroom_v, h1024, hc_v]
  have hrest_nonempty : core.slice.Slice.is_empty rest = ok false := by
    have hpos_r : rest.val.length ≠ 0 := by rw [hrest_drop, List.length_drop]; omega
    simp [core.slice.Slice.is_empty, hpos_r]
  obtain ⟨diff, merged, hdiff_v, hpush_ok, _, hmlen_eq⟩ :=
    hasher_push_exact hc hi k stack initial chunk1.chunk_counter hinit cv1
  obtain ⟨nextCtr, hnc_ok, hnc_v⟩ := Checked.succeeds (UScalar.add_spec
    (x := chunk1.chunk_counter) (y := 1#u64)
    (by rw [lit, UScalar.max, UScalarTy.U64_numBits_eq]; omega))
  have hnc_w : Std.U64.wrapping_add chunk1.chunk_counter 1#u64 = nextCtr := wrapAdd _ _ _ hnc_v
  rw [lit] at hnc_v
  let chunk2 : hasher.ChunkState :=
    { buf := Std.Array.repeat 64#usize 0#u8, cv := k.key, chunk_counter := nextCtr,
      buf_len := 0#u8, blocks_compressed := 0#u8, flags := k.flags, platform := k.platform }
  have hnew_ok : hasher.ChunkState.new k.key nextCtr k.flags k.platform = ok chunk2 := rfl
  refine ⟨rest, diff, nextCtr, merged, chunk2, hdiff_v, hnc_v, hrest_drop, hnew_ok, ?_, hmlen_eq⟩
  simp only [hasher.fill, hc_ok, bind_ok, hne0, ↓reduceIte, And.intro hroom_ok hroom_w,
             Std.lift, htake_eq, core.slice.index.Slice.index, hs_ok, hupd_ok, uncurry_apply_pair,
             hback, hr_ok, hrest_nonempty, Bool.false_eq_true, hasher.ChunkState.impl.chunk_counter,
             hout, hcv, hpush_ok, And.intro hnc_ok hnc_w, hasher.Kernels.new_chunk, hnew_ok]

end HasherVerify
