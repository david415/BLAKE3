import Kernel

/-! Streaming single-chunk proof (`Platform::compress_blocks`, `ChunkState::{new,
    count, start_flag, fill_buf, update, output}`, `Output::{chaining_value,
    root_bytes, root_hash}`) against C2SP `Blake3.chunkNode` and `Blake3.blake3`.

    Uses ONLY `C1` (zero new assembly hypotheses on x86-64; the Zen-5 `<= 32` B
    path is proved directly via `X86Scalar.compress_eq`). -/
open Aeneas Aeneas.Std Result ControlFlow actual_api Checked
namespace Stream.Chunk
open OneBlock

/-- Recursive definition of compressing `count` consecutive 64-byte blocks starting
    at block index `start` (byte offset `64 * start`) inside `acc`, setting
    `CHUNK_START` iff block index `== 0`. -/
def chainBlocks (h : Vector Blake3.Word 8) (mode : Blake3.Word) (acc : List U8)
    (t : Nat) : Nat → Nat → Vector Blake3.Word 8
  | _, 0 => h
  | start, count + 1 =>
    let blk := (acc.drop (64 * start)).take 64
    let fl := mode ||| (if start = 0 then Blake3.CHUNK_START else 0)
    let h' := Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE (bytes blk) 0 16)
      t.toUInt64 64 fl)
    chainBlocks h' mode acc t (start + 1) count

theorem chainBlocks_add (h : Vector Blake3.Word 8) (mode : Blake3.Word) (acc : List U8)
    (t start a b : Nat) :
    chainBlocks h mode acc t start (a + b) =
      chainBlocks (chainBlocks h mode acc t start a) mode acc t (start + a) b := by
  induction a generalizing h start with
  | zero => simp [chainBlocks]
  | succ a ih =>
    rw [Nat.succ_add, chainBlocks, chainBlocks, ih, show start + 1 + a = start + (a + 1) by omega]

/-- Appending bytes after `64 * (start + count)` does not change `chainBlocks`. -/
theorem chainBlocks_append_right (h : Vector Blake3.Word 8) (mode : Blake3.Word)
    (acc extra : List U8) (t start count : Nat) (hlen : 64 * (start + count) ≤ acc.length) :
    chainBlocks h mode (acc ++ extra) t start count = chainBlocks h mode acc t start count := by
  induction count generalizing h start with
  | zero => rfl
  | succ count ih =>
    have hslice : ((acc ++ extra).drop (64 * start)).take 64 = (acc.drop (64 * start)).take 64 := by
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    simp only [chainBlocks, hslice]
    exact ih _ (start + 1) (by omega)

/-- `wordsLE (bytes ((xs.drop off).take 64)) 0 16 = wordsLE (bytes xs) off 16`. -/
theorem wordsLE_drop_take64 (xs : List U8) (off : Nat) :
    Blake3.wordsLE (bytes ((xs.drop off).take 64)) 0 16 = Blake3.wordsLE (bytes xs) off 16 := by
  have hget (i : Nat) (hi : i < 64) :
      (bytes ((xs.drop off).take 64)).get! i = (bytes xs).get! (off + i) := by
    rw [OneBlock.get, OneBlock.get, List.map_take, List.map_drop,
      List.getElem?_take_of_lt hi, List.getElem?_drop]
  apply Vector.ext
  intro j hj
  simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
  have h0 := hget (4 * j + 0) (by omega)
  have h1 := hget (4 * j + 1) (by omega)
  have h2 := hget (4 * j + 2) (by omega)
  have h3 := hget (4 * j + 3) (by omega)
  simp only [← Nat.add_assoc] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

private theorem bytes_size (xs : List U8) : (bytes xs).size = xs.length := by
  simp [bytes, ByteArray.size]

/-- `chainBlocks` matches the imperative `for j in [0:blocks - 1]` loop inside C2SP `Blake3.chunkNode`. -/
theorem chunkNode_eq_chain (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (acc : List U8) (index : Nat) :
    let blocks := Blake3.blockCount acc.length
    let last := blocks - 1
    Blake3.chunkNode key mode (bytes acc) index =
      { h := chainBlocks key mode acc index 0 last
        m := Blake3.wordsLE (bytes (acc.drop (64 * last))) 0 16
        t := index.toUInt64
        len := (acc.length - 64 * last).toUInt32
        flags := mode ||| (if last = 0 then Blake3.CHUNK_START else 0) ||| Blake3.CHUNK_END } := by
  intro blocks last
  have hblocks_pos : 1 ≤ blocks := Nat.le_max_left _ _
  have hsz : (bytes acc).size = acc.length := bytes_size acc
  have hloop (start k : Nat) (hk : start + k ≤ last) (h0 : Vector Blake3.Word 8) :
      (List.range' start k).foldl
        (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h
          (Blake3.wordsLE (bytes acc) (64 * j) 16) index.toUInt64 64
          (mode ||| (if j = 0 then Blake3.CHUNK_START else 0) |||
            (if j + 1 = blocks then Blake3.CHUNK_END else 0))))
        h0 = chainBlocks h0 mode acc index start k := by
    induction k generalizing start h0 with
    | zero => rfl
    | succ k ih =>
      have hne : ¬ (start + 1 = blocks) := by omega
      rw [List.range'_succ, List.foldl_cons, chainBlocks, ih (start + 1) (by omega)]
      simp only [hne, ↓reduceIte, UInt32.or_zero]
      rw [wordsLE_drop_take64]
  have hlast_m : Blake3.wordsLE (bytes acc) (64 * last) 16 =
      Blake3.wordsLE (bytes (acc.drop (64 * last))) 0 16 := by
    have hget (i : Nat) :
        (bytes acc).get! (64 * last + i) = (bytes (acc.drop (64 * last))).get! i := by
      rw [OneBlock.get, OneBlock.get, List.map_drop, List.getElem?_drop]
    apply Vector.ext; intro j _
    simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
    have h0 := hget (4 * j + 0)
    have h1 := hget (4 * j + 1)
    have h2 := hget (4 * j + 2)
    have h3 := hget (4 * j + 3)
    simp only [← Nat.add_assoc] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  have hlast_eq : last + 1 = blocks := by omega
  unfold Blake3.chunkNode
  simp only [hsz, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
  change Blake3.Node.mk _ (Blake3.wordsLE (bytes acc) (64 * last) 16) index.toUInt64
    (acc.length - 64 * last).toUInt32
    (mode ||| (if last = 0 then Blake3.CHUNK_START else 0) |||
      (if last + 1 = blocks then Blake3.CHUNK_END else 0)) = _
  rw [hloop 0 last (by omega) key, hlast_m, ite_eq_left hlast_eq]

/-- Structural invariant of `ChunkState` holding streamed bytes `acc` (`acc.length ≤ 1024`). -/
structure ChunkInv (cs : hasher.ChunkState) (key : CV) (counter : U64) (flags : U8)
    (p : platform.Platform) (acc : List U8) : Prop where
  len_le : acc.length ≤ 1024
  counter_eq : cs.chunk_counter = counter
  flags_eq : cs.flags = flags
  platform_eq : cs.platform = p
  blocks_eq : cs.blocks_compressed.val = (acc.length - 1) / 64
  buf_len_eq : cs.buf_len.val = acc.length - 64 * cs.blocks_compressed.val
  buf_eq : cs.buf.val = acc.drop (64 * cs.blocks_compressed.val) ++ List.replicate (64 - cs.buf_len.val) 0#u8
  cv_eq : words cs.cv = chainBlocks (words key) flags.val.toUInt32 acc counter.val 0 cs.blocks_compressed.val

private theorem buf_len_le64 (cs : hasher.ChunkState) (key : CV) (counter : U64) (flags : U8)
    (p : platform.Platform) (acc : List U8) (h : ChunkInv cs key counter flags p acc) :
    cs.buf_len.val ≤ 64 ∧ cs.blocks_compressed.val ≤ 15 ∧
    64 * cs.blocks_compressed.val + cs.buf_len.val = acc.length ∧
    (acc.length > 0 → 0 < cs.buf_len.val) ∧
    (cs.buf_len.val = 0 → acc = [] ∧ cs.blocks_compressed.val = 0) := by
  have h1 := h.len_le
  have h2 := h.blocks_eq
  have h3 := h.buf_len_eq
  refine ⟨by omega, by omega, by omega, by omega, fun hz => ?_⟩
  have hlen0 : acc.length = 0 := by omega
  exact ⟨List.eq_nil_of_length_eq_zero hlen0, by omega⟩

theorem new_spec (key : CV) (counter : U64) (flags : U8) (p : platform.Platform) :
    ∃ cs, hasher.ChunkState.new key counter flags p = ok cs ∧
      ChunkInv cs key counter flags p [] := by
  refine ⟨_, rfl, ⟨by decide, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩⟩
  simp [Std.Array.repeat]

theorem count_spec (cs : hasher.ChunkState) (key : CV) (counter : U64) (flags : U8)
    (p : platform.Platform) (acc : List U8) (h : ChunkInv cs key counter flags p acc) :
    cs.count = ok (word acc.length) := by
  obtain ⟨hb, hbc, hsum, _, _⟩ := buf_len_le64 cs key counter flags p acc h
  have hc1 : (UScalar.cast .Usize cs.blocks_compressed).val = cs.blocks_compressed.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]
  have hc2 : (UScalar.cast .Usize cs.buf_len).val = cs.buf_len.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]
  have hmul := mul_usize BLOCK_LEN (UScalar.cast .Usize cs.blocks_compressed)
    (small_usize (by rw [BLOCK_LEN, lit, hc1]; omega))
  have hm_val : (word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize cs.blocks_compressed).val) : Usize).val =
      64 * cs.blocks_compressed.val := by
    rw [wval (small_usize (by rw [BLOCK_LEN, lit, hc1]; omega)), BLOCK_LEN, lit, hc1]
  have hadd := add_usize (word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize cs.blocks_compressed).val))
    (UScalar.cast .Usize cs.buf_len) (small_usize (by rw [hm_val, hc2]; omega))
  have heq : (word ((word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize cs.blocks_compressed).val) : Usize).val +
      (UScalar.cast .Usize cs.buf_len).val) : Usize) = word acc.length := by
    apply UScalar.eq_of_val_eq
    rw [wval (small_usize (by rw [hm_val, hc2]; omega)), hm_val, hc2, hsum,
      wval (small_usize (by have := h.len_le; omega))]
  simp only [hasher.ChunkState.count, Std.lift, bind_ok, hmul, hadd, heq]

theorem start_flag_spec (cs : hasher.ChunkState) :
    cs.start_flag = ok (if cs.blocks_compressed.val = 0 then 1#u8 else 0#u8) := by
  have hcs : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  unfold hasher.ChunkState.start_flag
  by_cases h0 : cs.blocks_compressed.val = 0
  · have : cs.blocks_compressed = 0#u8 := UScalar.eq_of_val_eq h0
    simp [this, hcs]
  · have : ¬ (cs.blocks_compressed = 0#u8) := fun heq => h0 (congrArg UScalar.val heq)
    simp [this, h0]

private theorem is_empty_true (s : Slice U8) (h : s.val.length = 0) :
    core.slice.Slice.is_empty s = ok true := by
  have hl : s.val = [] := List.eq_nil_of_length_eq_zero h
  simp [core.slice.Slice.is_empty, hl]

private theorem is_empty_false (s : Slice U8) (h : s.val.length ≠ 0) :
    core.slice.Slice.is_empty s = ok false := by
  have hl : s.val ≠ [] := fun heq => h (by simp [heq])
  simp [core.slice.Slice.is_empty, hl]

/-- `ChunkState::fill_buf` copies `take = min(64 - buf_len, input.len)` bytes into
    `buf[buf_len..buf_len + take]`, preserving prefix and trailing zero padding. -/
theorem fill_buf_spec (cs : hasher.ChunkState) (input : Slice U8)
    (hlen : cs.buf_len.val ≤ 64)
    (hpad : cs.buf.val = cs.buf.val.take cs.buf_len.val ++ List.replicate (64 - cs.buf_len.val) 0#u8) :
    let take := min (64 - cs.buf_len.val) input.val.length
    ∃ cs', cs.fill_buf input = ok (word take, cs') ∧
      cs' = { cs with buf := cs'.buf, buf_len := word (cs.buf_len.val + take) } ∧
      cs'.buf_len.val = cs.buf_len.val + take ∧
      cs'.buf.val = cs.buf.val.take cs.buf_len.val ++ input.val.take take ++
        List.replicate (64 - (cs.buf_len.val + take)) 0#u8 := by
  intro take
  have hstart : (UScalar.cast .Usize cs.buf_len).val = cs.buf_len.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]
  have hsub := sub_usize BLOCK_LEN (UScalar.cast .Usize cs.buf_len) (by rw [BLOCK_LEN, lit, hstart]; omega)
  have hwant_val : (word ((BLOCK_LEN : Usize).val - (UScalar.cast .Usize cs.buf_len).val) : Usize).val =
      64 - cs.buf_len.val := by
    rw [wval (small_usize (by rw [BLOCK_LEN, lit, hstart]; omega)), BLOCK_LEN, lit, hstart]
  have htake_val : (word take : Usize).val = take := wval (small_usize (by omega))
  have hmin : core.cmp.impls.OrdUsize.min
      (word ((BLOCK_LEN : Usize).val - (UScalar.cast .Usize cs.buf_len).val)) input.len = word take := by
    unfold core.cmp.impls.OrdUsize.min
    apply UScalar.eq_of_val_eq
    rw [htake_val]
    by_cases h : input.len < word ((BLOCK_LEN : Usize).val - (UScalar.cast .Usize cs.buf_len).val)
    · rw [ite_eq_left h]
      have hlt : input.val.length < 64 - cs.buf_len.val := by
        have := (UScalar.lt_equiv _ _).mp h
        rw [hwant_val] at this; simpa [Slice.len] using this
      rw [show input.len.val = input.val.length by simp [Slice.len]]
      exact (Nat.min_eq_right (Nat.le_of_lt hlt)).symm
    · rw [ite_eq_right h]
      have hle : 64 - cs.buf_len.val ≤ input.val.length := by
        have : ¬ (input.val.length < 64 - cs.buf_len.val) := by
          intro hlt; apply h; rw [UScalar.lt_equiv, hwant_val]; simpa [Slice.len] using hlt
        omega
      rw [hwant_val]
      exact (Nat.min_eq_left hle).symm
  have hadd_u := add_usize (UScalar.cast .Usize cs.buf_len) (word take) (small_usize (by rw [hstart, htake_val]; omega))
  have hi2_val : (word ((UScalar.cast .Usize cs.buf_len).val + (word take : Usize).val) : Usize).val =
      cs.buf_len.val + take := by
    rw [wval (small_usize (by rw [hstart, htake_val]; omega)), hstart, htake_val]
  obtain ⟨s, idx_back, hidx_run, hs_len, hidx_back⟩ :=
    array_range_mut_spec cs.buf (UScalar.cast .Usize cs.buf_len)
      (word ((UScalar.cast .Usize cs.buf_len).val + (word take : Usize).val))
      (by rw [hi2_val, hstart]; omega) (by rw [hi2_val, lit]; omega)
  obtain ⟨s1, hs1_run, hs1_val, hs1_len⟩ :=
    slice_take_spec input (word take) (by rw [htake_val]; exact Nat.min_le_right _ _)
  rw [htake_val] at hs1_len
  have hcp := copy s s1 (by rw [hs_len, hi2_val, hstart, hs1_len]; omega)
  have hconv := u8_from_usize (word take) (by rw [htake_val]; omega)
  have htake_u8 : (word take : U8).val = take := wval (by rw [UScalarTy.U8_numBits_eq]; omega)
  have hadd8 := add_u8 cs.buf_len (word take)
    (by rw [UScalarTy.U8_numBits_eq, htake_u8]; omega)
  have hbl_eq : (word (cs.buf_len.val + (word take : U8).val) : U8) = word (cs.buf_len.val + take) := by
    rw [htake_u8]
  refine ⟨{ cs with buf := idx_back s1, buf_len := word (cs.buf_len.val + take) }, ?_, rfl,
    wval (by rw [UScalarTy.U8_numBits_eq]; omega), ?_⟩
  · rw [htake_val] at hidx_run
    simp only [hasher.ChunkState.fill_buf, Std.lift, bind_ok, uncurry_apply_pair, hsub, hmin,
      hadd_u, hidx_run, hs1_run, hcp, hconv, htake_val, core.result.Result.expect, hadd8, hbl_eq]
  · rw [hidx_back s1, List.setSlice!, hstart, hs1_val, htake_val, List.length_take, cs.buf.property, lit]
    have hdrop_rep : cs.buf.val.drop (cs.buf_len.val + take) = List.replicate (64 - (cs.buf_len.val + take)) 0#u8 := by
      conv => lhs; rw [hpad]
      have hlen_t : (cs.buf.val.take cs.buf_len.val).length = cs.buf_len.val := by
        rw [List.length_take, cs.buf.property, lit]; omega
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlen_t]; omega), List.nil_append,
        hlen_t, show cs.buf_len.val + take - cs.buf_len.val = take by omega, List.drop_replicate]
      congr 1; omega
    have hmin_eq : min (min take input.val.length) (64 - cs.buf_len.val) = take := by omega
    rw [hmin_eq, List.take_take, Nat.min_self, hdrop_rep, List.append_assoc]

private theorem toChunksExact_64 (xs : List U8) (count : Nat) (h : xs.length = 64 * count) :
    (List.toChunksExact 64 (by decide) xs).1 =
      (List.range count).map fun j => (xs.drop (64 * j)).take 64 := by
  induction count generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero h
    subst hnil
    unfold List.toChunksExact
    simp
  | succ count ih =>
    have hnlt : ¬ xs.length < 64 := by omega
    unfold List.toChunksExact
    rw [dite_eq_right hnlt]
    have hdrop_len : (xs.drop 64).length = 64 * count := by rw [List.length_drop]; omega
    simp only [ih (xs.drop 64) hdrop_len, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.mul_zero, List.drop_zero]
    apply congrArg (List.cons (xs.take 64))
    apply List.map_congr_left
    intro j _
    simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]

private theorem u8_or_zero (x : U8) : (x ||| 0#u8) = x := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or, lit, Nat.or_zero]

private theorem conv_block_len_u8 :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN = ok (.Ok 64#u8) := by
  have h := u8_from_usize BLOCK_LEN (by rw [BLOCK_LEN]; decide)
  have heq : (word (BLOCK_LEN : Usize).val : U8) = 64#u8 := by
    apply UScalar.eq_of_val_eq
    have hv : (BLOCK_LEN : Usize).val = 64 := by rw [BLOCK_LEN]; decide
    have hlt : (BLOCK_LEN : Usize).val < 2 ^ UScalarTy.U8.numBits := by rw [UScalarTy.U8_numBits_eq, hv]; decide
    rw [wval hlt, hv]; rfl
  rwa [heq] at h

variable [host : Runtime]

private theorem compress_blocks_loop_spec (native : C1 host) (p : platform.Platform)
    (counter : U64) (flags : U8) (blocks : List (Slice U8)) (rem : Slice U8)
    (acc : List U8) (start : Nat) (cv : CV) (bflags : U8)
    (hstart_fl : bflags = flags ||| (if start = 0 then 1#u8 else 0#u8))
    (hblocks : blocks.map Slice.val = (List.range blocks.length).map fun j => (acc.drop (64 * (start + j))).take 64)
    (hblen : ∀ b ∈ blocks, b.val.length = 64) :
    ∃ cv', platform.Platform.compress_blocks_loop ⟨blocks, rem⟩ p cv counter flags bflags = ok cv' ∧
      words cv' = chainBlocks (words cv) flags.val.toUInt32 acc counter.val start blocks.length := by
  induction blocks generalizing start cv bflags with
  | nil =>
    refine ⟨cv, ?_, rfl⟩
    unfold platform.Platform.compress_blocks_loop
    rw [loop.eq_1]
    simp [platform.Platform.compress_blocks_loop.body, core.slice.iter.IteratorChunksExact.next]
  | cons hd tl ih =>
    have hhd_len : hd.val.length = 64 := hblen hd (by simp)
    have hhd_val : hd.val = (acc.drop (64 * start)).take 64 := by
      have hhead := congrArg List.head? hblocks
      simp only [List.map_cons, List.head?_cons, List.length_cons, List.range_succ_eq_map,
        List.map_map, Nat.add_zero, Option.some.injEq] at hhead
      exact hhead
    let blkArr : Block := .from hd.val (by rw [hhd_len]; rfl)
    have htry : core.array.TryFromSharedArraySlice.try_from 64#usize hd = ok (.Ok blkArr) := by
      have hl : hd.len = 64#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hhd_len])
      simp only [core.array.TryFromSharedArraySlice.try_from, hl]
      rfl
    have hcall := compress_raw_ok native p cv blkArr 64#u8 counter bflags (by decide) (fun h => absurd h (by decide))
    let cv1 := compressed cv blkArr counter 64 bflags.val
    have htl_map : tl.map Slice.val = (List.range tl.length).map fun j => (acc.drop (64 * (start + 1 + j))).take 64 := by
      have htail := congrArg List.tail hblocks
      simp only [List.map_cons, List.tail_cons, List.length_cons, List.range_succ_eq_map,
        List.map_map] at htail
      rw [htail]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      rw [show start + (j + 1) = start + 1 + j by omega]
    have hflags_next : flags = flags ||| (if start + 1 = 0 then 1#u8 else 0#u8) := by
      simp
    obtain ⟨cv', hrun, hpost⟩ := ih (start + 1) cv1 flags hflags_next htl_map
      (fun b hb => hblen b (by simp [hb]))
    refine ⟨cv', ?_, ?_⟩
    · unfold platform.Platform.compress_blocks_loop
      rw [loop.eq_1]
      have hstep :
          platform.Platform.compress_blocks_loop.body p counter flags ⟨hd :: tl, rem⟩ cv bflags =
            ok (cont (⟨tl, rem⟩, cv1, flags)) := by
        simp only [platform.Platform.compress_blocks_loop.body, core.slice.iter.IteratorChunksExact.next,
          bind_ok, uncurry_apply_pair, htry, core.result.Result.unwrap, conv_block_len_u8, hcall,
          lit, cv1]
      dsimp only
      rw [hstep, bind_ok]
      exact hrun
    · rw [hpost]
      have hcv1 : words cv1 = Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv)
          (Blake3.wordsLE (bytes ((acc.drop (64 * start)).take 64)) 0 16)
          counter.val.toUInt64 64 (flags.val.toUInt32 ||| (if start = 0 then Blake3.CHUNK_START else 0))) := by
        simp only [cv1, compressed, words_rust, blkArr, Std.Array.from_val, hhd_val, hstart_fl,
          u8_or_toUInt32]
        by_cases hs : start = 0 <;> simp [hs, Blake3.CHUNK_START]
      simp only [List.length_cons, chainBlocks, ← hcv1]

/-- **`Platform::compress_blocks` Correctness Theorem (under `C1` only, both `dev` and `release`):**
    Compresses `count` consecutive 64-byte blocks (`1 ≤ count ≤ 16`) from `input` with
    `flags | flags_start` on block 0 and `flags` on blocks `1..count`. -/
theorem compress_blocks_spec (native : C1 host) (p : platform.Platform) (cv : CV)
    (input : Slice U8) (count : Usize) (counter : U64) (flags : U8)
    (acc : List U8) (start : Nat)
    (hcnt_lo : 1 ≤ count.val) (hcnt_hi : count.val ≤ 16)
    (hilen : 64 * count.val ≤ input.val.length)
    (hmatch : input.val.take (64 * count.val) = (acc.drop (64 * start)).take (64 * count.val)) :
    let flags_start : U8 := if start = 0 then 1#u8 else 0#u8
    ∃ cv', p.compress_blocks cv input count counter flags flags_start = ok cv' ∧
      words cv' = chainBlocks (words cv) flags.val.toUInt32 acc counter.val start count.val := by
  intro flags_start
  have hri : core.ops.range.RangeInclusive.new 1#usize 16#usize = ok ⟨1#usize, 16#usize, false⟩ := rfl
  have hcontains : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ⟨1#usize, 16#usize, false⟩ count = ok true := by
    simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le, hcnt_lo, hcnt_hi]
  have hmul := mul_usize count BLOCK_LEN (small_usize (by rw [BLOCK_LEN, lit]; omega))
  have hm_val : (word (count.val * (BLOCK_LEN : Usize).val) : Usize).val = 64 * count.val := by
    rw [wval (small_usize (by rw [BLOCK_LEN, lit]; omega)), BLOCK_LEN, lit, Nat.mul_comm]
  have hge : input.len ≥ word (count.val * (BLOCK_LEN : Usize).val) :=
    (UScalar.le_equiv _ _).mpr (by rw [hm_val]; simpa [Slice.len] using hilen)
  obtain ⟨s, hs_run, hs_val, hs_len⟩ :=
    slice_take_spec input (word (count.val * (BLOCK_LEN : Usize).val)) (by rw [hm_val]; exact hilen)
  rw [hm_val] at hs_len
  have hce_pos : (BLOCK_LEN : Usize).val > 0 := by rw [BLOCK_LEN, lit]; decide
  have hbl_le_max : (BLOCK_LEN : Usize).val ≤ Usize.max := by scalar_tac
  let ceRes := List.toChunksExact (BLOCK_LEN : Usize).val hce_pos s.val
  let chunks : List (Slice U8) := ceRes.1.attach.map fun ⟨c, hc⟩ =>
    .from c (le_trans (List.toChunksExact_chunk_length hce_pos s.val c hc) hbl_le_max)
  let remSlice : Slice U8 := .from ceRes.2
    (le_trans (List.toChunksExact_remainder_length hce_pos s.val) s.property)
  have hce : core.slice.Slice.chunks_exact s BLOCK_LEN = ok { chunks, remainder := remSlice } := by
    unfold core.slice.Slice.chunks_exact
    rw [dite_eq_left hce_pos]
  have hce_eq : ceRes.1 = (List.toChunksExact 64 (by decide) s.val).1 := by
    have hb64 : (BLOCK_LEN : Usize).val = 64 := by rw [BLOCK_LEN, lit]
    simp only [ceRes, hb64]
  have hchunks_map : chunks.map Slice.val = (List.toChunksExact 64 (by decide) s.val).1 := by
    rw [← hce_eq]
    simp [chunks, List.map_attach_eq_pmap, List.map_pmap]
  have hchunks_len : chunks.length = count.val := by
    rw [← List.length_map (f := Slice.val), hchunks_map, toChunksExact_64 s.val count.val hs_len,
      List.length_map, List.length_range]
  have hchunks_eq : chunks.map Slice.val = (List.range chunks.length).map fun j => (acc.drop (64 * (start + j))).take 64 := by
    rw [hchunks_map, hchunks_len, toChunksExact_64 s.val count.val hs_len]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [hs_val, hm_val, hmatch, List.drop_take, List.take_take, List.drop_drop,
      Nat.min_eq_left (by omega), show 64 * start + 64 * j = 64 * (start + j) by omega]
  have hchunks_64 : ∀ b ∈ chunks, b.val.length = 64 := by
    intro b hb
    have hmem : b.val ∈ chunks.map Slice.val := List.mem_map_of_mem hb
    rw [hchunks_map, toChunksExact_64 s.val count.val hs_len, List.mem_map] at hmem
    obtain ⟨j, hj, hbj⟩ := hmem
    rw [List.mem_range] at hj
    rw [← hbj, List.length_take, List.length_drop, hs_len]; omega
  obtain ⟨cv', hloop, hpost⟩ := compress_blocks_loop_spec native p counter flags chunks _ acc start cv
    (flags ||| flags_start) rfl hchunks_eq hchunks_64
  refine ⟨cv', ?_, by rwa [hchunks_len] at hpost⟩
  simp only [platform.Platform.compress_blocks, trace.counted, hri, bind_ok, hcontains, massert,
    ↓reduceIte, hmul, hge, Std.lift, hs_run, hce]
  exact hloop

/-- **Chunk overflow refusal (`dev` and `release`):** any `ChunkState::update`
    whose input exceeds `1024 - cs.count()` fails closed with `assertionFailure`. -/
theorem update_overflow_refused (cs : hasher.ChunkState) (key : CV) (counter : U64) (flags : U8)
    (p : platform.Platform) (acc : List U8) (h : ChunkInv cs key counter flags p acc)
    (input : Slice U8) (hover : 1024 < acc.length + input.val.length) :
    cs.update input = fail .assertionFailure := by
  have hcnt := count_spec cs key counter flags p acc h
  have hacc_val : (word acc.length : Usize).val = acc.length :=
    wval (small_usize (by have := h.len_le; omega))
  have hlen := h.len_le
  have hsub := sub_usize CHUNK_LEN (word acc.length) (by rw [CHUNK_LEN, lit, hacc_val]; exact hlen)
  have hrem_val : (word ((CHUNK_LEN : Usize).val - (word acc.length : Usize).val) : Usize).val = 1024 - acc.length := by
    have hlt : (CHUNK_LEN : Usize).val - (word acc.length : Usize).val < 2^32 := by rw [CHUNK_LEN, lit, hacc_val]; omega
    rw [wval (small_usize hlt), CHUNK_LEN, lit, hacc_val]
  have hilen : input.len.val = input.val.length := by simp [Slice.len]
  have hng : ¬ (input.len ≤ word ((CHUNK_LEN : Usize).val - (word acc.length : Usize).val)) := by
    rw [UScalar.le_equiv, hrem_val, hilen]; omega
  simp only [hasher.ChunkState.update, hcnt, bind_ok, hsub, massert, hng, ↓reduceIte, bind_fail]

/-- **`ChunkState::update` Streaming Invariance Theorem (`dev` and `release`, under `C1` only):**
    Feeding any `input` with `acc.length + input.len ≤ 1024` preserves `ChunkInv`
    for `acc ++ input.val`, across every branch (partial buffer fill, buffer flush,
    multi-block `compress_blocks`, and trailing partial block). -/
theorem update_spec (native : C1 host) (cs : hasher.ChunkState) (key : CV) (counter : U64)
    (flags : U8) (p : platform.Platform) (acc : List U8)
    (h : ChunkInv cs key counter flags p acc) (input : Slice U8)
    (hfit : acc.length + input.val.length ≤ 1024) :
    ∃ cs', cs.update input = ok (cs', fun s => s) ∧
      ChunkInv cs' key counter flags p (acc ++ input.val) := by
  obtain ⟨hb_le, hbc_le, hsum, _, hbl0⟩ := buf_len_le64 cs key counter flags p acc h
  have hcnt := count_spec cs key counter flags p acc h
  have hacc_val : (word acc.length : Usize).val = acc.length := wval (small_usize (by omega))
  have hsub := sub_usize CHUNK_LEN (word acc.length) (by rw [CHUNK_LEN, lit, hacc_val]; exact h.len_le)
  have hrem_val : (word ((CHUNK_LEN : Usize).val - (word acc.length : Usize).val) : Usize).val = 1024 - acc.length := by
    have hlt : (CHUNK_LEN : Usize).val - (word acc.length : Usize).val < 2^32 := by rw [CHUNK_LEN, lit, hacc_val]; omega
    rw [wval (small_usize hlt), CHUNK_LEN, lit, hacc_val]
  have hilen : input.len.val = input.val.length := by simp [Slice.len]
  have hle_rem : input.len ≤ word ((CHUNK_LEN : Usize).val - (word acc.length : Usize).val) :=
    (UScalar.le_equiv _ _).mpr (by rw [hrem_val, hilen]; omega)
  let total := acc ++ input.val
  have hrun_tail : ∀ (cs1 : hasher.ChunkState) (inp1 : Slice U8) (k1 : Nat),
      cs1.chunk_counter = counter → cs1.flags = flags → cs1.platform = p →
      cs1.buf_len.val = 0 → cs1.blocks_compressed.val = k1 →
      cs1.buf.val = List.replicate 64 0#u8 →
      64 * k1 + inp1.val.length = total.length →
      (k1 = 0 ∨ 0 < inp1.val.length) →
      inp1.val = total.drop (64 * k1) →
      words cs1.cv = chainBlocks (words key) flags.val.toUInt32 total counter.val 0 k1 →
      ∃ cs3, cs1.update inp1 = ok (cs3, fun s => s) ∧ ChunkInv cs3 key counter flags p total := by
    intro cs1 inp1 k1 hc1 hf1 hp1 hbl1 hbc1 hbuf1 htot1 hk_ne hinp1 hcv1
    have htot_le : total.length ≤ 1024 := by simp [total]; omega
    have hinp1_len : inp1.len.val = inp1.val.length := by simp [Slice.len]
    have hcnt1 : cs1.count = ok (word (64 * k1)) := by
      have hc1_cast : (UScalar.cast .Usize cs1.blocks_compressed).val = k1 := by
        rw [UScalar.cast_val_eq, hbc1, Nat.mod_eq_of_lt (small_usize (by omega))]
      have hc2_cast : (UScalar.cast .Usize cs1.buf_len).val = 0 := by
        rw [UScalar.cast_val_eq, hbl1, Nat.mod_eq_of_lt (small_usize (by decide))]
      have hm1 := mul_usize BLOCK_LEN (UScalar.cast .Usize cs1.blocks_compressed)
        (small_usize (by rw [BLOCK_LEN, lit, hc1_cast]; omega))
      have hm1_val : (word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize cs1.blocks_compressed).val) : Usize).val = 64 * k1 := by
        rw [wval (small_usize (by rw [BLOCK_LEN, lit, hc1_cast]; omega)), BLOCK_LEN, lit, hc1_cast]
      have ha1 := add_usize (word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize cs1.blocks_compressed).val))
        (UScalar.cast .Usize cs1.buf_len) (small_usize (by rw [hm1_val, hc2_cast]; omega))
      have heq1 : (word ((word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize cs1.blocks_compressed).val) : Usize).val +
          (UScalar.cast .Usize cs1.buf_len).val) : Usize) = word (64 * k1) := by
        apply UScalar.eq_of_val_eq
        rw [wval (small_usize (by rw [hm1_val, hc2_cast]; omega)), hm1_val, hc2_cast, Nat.add_zero,
          wval (small_usize (by omega))]
      simp only [hasher.ChunkState.count, Std.lift, bind_ok, hm1, ha1, heq1]
    have hk64_val : (word (64 * k1) : Usize).val = 64 * k1 := wval (small_usize (by omega))
    have hsub1_top := sub_usize CHUNK_LEN (word (64 * k1)) (by rw [CHUNK_LEN, lit, hk64_val]; omega)
    have hrem1_val : (word ((CHUNK_LEN : Usize).val - (word (64 * k1) : Usize).val) : Usize).val = 1024 - 64 * k1 := by
      have hlt : (CHUNK_LEN : Usize).val - (word (64 * k1) : Usize).val < 2^32 := by rw [CHUNK_LEN, lit, hk64_val]; omega
      rw [wval (small_usize hlt), CHUNK_LEN, lit, hk64_val]
    have hle1 : inp1.len ≤ word ((CHUNK_LEN : Usize).val - (word (64 * k1) : Usize).val) :=
      (UScalar.le_equiv _ _).mpr (by rw [hrem1_val, hinp1_len]; omega)
    have hngt0_1 : ¬ (cs1.buf_len > 0#u8) := by
      change ¬ (0#u8 < cs1.buf_len); rw [UScalar.lt_equiv, lit]; omega
    by_cases hgt : inp1.val.length > 64
    · have hgt_u : inp1.len > BLOCK_LEN := (UScalar.lt_equiv _ _).mpr (by rw [BLOCK_LEN, lit, hinp1_len]; exact hgt)
      have hsub1 := sub_usize inp1.len 1#usize (by rw [lit, hinp1_len]; omega)
      have hi5_val : (word (inp1.len.val - (1#usize).val) : Usize).val = inp1.val.length - 1 := by
        rw [wval (small_usize (by rw [lit, hinp1_len]; omega)), lit, hinp1_len]
      let cntN := (inp1.val.length - 1) / 64
      have hdiv : (word (inp1.len.val - (1#usize).val) : Usize) / BLOCK_LEN = ok (word cntN) := by
        have hd := div_exact (word (inp1.len.val - (1#usize).val) : Usize) BLOCK_LEN (by rw [BLOCK_LEN, lit]; decide)
        have hbl64 : (BLOCK_LEN : Usize).val = 64 := by rw [BLOCK_LEN]; decide
        rw [hi5_val, hbl64] at hd
        exact hd
      have hcnt_val : (word cntN : Usize).val = cntN := wval (small_usize (by omega))
      have hsf := start_flag_spec cs1
      obtain ⟨cv2, hcb_run, hcb_post⟩ := compress_blocks_spec native p cs1.cv inp1 (word cntN)
        counter flags total k1 (by rw [hcnt_val]; omega) (by rw [hcnt_val]; omega)
        (by rw [hcnt_val]; omega) (by rw [hcnt_val, hinp1])
      have hconv : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (word cntN) = ok (.Ok (word cntN)) := by
        simpa [hcnt_val] using u8_from_usize (word cntN) (by rw [hcnt_val]; omega)
      have hadd8 := add_u8 cs1.blocks_compressed (word cntN) (by
        rw [UScalarTy.U8_numBits_eq, hbc1, wval (by rw [UScalarTy.U8_numBits_eq]; omega)]; omega)
      rw [hbc1] at hadd8
      have hmul64 := mul_usize (word cntN) BLOCK_LEN (small_usize (by rw [hcnt_val, BLOCK_LEN, lit]; omega))
      have hi8_val : (word ((word cntN : Usize).val * (BLOCK_LEN : Usize).val) : Usize).val = 64 * cntN := by
        rw [wval (small_usize (by rw [hcnt_val, BLOCK_LEN, lit]; omega)), hcnt_val, BLOCK_LEN, lit, Nat.mul_comm]
      obtain ⟨inp3, hinp3_run, hinp3_val, hinp3_len⟩ :=
        slice_drop_spec inp1 (word ((word cntN : Usize).val * (BLOCK_LEN : Usize).val)) (by rw [hi8_val]; omega)
      rw [hi8_val] at hinp3_len
      let cs2 : hasher.ChunkState := { cs1 with cv := cv2, blocks_compressed := word (cs1.blocks_compressed.val + (word cntN : U8).val) }
      have hcs2_bl : cs2.buf_len.val = 0 := hbl1
      have hcs2_bc : cs2.blocks_compressed.val = k1 + cntN := by
        simp only [cs2]
        rw [wval (by rw [UScalarTy.U8_numBits_eq, hbc1, wval (by rw [UScalarTy.U8_numBits_eq]; omega)]; omega),
          hbc1, wval (by rw [UScalarTy.U8_numBits_eq]; omega)]
      obtain ⟨cs3, hfb_run, hcs3_eq, hcs3_bl, hcs3_buf⟩ := fill_buf_spec cs2 inp3 (by omega)
        (by simp [cs2, hbl1, hbuf1])
      have htake_eq : min (64 - cs2.buf_len.val) inp3.val.length = inp3.val.length := by omega
      have hdrop_eq : inp3.val = total.drop (64 * (k1 + cntN)) := by
        rw [hinp3_val, hi8_val, hinp1, List.drop_drop, show 64 * k1 + 64 * cntN = 64 * (k1 + cntN) by omega]
      have hcs3_cnt : cs3.chunk_counter = counter := by rw [hcs3_eq]; exact hc1
      have hcs3_fl : cs3.flags = flags := by rw [hcs3_eq]; exact hf1
      have hcs3_pl : cs3.platform = p := by rw [hcs3_eq]; exact hp1
      have hcs3_bc : cs3.blocks_compressed.val = k1 + cntN := by rw [hcs3_eq]; exact hcs2_bc
      have hcs3_cv : cs3.cv = cv2 := by rw [hcs3_eq]
      refine ⟨cs3, ?_, ?_⟩
      · have hcs2_def :
            (hasher.ChunkState.mk cs1.buf cv2 counter cs1.buf_len
              (word (k1 + (word cntN : U8).val)) flags p) = cs2 := by
          simp [cs2, hc1, hf1, hp1, hbc1]
        simp only [hasher.ChunkState.update, hcnt1, bind_ok, uncurry_apply_pair, hsub1_top, massert,
          hle1, ↓reduceIte, hngt0_1, hgt_u, hsub1, hdiv, hsf, hbc1, hp1, hc1, hf1, hcb_run, hconv,
          core.result.Result.expect, hadd8, hmul64, hinp3_run, hcs2_def, hfb_run]
      · refine ⟨htot_le, hcs3_cnt, hcs3_fl, hcs3_pl, ?_, ?_, ?_, ?_⟩
        · rw [hcs3_bc]; omega
        · rw [hcs3_bl, htake_eq, hcs2_bl, hcs3_bc]; omega
        · rw [hcs3_buf, htake_eq, hcs2_bl, List.take_zero, List.nil_append,
            List.take_length, hdrop_eq, hcs3_bl, htake_eq, hcs2_bl, hcs3_bc, ← hdrop_eq, Nat.zero_add]
        · rw [hcs3_cv, hcb_post, hcv1, hcnt_val, hcs3_bc]
          simpa [Nat.zero_add] using
            (chainBlocks_add (words key) flags.val.toUInt32 total counter.val 0 k1 cntN).symm
    · have hngt : ¬ (inp1.len > BLOCK_LEN) := by
        change ¬ (BLOCK_LEN < inp1.len)
        rw [UScalar.lt_equiv, BLOCK_LEN, lit, hinp1_len]; exact hgt
      obtain ⟨cs3, hfb_run, hcs3_eq, hcs3_bl, hcs3_buf⟩ := fill_buf_spec cs1 inp1 (by omega)
        (by simp [hbl1, hbuf1])
      have htake_eq : min (64 - cs1.buf_len.val) inp1.val.length = inp1.val.length := by omega
      have hcs3_cnt : cs3.chunk_counter = counter := by rw [hcs3_eq]; exact hc1
      have hcs3_fl : cs3.flags = flags := by rw [hcs3_eq]; exact hf1
      have hcs3_pl : cs3.platform = p := by rw [hcs3_eq]; exact hp1
      have hcs3_bc : cs3.blocks_compressed.val = k1 := by rw [hcs3_eq]; exact hbc1
      have hcs3_cv : cs3.cv = cs1.cv := by rw [hcs3_eq]
      refine ⟨cs3, ?_, ?_⟩
      · simp only [hasher.ChunkState.update, hcnt1, bind_ok, uncurry_apply_pair, hsub1_top, massert,
          hle1, ↓reduceIte, hngt0_1, hngt, hfb_run]
      · refine ⟨htot_le, hcs3_cnt, hcs3_fl, hcs3_pl, ?_, ?_, ?_, ?_⟩
        · rw [hcs3_bc]; omega
        · rw [hcs3_bl, htake_eq, hbl1, hcs3_bc]; omega
        · rw [hcs3_buf, htake_eq, hbl1, List.take_zero, List.nil_append, List.take_length,
            hinp1, hcs3_bl, htake_eq, hbl1, hcs3_bc, ← hinp1, Nat.zero_add]
        · rw [hcs3_cv, hcs3_bc]; exact hcv1
  -- Main branch: `self.buf_len > 0` vs `self.buf_len == 0`
  by_cases hbl_pos : cs.buf_len.val > 0
  · have hgt0 : cs.buf_len > 0#u8 := (UScalar.lt_equiv _ _).mpr (by simpa using hbl_pos)
    have hbuf_pad : cs.buf.val = cs.buf.val.take cs.buf_len.val ++ List.replicate (64 - cs.buf_len.val) 0#u8 := by
      rw [h.buf_eq, List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_of_length_le (by rw [List.length_drop]; omega)]
    let take1 := min (64 - cs.buf_len.val) input.val.length
    obtain ⟨cs2, hfb1, hcs2_eq, hcs2_bl, hcs2_buf⟩ := fill_buf_spec cs input hb_le hbuf_pad
    have hfb1' : cs.fill_buf input = ok (word take1, cs2) := hfb1
    have hcs2_bl' : cs2.buf_len.val = cs.buf_len.val + take1 := hcs2_bl
    have hcs2_buf' : cs2.buf.val = cs.buf.val.take cs.buf_len.val ++ input.val.take take1 ++
        List.replicate (64 - (cs.buf_len.val + take1)) 0#u8 := hcs2_buf
    have htake1_val : (word take1 : Usize).val = take1 := wval (small_usize (by omega))
    obtain ⟨inp2, hinp2_run, hinp2_val, hinp2_len⟩ :=
      slice_drop_spec input (word take1) (by rw [htake1_val]; exact Nat.min_le_right _ _)
    rw [htake1_val] at hinp2_len
    have hcs_take : cs.buf.val.take cs.buf_len.val = acc.drop (64 * cs.blocks_compressed.val) := by
      rw [h.buf_eq, List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_of_length_le (by rw [List.length_drop]; omega)]
    have hcs2_cnt : cs2.chunk_counter = counter := by rw [hcs2_eq]; exact h.counter_eq
    have hcs2_fl : cs2.flags = flags := by rw [hcs2_eq]; exact h.flags_eq
    have hcs2_pl : cs2.platform = p := by rw [hcs2_eq]; exact h.platform_eq
    have hcs2_bc : cs2.blocks_compressed = cs.blocks_compressed := by rw [hcs2_eq]
    have hcs2_cv : cs2.cv = cs.cv := by rw [hcs2_eq]
    by_cases hinp2_e : inp2.val.length = 0
    · have hb_e := is_empty_true inp2 hinp2_e
      have ht1_eq : take1 = input.val.length := by omega
      have hngt : ¬ (inp2.len > BLOCK_LEN) := by
        change ¬ (BLOCK_LEN < inp2.len)
        rw [UScalar.lt_equiv, BLOCK_LEN, lit, show inp2.len.val = inp2.val.length by simp [Slice.len]]; omega
      have hcs2_take : cs2.buf.val.take cs2.buf_len.val =
          acc.drop (64 * cs.blocks_compressed.val) ++ input.val := by
        have hlen_p : (acc.drop (64 * cs.blocks_compressed.val) ++ input.val).length = cs.buf_len.val + take1 := by
          rw [List.length_append, List.length_drop]; omega
        rw [hcs2_buf', hcs2_bl', hcs_take, ht1_eq, List.take_length,
          List.take_append_of_le_length (by rw [hlen_p, ht1_eq]),
          List.take_of_length_le (by rw [hlen_p, ht1_eq])]
      have hcs2_pad : cs2.buf.val = cs2.buf.val.take cs2.buf_len.val ++ List.replicate (64 - cs2.buf_len.val) 0#u8 := by
        rw [hcs2_take, hcs2_buf', hcs2_bl', hcs_take, ht1_eq, List.take_length]
      obtain ⟨cs3, hfb2, hcs3_eq, hcs3_bl, hcs3_buf⟩ := fill_buf_spec cs2 inp2 (by omega) hcs2_pad
      have htake2 : min (64 - cs2.buf_len.val) inp2.val.length = 0 := by omega
      have hdrop_tot : total.drop (64 * cs.blocks_compressed.val) =
          acc.drop (64 * cs.blocks_compressed.val) ++ input.val := by
        rw [List.drop_append_of_le_length (by omega)]
      have hcs3_cnt : cs3.chunk_counter = counter := by rw [hcs3_eq]; exact hcs2_cnt
      have hcs3_fl : cs3.flags = flags := by rw [hcs3_eq]; exact hcs2_fl
      have hcs3_pl : cs3.platform = p := by rw [hcs3_eq]; exact hcs2_pl
      have hcs3_bc : cs3.blocks_compressed = cs.blocks_compressed := by rw [hcs3_eq]; exact hcs2_bc
      have hcs3_cv : cs3.cv = cs.cv := by rw [hcs3_eq]; exact hcs2_cv
      refine ⟨cs3, ?_, ?_⟩
      · simp only [hasher.ChunkState.update, hcnt, bind_ok, uncurry_apply_pair, hsub, massert, hle_rem,
          ↓reduceIte, hgt0, hfb1', hinp2_run, hb_e, hngt, hfb2]
      · refine ⟨by simp; omega, hcs3_cnt, hcs3_fl, hcs3_pl, ?_, ?_, ?_, ?_⟩
        · rw [hcs3_bc]; simp only [List.length_append]; omega
        · rw [hcs3_bl, htake2, hcs2_bl', hcs3_bc]; simp only [List.length_append]; omega
        · rw [hcs3_buf, htake2, List.take_zero, List.append_nil, hcs2_take,
            hcs3_bl, htake2, Nat.add_zero, hcs3_bc, ← hdrop_tot]
        · rw [hcs3_cv, hcs3_bc, h.cv_eq]
          exact (chainBlocks_append_right _ _ _ _ _ _ _ (by omega)).symm
    · have hb_ne := is_empty_false inp2 hinp2_e
      have hfull : cs.buf_len.val + take1 = 64 := by omega
      have hsf := start_flag_spec cs2
      have hcomp := compress_ok native p cs.cv cs2.buf 64#u8 counter
        (flags ||| (if cs.blocks_compressed.val = 0 then 1#u8 else 0#u8))
        (by decide) (fun h => absurd h (by decide))
      have hadd_bc := add_u8 cs.blocks_compressed 1#u8 (by rw [UScalarTy.U8_numBits_eq, lit]; omega)
      let csFlush : hasher.ChunkState :=
        { cs2 with buf := Std.Array.repeat 64#usize 0#u8,
                   cv := compressed cs.cv cs2.buf counter 64
                     (flags ||| (if cs.blocks_compressed.val = 0 then 1#u8 else 0#u8)).val,
                   buf_len := 0#u8,
                   blocks_compressed := word (cs.blocks_compressed.val + (1#u8).val) }
      have hcs2_blk : cs2.buf.val = (total.drop (64 * cs.blocks_compressed.val)).take 64 := by
        rw [hcs2_buf', hfull, Nat.sub_self, List.replicate_zero, List.append_nil, hcs_take,
          List.drop_append_of_le_length (by omega), List.take_append]
        have hl : (acc.drop (64 * cs.blocks_compressed.val)).length = cs.buf_len.val := by
          rw [List.length_drop]; omega
        rw [List.take_of_length_le (l := acc.drop (64 * cs.blocks_compressed.val)) (by rw [hl]; omega),
          hl, show 64 - cs.buf_len.val = take1 by omega]
      have hcv_flush : words csFlush.cv =
          chainBlocks (words key) flags.val.toUInt32 total counter.val 0 (cs.blocks_compressed.val + 1) := by
        rw [chainBlocks_add, Nat.zero_add]
        have hcb_app : chainBlocks (words key) flags.val.toUInt32 total counter.val 0 cs.blocks_compressed.val =
            chainBlocks (words key) flags.val.toUInt32 acc counter.val 0 cs.blocks_compressed.val :=
          chainBlocks_append_right (words key) flags.val.toUInt32 acc input.val
            counter.val 0 cs.blocks_compressed.val (by simp only [Nat.zero_add]; omega)
        simp only [csFlush, compressed, words_rust, chainBlocks, hcs2_blk, u8_or_toUInt32,
          h.cv_eq, hcb_app]
        by_cases hs : cs.blocks_compressed.val = 0 <;> simp [hs, Blake3.CHUNK_START]
      have hinp2_drop : inp2.val = total.drop (64 * (cs.blocks_compressed.val + 1)) := by
        rw [hinp2_val, htake1_val, List.drop_append]
        have hdrop_acc : acc.drop (64 * (cs.blocks_compressed.val + 1)) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hdrop_acc, List.nil_append, show 64 * (cs.blocks_compressed.val + 1) - acc.length = take1 by omega]
      have hbc_flush : csFlush.blocks_compressed.val = cs.blocks_compressed.val + 1 := by
        change (word (cs.blocks_compressed.val + (1#u8).val) : U8).val = _
        rw [wval (by rw [UScalarTy.U8_numBits_eq, lit]; omega), lit]
      have hcsF :
          (hasher.ChunkState.mk (Std.Array.repeat 64#usize 0#u8)
            (compressed cs.cv cs2.buf counter (64#u8).val
              (flags ||| (if cs.blocks_compressed.val = 0 then 1#u8 else 0#u8)).val)
            counter 0#u8 (word (cs.blocks_compressed.val + (1#u8).val)) flags p) = csFlush := by
        simp [csFlush, hcs2_cnt, hcs2_fl, hcs2_pl]
      have hcntF : csFlush.count = ok (word (64 * (cs.blocks_compressed.val + 1))) := by
        have hc1_cast : (UScalar.cast .Usize csFlush.blocks_compressed).val = cs.blocks_compressed.val + 1 := by
          rw [UScalar.cast_val_eq, hbc_flush, Nat.mod_eq_of_lt (small_usize (by omega))]
        have hc2_cast : (UScalar.cast .Usize csFlush.buf_len).val = 0 := by
          rw [UScalar.cast_val_eq, show csFlush.buf_len.val = 0 from rfl, Nat.mod_eq_of_lt (small_usize (by decide))]
        have hm1 := mul_usize BLOCK_LEN (UScalar.cast .Usize csFlush.blocks_compressed)
          (small_usize (by rw [BLOCK_LEN, lit, hc1_cast]; omega))
        have hm1_val : (word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize csFlush.blocks_compressed).val) : Usize).val =
            64 * (cs.blocks_compressed.val + 1) := by
          rw [wval (small_usize (by rw [BLOCK_LEN, lit, hc1_cast]; omega)), BLOCK_LEN, lit, hc1_cast]
        have ha1 := add_usize (word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize csFlush.blocks_compressed).val))
          (UScalar.cast .Usize csFlush.buf_len) (small_usize (by rw [hm1_val, hc2_cast]; omega))
        have heq1 : (word ((word ((BLOCK_LEN : Usize).val * (UScalar.cast .Usize csFlush.blocks_compressed).val) : Usize).val +
            (UScalar.cast .Usize csFlush.buf_len).val) : Usize) = word (64 * (cs.blocks_compressed.val + 1)) := by
          apply UScalar.eq_of_val_eq
          rw [wval (small_usize (by rw [hm1_val, hc2_cast]; omega)), hm1_val, hc2_cast, Nat.add_zero,
            wval (small_usize (by omega))]
        simp only [hasher.ChunkState.count, Std.lift, bind_ok, hm1, ha1, heq1]
      have hkF_val : (word (64 * (cs.blocks_compressed.val + 1)) : Usize).val = 64 * (cs.blocks_compressed.val + 1) :=
        wval (small_usize (by omega))
      have hsubF := sub_usize CHUNK_LEN (word (64 * (cs.blocks_compressed.val + 1))) (by rw [CHUNK_LEN, lit, hkF_val]; omega)
      have hremF_val : (word ((CHUNK_LEN : Usize).val - (word (64 * (cs.blocks_compressed.val + 1)) : Usize).val) : Usize).val =
          1024 - 64 * (cs.blocks_compressed.val + 1) := by
        have hlt : (CHUNK_LEN : Usize).val - (word (64 * (cs.blocks_compressed.val + 1)) : Usize).val < 2^32 := by
          rw [CHUNK_LEN, lit, hkF_val]; omega
        rw [wval (small_usize hlt), CHUNK_LEN, lit, hkF_val]
      have hleF : inp2.len ≤ word ((CHUNK_LEN : Usize).val - (word (64 * (cs.blocks_compressed.val + 1)) : Usize).val) :=
        (UScalar.le_equiv _ _).mpr (by rw [hremF_val, show inp2.len.val = inp2.val.length by simp [Slice.len]]; omega)
      have hngtF : ¬ (csFlush.buf_len > 0#u8) := by
        change ¬ (0#u8 < csFlush.buf_len); rw [UScalar.lt_equiv, lit]; decide
      have heq_upd : cs.update input = csFlush.update inp2 := by
        simp only [hasher.ChunkState.update, hcnt, hcntF, bind_ok, uncurry_apply_pair, hsub, hsubF,
          massert, hle_rem, hleF, ↓reduceIte, hgt0, hngtF, hfb1', hinp2_run, hb_ne,
          Bool.false_eq_true, hsf, hcs2_bc, hcs2_fl, hcs2_pl, hcs2_cnt, hcs2_cv, Std.lift,
          conv_block_len_u8, core.result.Result.unwrap, hcomp, hadd_bc, hcsF]
      rw [heq_upd]
      exact hrun_tail csFlush inp2 (cs.blocks_compressed.val + 1)
        hcs2_cnt hcs2_fl hcs2_pl rfl hbc_flush (by simp [csFlush, Std.Array.repeat])
        (by rw [hinp2_len]; simp [total]; omega) (Or.inr (by omega)) hinp2_drop hcv_flush
  · have hbl_z : cs.buf_len.val = 0 := by omega
    obtain ⟨hacc_nil, hbc_z⟩ := hbl0 hbl_z
    exact hrun_tail cs input 0 h.counter_eq h.flags_eq h.platform_eq hbl_z hbc_z
      (by rw [h.buf_eq, hacc_nil, hbl_z]; simp) (by simp [total, hacc_nil]) (Or.inl rfl)
      (by simp [total, hacc_nil]) (by rw [h.cv_eq, hbc_z]; rfl)

omit host in
/-- **`ChunkState::output` equals C2SP `Blake3.chunkNode`!** -/
theorem output_spec (cs : hasher.ChunkState) (key : CV) (counter : U64) (flags : U8)
    (p : platform.Platform) (acc : List U8) (h : ChunkInv cs key counter flags p acc) :
    ∃ o, cs.output = ok o ∧
      o.block_len.val ≤ 64 ∧
      (o.block_len.val ≤ 32 → zeroTail o.block) ∧
      o.counter = counter ∧
      o.platform = p ∧
      ({ h := words o.input_chaining_value
         m := Blake3.wordsLE (bytes o.block.val) 0 16
         t := o.counter.val.toUInt64
         len := o.block_len.val.toUInt32
         flags := o.flags.val.toUInt32 } : Blake3.Node) =
        Blake3.chunkNode (words key) flags.val.toUInt32 (bytes acc) counter.val := by
  obtain ⟨hb_le, _, hsum, _, _⟩ := buf_len_le64 cs key counter flags p acc h
  have hsf := start_flag_spec cs
  have hce : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
  let outFlags : U8 := cs.flags ||| (if cs.blocks_compressed.val = 0 then 1#u8 else 0#u8) ||| 2#u8
  refine ⟨⟨cs.buf, cs.cv, cs.buf_len, cs.chunk_counter, outFlags, cs.platform⟩, ?_,
    hb_le, ?_, h.counter_eq, h.platform_eq, ?_⟩
  · simp [hasher.ChunkState.output, hasher.ChunkState.output_parts, hsf, hce, Std.lift, outFlags]
  · intro h32 j hj1 hj2
    have hdrop_len : (acc.drop (64 * cs.blocks_compressed.val)).length = cs.buf_len.val := by
      rw [List.length_drop]; omega
    have hle : (acc.drop (64 * cs.blocks_compressed.val)).length ≤ j := by
      rw [hdrop_len]; exact le_trans h32 hj1
    simp only [h.buf_eq]
    rw [List.getElem_append_right hle, List.getElem_replicate]
  · rw [chunkNode_eq_chain]
    have hlast : Blake3.blockCount acc.length - 1 = cs.blocks_compressed.val := by
      rw [h.blocks_eq, Blake3.blockCount]; omega
    simp only [hlast, h.cv_eq, h.counter_eq, h.flags_eq, h.buf_len_eq, h.buf_eq,
      OneBlock.zeroPad, outFlags, u8_or_toUInt32]
    congr 1
    by_cases h0 : cs.blocks_compressed.val = 0 <;> simp [h0, Blake3.CHUNK_START, Blake3.CHUNK_END]

/-- **`Output::chaining_value` equals C2SP `Blake3.bytesLE (Blake3.chunkNode ...).cv`!** -/
theorem chaining_value_spec (native : C1 host) (cs : hasher.ChunkState) (key : CV) (counter : U64)
    (flags : U8) (p : platform.Platform) (acc : List U8) (h : ChunkInv cs key counter flags p acc) :
    ∃ o cvBytes, cs.output = ok o ∧ o.chaining_value = ok cvBytes ∧
      cvBytes.val.map byte =
        (Blake3.bytesLE (Blake3.chunkNode (words key) flags.val.toUInt32 (bytes acc) counter.val).cv.toList).data.toList := by
  obtain ⟨o, ho, hlen, hzt, _, _, hnode⟩ := output_spec cs key counter flags p acc h
  have hcomp := compress_ok native o.platform o.input_chaining_value o.block o.block_len o.counter o.flags hlen hzt
  refine ⟨o, Walk.pack (words (compressed o.input_chaining_value o.block o.counter o.block_len.val o.flags.val)),
    ho, ?_, ?_⟩
  · simp [hasher.Output.chaining_value, hcomp, le_bytes_ok]
  · rw [Walk.packed, compressed, words_rust, ← hnode]; rfl

private theorem rootHash_of_zero (o : hasher.Output) (hc : o.counter = 0#u64) (res : Key)
    (hb : o.root_bytes = ok res) : o.root_hash = ok res := by
  have h0 : (do massert (o.counter = 0#u64); ok res) = ok res := by simp [hc, massert]
  have h1 : (do let a ← ok res; ok a) = ok res := bind_ok _ _
  simp only [hasher.Output.root_hash, hb, And.intro h0 h1]

/-- **`Output::root_bytes` & `Output::root_hash` equal C2SP `Blake3.blake3` for any `0..=1024` B chunk!** -/
theorem root_bytes_spec (native : C1 host) (cs : hasher.ChunkState) (key : CV) (flags : U8)
    (p : platform.Platform) (acc : List U8) (h : ChunkInv cs key 0#u64 flags p acc) :
    ∃ o rootBytes, cs.output = ok o ∧ o.root_bytes = ok rootBytes ∧ o.root_hash = ok rootBytes ∧
      rootBytes.val.map byte =
        (Blake3.blake3 (words key) flags.val.toUInt32 (bytes acc) 32).data.toList := by
  obtain ⟨o, ho, hlen, hzt, hcnt0, _, hnode⟩ := output_spec cs key 0#u64 flags p acc h
  have hr : ROOT = ok 8#u8 := by rw [ROOT]; rfl
  have hcomp := compress_ok native o.platform o.input_chaining_value o.block o.block_len 0#u64 (o.flags ||| 8#u8) hlen hzt
  have htree : Blake3.tree (words key) flags.val.toUInt32
      ((Array.range (max 1 (((bytes acc).size + 1023) / 1024))).map fun i =>
        Blake3.chunkNode (words key) flags.val.toUInt32 ((bytes acc).extract (1024 * i) (1024 * (i + 1))) i) =
      Blake3.chunkNode (words key) flags.val.toUInt32 (bytes acc) 0 := by
    have hsz : (bytes acc).size = acc.length := bytes_size acc
    have h1 : max 1 (((bytes acc).size + 1023) / 1024) = 1 := by rw [hsz]; have := h.len_le; omega
    have hext : (bytes acc).extract 0 1024 = bytes acc := by
      apply ByteArray.ext; apply Array.toList_inj.mp
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
      exact List.take_of_length_le (by simp; exact h.len_le)
    rw [Blake3.tree, Array.size_map, Array.size_range, h1, Blake3.tree.go, dite_eq_left (by decide),
      getElem!_pos _ _ (by simp), Array.getElem_map, Array.getElem_range]
    simp [hext]
  let res := Walk.pack (words (compressed o.input_chaining_value o.block 0#u64 o.block_len.val (o.flags ||| 8#u8).val))
  have hrb : o.root_bytes = ok res := by
    simp [hasher.Output.root_bytes, hr, Std.lift, hcomp, le_bytes_ok, res]
  refine ⟨o, res, ho, hrb, rootHash_of_zero o hcnt0 res hrb, ?_⟩
  have hnode0 :
      ({ h := words o.input_chaining_value
         m := Blake3.wordsLE (bytes o.block.val) 0 16
         t := (0 : Nat).toUInt64
         len := o.block_len.val.toUInt32
         flags := o.flags.val.toUInt32 } : Blake3.Node) =
      Blake3.chunkNode (words key) flags.val.toUInt32 (bytes acc) 0 := by
    simpa [hcnt0, lit] using hnode
  have hseek := OneBlock.seek
    ({ h := words o.input_chaining_value
       m := Blake3.wordsLE (bytes o.block.val) 0 16
       t := (0 : Nat).toUInt64
       len := o.block_len.val.toUInt32
       flags := o.flags.val.toUInt32 } : Blake3.Node) 0
  simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero] at hseek
  rw [show res.val.map byte = _ from Walk.packed _, compressed, words_rust, Blake3.blake3, htree,
    ← hnode0, hseek, u8_or_toUInt32]
  rfl

/-- **Streaming Split Invariance (`ChunkState`):** feeding `a` then `b` produces the
    exact same C2SP chaining value and root hash as feeding `a ++ b` in one shot,
    for every `a, b` with `a.len + b.len ≤ 1024`. -/
theorem streaming_split_invariant (native : C1 host) (key : CV) (flags : U8)
    (p : platform.Platform) (a b : Slice U8) (hfit : a.val.length + b.val.length ≤ 1024) :
    ∃ cs0 cs1 cs2 o cvBytes rootBytes,
      hasher.ChunkState.new key 0#u64 flags p = ok cs0 ∧
      cs0.update a = ok (cs1, fun s => s) ∧
      cs1.update b = ok (cs2, fun s => s) ∧
      cs2.output = ok o ∧
      o.chaining_value = ok cvBytes ∧
      o.root_bytes = ok rootBytes ∧
      cvBytes.val.map byte =
        (Blake3.bytesLE (Blake3.chunkNode (words key) flags.val.toUInt32 (bytes (a.val ++ b.val)) 0).cv.toList).data.toList ∧
      rootBytes.val.map byte =
        (Blake3.blake3 (words key) flags.val.toUInt32 (bytes (a.val ++ b.val)) 32).data.toList := by
  obtain ⟨cs0, h0, inv0⟩ := new_spec key 0#u64 flags p
  obtain ⟨cs1, h1, inv1⟩ := update_spec native cs0 key 0#u64 flags p [] inv0 a (by simpa using Nat.le_trans (Nat.le_add_right _ _) hfit)
  simp only [List.nil_append] at inv1
  obtain ⟨cs2, h2, inv2⟩ := update_spec native cs1 key 0#u64 flags p a.val inv1 b hfit
  obtain ⟨o, cvBytes, ho, hcv, hcv_eq⟩ := chaining_value_spec native cs2 key 0#u64 flags p (a.val ++ b.val) inv2
  obtain ⟨o', rootBytes, ho', hrb, _, hrb_eq⟩ := root_bytes_spec native cs2 key flags p (a.val ++ b.val) inv2
  have hoeq : o = o' := by rw [ho] at ho'; simpa using ho'
  subst hoeq
  exact ⟨cs0, cs1, cs2, o, cvBytes, rootBytes, h0, h1, h2, ho, hcv, hrb, hcv_eq, hrb_eq⟩

end Stream.Chunk
