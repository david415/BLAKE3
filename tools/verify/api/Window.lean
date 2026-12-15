import Walk.Codec

/-! Meaning of `compress_at` in the repository's specification. No Rust model here. -/
namespace OneBlock
open Blake3

abbrev KeyWords := Walk.Words
export Walk (byte bytes size octets encodedLength)

private theorem firstBytes (v : Vector UInt32 16) :
    (v.toList.flatMap octets).take 32 = (first8 v).toList.flatMap octets := by
  have h : first8 v = v.take 8 := by
    apply Vector.ext; intro i hi; rw [first8, Vector.getElem_ofFn, Vector.getElem_take]; rfl
  rw [h, Vector.toList_take]
  conv => lhs; arg 2; arg 2; rw [← List.take_append_drop 8 v.toList]
  rw [List.flatMap_append, List.take_left' (by rw [encodedLength]; simp)]

/-- Split at a block boundary symbolically. No XOF prefix is allocated by Rust. -/
theorem seek (v : Blake3.Node) (t : Nat) :
    (output v (64*t+32)).data.toList.drop (64*t) =
      (bytesLE (first8 (BLAKE3_COMPRESS v.h v.m t.toUInt64 v.len (v.flags ||| ROOT))).toList).data.toList := by
  let f := fun i : Nat => (BLAKE3_COMPRESS v.h v.m i.toUInt64 v.len (v.flags ||| ROOT)).toList
  have count : (64*t+32+63)/64 = t+1 := by omega
  have plen : (((List.range t).map f).flatten.flatMap octets).length = 64*t := by
    rw [encodedLength, List.length_flatten, List.map_map]
    simp [f, Function.comp_def, List.map_const']; omega
  unfold output bytesLE
  simp only [count, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.toList_toArray, Nat.sub_zero, List.drop_zero, List.drop_take, Nat.add_sub_cancel_left]
  change (((List.map f (List.range t)).flatten ++ f t).flatMap octets |>.drop (64*t)).take 32 = _
  rw [List.flatMap_append, List.drop_left' plen]
  exact firstBytes _

private def pieces (k : KeyWords) (m : Word) (b : ByteArray) : Array Blake3.Node :=
  (Array.range (max 1 ((b.size + 1023) / 1024))).map fun i =>
    chunkNode k m (b.extract (1024*i) (1024*(i+1))) i

private theorem onlyNode (k : KeyWords) (m : Word) (b : ByteArray) (h : b.size ≤ 64) :
    Blake3.tree k m (pieces k m b) =
      ⟨k, wordsLE b 0 16, 0, b.size.toUInt32, m ||| CHUNK_START ||| CHUNK_END⟩ := by
  have hs : max 1 ((b.size + 1023) / 1024) = 1 := by omega
  have ht : (pieces k m b).size = 1 := by simp [pieces, hs]
  have e : b.extract 0 1024 = b := by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
    exact List.take_of_length_le (by simp; omega)
  have hb : blockCount b.size = 1 := by unfold blockCount; omega
  rw [Blake3.tree, ht, Blake3.tree.go, dite_eq_left (by decide),
    getElem!_pos _ _ (by rw [ht]; decide)]
  unfold pieces
  rw [Array.getElem_map, Array.getElem_range]
  change chunkNode k m (b.extract 0 1024) 0 = _
  rw [e]
  simp only [chunkNode, hb, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
  rfl

/-- All 64 bits of t are significant. The output is the low 8 words, not a
    chaining value below the root. -/
def root32 (k : KeyWords) (m : Word) (b : ByteArray) (t : UInt64) : List UInt8 :=
  (bytesLE (first8 (BLAKE3_COMPRESS k (wordsLE b 0 16) t b.size.toUInt32
    (m ||| CHUNK_START ||| CHUNK_END ||| ROOT))).toList).data.toList

/-- Only identify the requested window with a standard XOF within its length domain. -/
theorem window (k : KeyWords) (m : Word) (b : ByteArray) (t : Nat) (h : b.size ≤ 64)
    (ht : t < 2^58) :
    64*t+32 < 2^64 ∧ root32 k m b t.toUInt64 =
      (blake3 k m b (64*t+32)).data.toList.drop (64*t) := by
  refine ⟨by omega, ?_⟩
  change _ = (output (Blake3.tree k m (pieces k m b)) _).data.toList.drop _
  rw [onlyNode _ _ _ h, seek]; rfl
end OneBlock
