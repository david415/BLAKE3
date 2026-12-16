import Bytes

/-! Shared C2SP geometry for the x86 streaming and AArch64 chunk paths.
    The first `blockCount - 1` full blocks determine the input CV of the
    last compression. The empty chunk also has one (zero-length) last block. -/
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

theorem bytes_size (xs : List U8) : (bytes xs).size = xs.length := by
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

end Stream.Chunk
