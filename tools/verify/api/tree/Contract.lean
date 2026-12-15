import Blake3
import Checked
import Api.Funs

/-! Shared contracts, C2SP bridges, 1-chunk / 2-chunk `Blake3.blake3`
    decomposition lemmas, dual-profile (`dev` + `release`) wrapping arithmetic
    helpers, and constructive consistency witness for `tools/verify/api/tree/`. -/
open Aeneas Aeneas.Std Result tree_api Checked
namespace TreeVerify

abbrev CV := Std.Array U32 8#usize
abbrev CvBytes := Std.Array U8 32#usize

def byte (x : U8) : UInt8 := UInt8.ofBitVec x.bv
def u8of (x : UInt8) : U8 := ⟨x.toBitVec⟩
def word (x : U32) : Blake3.Word := UInt32.ofBitVec x.bv
def u32of (x : Blake3.Word) : U32 := ⟨x.toBitVec⟩
def u8ToWord (x : U8) : Blake3.Word := UInt32.ofBitVec (x.bv.zeroExtend 32)

theorem u8of_byte (x : U8) : u8of (byte x) = x := by cases x; rfl
theorem byte_u8of (x : UInt8) : byte (u8of x) = x := by cases x; rfl
theorem map_byte_u8of (l : List UInt8) : (l.map u8of).map byte = l := by
  induction l with | nil => rfl | cons h t ih => simp [byte_u8of, ih]
theorem word_u32of (x : Blake3.Word) : word (u32of x) = x := by cases x; rfl

def bytes (l : List U8) : ByteArray := ⟨(l.map byte).toArray⟩

theorem bytes_size (l : List U8) : (bytes l).size = l.length := by
  simp [bytes, ByteArray.size]

def cvWords (c : CV) : Vector Blake3.Word 8 :=
  ⟨(c.val.map word).toArray, by rw [List.size_toArray, List.length_map, c.property]; rfl⟩

def cvFromWords (v : Vector Blake3.Word 8) : CV :=
  Std.Array.from (v.toList.map u32of) (by rw [List.length_map, Vector.length_toList]; rfl)

theorem cvWords_fromWords (v : Vector Blake3.Word 8) : cvWords (cvFromWords v) = v := by
  apply Vector.ext; intro i hi
  simp only [cvWords, cvFromWords, Std.Array.from_val, List.map_map, Vector.getElem_mk,
             List.getElem_toArray, List.getElem_map, Function.comp_apply, word_u32of,
             Vector.getElem_toList]

theorem bytesLE_size (ws : List Blake3.Word) : (Blake3.bytesLE ws).size = 4 * ws.length := by
  unfold Blake3.bytesLE
  simp only [ByteArray.size, List.size_toArray, List.length_flatMap]
  induction ws with
  | nil => rfl
  | cons _ t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    change 4 + 4 * t.length = 4 * (t.length + 1); omega

def cvBytesOf (v : Vector Blake3.Word 8) : List UInt8 :=
  (Blake3.bytesLE v.toList).data.toList

theorem cvBytesOf_len (v : Vector Blake3.Word 8) : (cvBytesOf v).length = 32 := by
  have h := bytesLE_size v.toList
  unfold cvBytesOf
  rw [← Array.size_eq_length_toList]
  change (Blake3.bytesLE v.toList).size = 32
  rw [h, Vector.length_toList]

def digestOf (b : ByteArray) (h : b.size = 32) : CvBytes :=
  Std.Array.from (b.data.toList.map u8of) (by rw [List.length_map]; exact h)

theorem bytes_digestOf (b : ByteArray) (h : b.size = 32) :
    bytes (digestOf b h).val = b := by
  cases b with
  | mk arr =>
    have hmap : (arr.toList.map u8of).map byte = arr.toList := map_byte_u8of arr.toList
    simp only [bytes, digestOf, Std.Array.from_val, hmap]

theorem output_size_32 (n : Blake3.Node) : (Blake3.output n 32).size = 32 := by
  unfold Blake3.output
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
             List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, ByteArray.size, ByteArray.data_extract, Array.size_extract,
             Nat.sub_zero]
  have hs := bytesLE_size (Blake3.BLAKE3_COMPRESS n.h n.m (Nat.toUInt64 0) n.len (n.flags ||| Blake3.ROOT)).toList
  rw [Vector.length_toList] at hs
  change min 32 (Blake3.bytesLE _).size = 32
  rw [hs]; decide

theorem blake3_size_32 (k : Vector Blake3.Word 8) (f : Blake3.Word) (inp : ByteArray) :
    (Blake3.blake3 k f inp 32).size = 32 :=
  output_size_32 _

/-- C2SP key words corresponding to each `Mode` constructor (Section 4.1). -/
def modeKey : Mode → Vector Blake3.Word 8
  | .Plain => Blake3.IV
  | .Keyed k => Blake3.wordsLE (bytes k.val) 0 8
  | .DeriveKey ctx =>
      Blake3.wordsLE (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32) 0 8
  | .DeriveKeyWith ck => Blake3.wordsLE (bytes ck.val) 0 8

/-- C2SP mode flags corresponding to each `Mode` constructor (Section 4.1). -/
def modeFlags : Mode → Blake3.Word
  | .Plain => 0
  | .Keyed _ => Blake3.KEYED_HASH
  | .DeriveKey _ => Blake3.DERIVE_KEY_MATERIAL
  | .DeriveKeyWith _ => Blake3.DERIVE_KEY_MATERIAL

def modeFlagsU8 : Mode → U8
  | .Plain => 0#u8
  | .Keyed _ => 16#u8
  | .DeriveKey _ => 64#u8
  | .DeriveKeyWith _ => 64#u8

theorem u8ToWord_modeFlagsU8 (m : Mode) : u8ToWord (modeFlagsU8 m) = modeFlags m := by
  cases m <;> rfl

/-- C2SP Merkle-tree root node over chunks starting at `firstChunk`. -/
def c2spSubtreeNode (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (firstChunk : Nat) (msg : ByteArray) : Blake3.Node :=
  let count := max 1 ((msg.size + 1023) / 1024)
  let chunks := (Array.range count).map fun i =>
    Blake3.chunkNode key mode (msg.extract (1024 * i) (1024 * (i + 1))) (firstChunk + i)
  Blake3.tree key mode chunks

/-- C2SP 32-byte chaining value of a subtree starting at `firstChunk`. -/
def c2spSubtreeCv (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (firstChunk : Nat) (msg : ByteArray) : List UInt8 :=
  cvBytesOf (c2spSubtreeNode key mode firstChunk msg).cv

/-- C2SP single-compression first-8-words output (32 bytes) for parent compressions. -/
def c2spCompressFirst8 (key : Vector Blake3.Word 8) (flags : Blake3.Word)
    (left right : CvBytes) : ByteArray :=
  Blake3.bytesLE (Blake3.first8 (Blake3.BLAKE3_COMPRESS key
    (Blake3.wordsLE (bytes left.val) 0 8 ++ Blake3.wordsLE (bytes right.val) 0 8)
    0 64 flags)).toList

/-- C2SP 32-byte root hash of a parent node with children `left` and `right`. -/
def c2spParentRootBytes (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (left right : CvBytes) : ByteArray :=
  Blake3.output (Blake3.parentNode key mode
    (Blake3.wordsLE (bytes left.val) 0 8)
    (Blake3.wordsLE (bytes right.val) 0 8)) 32

theorem c2spCompressFirst8_size (key : Vector Blake3.Word 8) (flags : Blake3.Word)
    (left right : CvBytes) : (c2spCompressFirst8 key flags left right).size = 32 := by
  unfold c2spCompressFirst8
  rw [bytesLE_size, Vector.length_toList]

private theorem extract_bytesLE_first8 (v : Vector Blake3.Word 16) :
    (Blake3.bytesLE v.toList).extract 0 32 = Blake3.bytesLE (Blake3.first8 v).toList := by
  have hsplit : v.toList = (Blake3.first8 v).toList ++ v.toList.drop 8 := by
    apply List.ext_getElem
    · rw [List.length_append, List.length_drop, Vector.length_toList, Vector.length_toList]
    · intro i hi1 hi2
      by_cases h8 : i < 8
      · rw [List.getElem_append_left (by rw [Vector.length_toList]; exact h8)]
        simp [Blake3.first8, Blake3.lo]
      · rw [List.getElem_append_right (by rw [Vector.length_toList]; omega)]
        rw [List.getElem_drop]
        have hlen8 : (Blake3.first8 v).toList.length = 8 := Vector.length_toList
        congr 1; omega
  have hlen : (Blake3.bytesLE (Blake3.first8 v).toList).data.toList.length = 32 :=
    cvBytesOf_len (Blake3.first8 v)
  have hfm : (Blake3.bytesLE v.toList).data.toList =
      (Blake3.bytesLE (Blake3.first8 v).toList).data.toList ++
      (Blake3.bytesLE (v.toList.drop 8)).data.toList := by
    unfold Blake3.bytesLE
    rw [hsplit, List.flatMap_append]
    simp
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
             Nat.sub_zero, List.drop_zero, hfm,
             List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
             List.take_of_length_le (Nat.le_of_eq hlen)]

theorem c2spCompressFirst8_parent_root (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (left right : CvBytes) :
    c2spCompressFirst8 key (mode ||| Blake3.PARENT ||| Blake3.ROOT) left right =
      c2spParentRootBytes key mode left right := by
  unfold c2spParentRootBytes c2spCompressFirst8 Blake3.output Blake3.parentNode
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
             List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil]
  exact (extract_bytesLE_first8 _).symm

/-- Bridge from extracted Rust `hasher.Output` to C2SP `Blake3.Node`. -/
def outputToNode (o : hasher.Output) : Blake3.Node :=
  { h := cvWords o.input_chaining_value
    m := Blake3.wordsLE (bytes o.block.val) 0 16
    t := UInt64.ofBitVec o.counter.bv
    len := u8ToWord o.block_len
    flags := u8ToWord o.flags }

theorem bytearray_extract_all (b : ByteArray) (n : Nat) (h : b.size ≤ n) :
    b.extract 0 n = b := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
             Nat.sub_zero, List.drop_zero]
  exact List.take_of_length_le (by rw [← Array.size_eq_length_toList]; exact h)

theorem blake3_one_chunk (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (msg : ByteArray) (hlen : msg.size ≤ 1024) :
    Blake3.blake3 key mode msg 32 = Blake3.output (Blake3.chunkNode key mode msg 0) 32 := by
  have hc : max 1 ((msg.size + 1023) / 1024) = 1 := by omega
  unfold Blake3.blake3
  simp only [hc]
  have hr : Array.range 1 = #[0] := rfl
  rw [hr, Array.map_singleton]
  unfold Blake3.tree
  rw [Blake3.tree.go.eq_1]
  simp [bytearray_extract_all msg 1024 hlen]

theorem blake3_two_chunks (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (msg : ByteArray) (hgt : 1024 < msg.size) (hle : msg.size ≤ 2048) :
    Blake3.blake3 key mode msg 32 =
      Blake3.output (Blake3.parentNode key mode
        (Blake3.chunkNode key mode (msg.extract 0 1024) 0).cv
        (Blake3.chunkNode key mode (msg.extract 1024 2048) 1).cv) 32 := by
  have hc : max 1 ((msg.size + 1023) / 1024) = 2 := by omega
  unfold Blake3.blake3
  simp only [hc]
  have hr : Array.range 2 = #[0, 1] := rfl
  rw [hr]
  unfold Blake3.tree
  rw [Blake3.tree.go.eq_1]
  simp only [Array.size_map, List.size_toArray, List.length_cons, List.length_nil,
             Nat.reduceAdd, show ¬ (2 ≤ 1) by decide, ↓reduceDIte,
             show Blake3.leftCount 2 = 1 by decide, Nat.zero_add]
  rw [Blake3.tree.go.eq_1, Blake3.tree.go.eq_1]
  simp

private theorem word_le_roundtrip (w : Blake3.Word) :
    (w.toUInt8.toUInt32 <<< 0 |||
     (w >>> 8).toUInt8.toUInt32 <<< 8 |||
     (w >>> 16).toUInt8.toUInt32 <<< 16 |||
     (w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
             UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_or]
  by_cases c0 : i < 8
  · simp [c0, hi, show i < 16 by omega, show i < 24 by omega]
  · by_cases c1 : i < 16
    · simp [c0, c1, hi, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
            show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, hi, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
              show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega]
      · simp [c0, c1, c2, hi, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega]

private theorem flatMap_word_getElem (ws : List Blake3.Word) (i k : Nat)
    (hi : i < ws.length) (hk : k < 4) :
    (ws.flatMap fun w : Blake3.Word =>
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8])[4 * i + k]! =
    [ws[i]!.toUInt8, (ws[i]! >>> 8).toUInt8, (ws[i]! >>> 16).toUInt8, (ws[i]! >>> 24).toUInt8][k]! := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w t ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem!_eq_getElem?_getD]
      have hlen : ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] : List UInt8).length = 4 := rfl
      rw [List.getElem?_append_left (by omega)]
      simp
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem!_eq_getElem?_getD]
      have hlen : ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] : List UInt8).length = 4 := rfl
      rw [List.getElem?_append_right (by omega), hlen]
      have hsub : 4 * (i' + 1) + k - 4 = 4 * i' + k := by omega
      rw [hsub]
      have hlt : i' < t.length := by simp at hi; omega
      simpa [List.getElem!_eq_getElem?_getD] using ih i' hlt

theorem wordsLE_bytesLE {n : Nat} (v : Vector Blake3.Word n) :
    Blake3.wordsLE (Blake3.bytesLE v.toList) 0 n = v := by
  apply Vector.ext; intro i hi
  simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
  have hget : ∀ k < 4, (Blake3.bytesLE v.toList).get! (4 * i + k) =
      [v.toList[i]!.toUInt8, (v.toList[i]! >>> 8).toUInt8,
       (v.toList[i]! >>> 16).toUInt8, (v.toList[i]! >>> 24).toUInt8][k]! := by
    intro k hk
    unfold Blake3.bytesLE
    simpa [ByteArray.get!, Array.getElem!_eq_getD, List.getElem!_eq_getElem?_getD] using
      flatMap_word_getElem v.toList i k (by rw [Vector.length_toList]; exact hi) hk
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  have hvi : v.toList[i]! = v[i] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi)]
    simp
  rw [hvi]
  exact word_le_roundtrip v[i]

private theorem u8ToWord_trunc_eq (w : Blake3.Word) (hw : w.toNat < 256) :
    u8ToWord (u8of w.toUInt8) = w := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 32 (BitVec.setWidth 8 w.toBitVec)).toNat = w.toBitVec.toNat
  have hlt : w.toBitVec.toNat < 2 ^ 8 := hw
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega)]

private theorem word_or_lt_256 {a b : UInt32} (ha : a.toNat < 256) (hb : b.toNat < 256) :
    (a ||| b).toNat < 256 := by
  change (a.toBitVec ||| b.toBitVec).toNat < 2 ^ 8
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow ha hb

private theorem node_bounds_of_chunk (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (hm : mode.toNat < 256) (chunk : ByteArray) (hsz : chunk.size ≤ 1024) (idx : Nat) :
    (Blake3.chunkNode key mode chunk idx).len.toNat < 256 ∧
    (Blake3.chunkNode key mode chunk idx).flags.toNat < 256 := by
  unfold Blake3.chunkNode
  simp only [Id.run, pure, Bind.bind, ForIn.forIn]
  constructor
  · have hblk : Blake3.blockCount chunk.size = max 1 ((chunk.size + 63) / 64) := rfl
    have hrem : chunk.size - 64 * (Blake3.blockCount chunk.size - 1) ≤ 64 := by rw [hblk]; omega
    change (chunk.size - 64 * (Blake3.blockCount chunk.size - 1)) % 2 ^ 32 < 256
    omega
  · have h1 : Blake3.CHUNK_START.toNat < 256 := by decide
    have h2 : Blake3.CHUNK_END.toNat < 256 := by decide
    apply word_or_lt_256
    · apply word_or_lt_256 hm; split <;> [exact h1; decide]
    · split <;> [exact h2; decide]

private theorem node_bounds_of_tree (key : Vector Blake3.Word 8) (mode : Blake3.Word)
    (hm : mode.toNat < 256) (chunks : Array Blake3.Node)
    (hc : ∀ i < chunks.size, chunks[i]!.len.toNat < 256 ∧ chunks[i]!.flags.toNat < 256)
    (start n : Nat) (hpos : 0 < n) (hb : start + n ≤ chunks.size) :
    (Blake3.tree.go key mode chunks start n).len.toNat < 256 ∧
    (Blake3.tree.go key mode chunks start n).flags.toNat < 256 := by
  rw [Blake3.tree.go.eq_1]
  split
  · exact hc start (by omega)
  · constructor
    · change (64 : UInt32).toNat < 256; decide
    · exact word_or_lt_256 hm (by decide)

/-- Explicit semantic contract for the 15 opaque runtime hooks in `TreeRuntime`. -/
structure TreeContract (rt : TreeRuntime) : Prop where
  domain_from_mode_exact : ∀ m : Mode,
    ∃ d : domain.Domain,
      rt.domain_from_mode m = ok d ∧
      cvWords d.key = modeKey m ∧
      u8ToWord d.flags = modeFlags m
  platform_detect_exact : rt.platform_detect = ok .detected
  platform_own_core_exact : rt.platform_own_core = ok .ownCore
  sme2_turn_take_exact : ∀ (p : platform.Platform) (sized : Bool),
    rt.sme2_turn_take p sized =
      ok { plat := if p = .ownCore then .ownCore else if sized then .sme2 else p
           granted_sme2 := (p != .ownCore) && sized }
  sme2_turn_platform_exact : ∀ t : platform.Sme2Turn,
    rt.sme2_turn_platform t = ok t.plat
  aarch64_parent_compress_exact : ∀ (key : CV) (flags : U8) (left right : CvBytes),
    ∃ out : CvBytes,
      rt.aarch64_parent_compress key flags left right = ok out ∧
      bytes out.val = c2spCompressFirst8 (cvWords key) (u8ToWord flags) left right
  cv_on_exact : ∀ (th : throughput.TreeHasher) (p : platform.Platform) (fc : U64) (inp : Slice U8),
    ∃ out : CvBytes,
      rt.cv_on th p fc inp = ok out ∧
      (bytes out.val).data.toList =
        c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags) fc.val (bytes inp.val)
  halves_on_exact : ∀ (th : throughput.TreeHasher) (p : platform.Platform) (fc : U64) (inp : Slice U8),
    ∀ half : Nat, inp.val.length = 2 * half →
      ∃ out : Std.Array CvBytes 2#usize,
        rt.halves_on th p fc inp = ok out ∧
        ∃ l r : CvBytes,
          Array.index_usize out 0#usize = ok l ∧
          Array.index_usize out 1#usize = ok r ∧
          (bytes l.val).data.toList =
            c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags) fc.val
              ((bytes inp.val).extract 0 half) ∧
          (bytes r.val).data.toList =
            c2spSubtreeCv (cvWords th.domain.key) (u8ToWord th.domain.flags) (fc.val + half / 1024)
              ((bytes inp.val).extract half (2 * half))
  hash_one_block_root_exact : ∀ (inp : Slice U8) (key : CV) (flags : U8),
    inp.val.length ≤ 64 →
    ∃ out : Hash,
      rt.hash_one_block_root inp key flags = ok out ∧
      bytes out.val = Blake3.blake3 (cvWords key) (u8ToWord flags) (bytes inp.val) 32
  hash_chunk_slice_unrolled_exact : ∀ (inp : Slice U8) (key : CV) (fc : U64) (flags extra : U8) (buf : CvBytes),
    inp.val.length ≤ 1024 →
    extra = 10#u8 →
    ∃ out : CvBytes,
      rt.hash_chunk_slice_unrolled inp key fc flags extra buf = ok out ∧
      bytes out.val = Blake3.output (Blake3.chunkNode (cvWords key) (u8ToWord flags) (bytes inp.val) fc.val) 32
  hash_two_chunks_unrolled_exact : ∀ (inp : Slice U8) (key : CV) (fc : U64) (flags : U8),
    1024 < inp.val.length → inp.val.length ≤ 2048 →
    ∃ out : Std.Array CvBytes 2#usize,
      rt.hash_two_chunks_unrolled inp key fc flags = ok out ∧
      ∃ c0 c1 : CvBytes,
        Array.index_usize out 0#usize = ok c0 ∧
        Array.index_usize out 1#usize = ok c1 ∧
        Blake3.wordsLE (bytes c0.val) 0 8 =
          (Blake3.chunkNode (cvWords key) (u8ToWord flags) ((bytes inp.val).extract 0 1024) fc.val).cv ∧
        Blake3.wordsLE (bytes c1.val) 0 8 =
          (Blake3.chunkNode (cvWords key) (u8ToWord flags) ((bytes inp.val).extract 1024 2048) (fc.val + 1)).cv
  hash_serial_on_exact : ∀ (inp : Slice U8) (key : CV) (flags : U8) (p : platform.Platform),
    ∃ out : Hash,
      rt.hash_serial_on inp key flags p = ok out ∧
      bytes out.val = Blake3.blake3 (cvWords key) (u8ToWord flags) (bytes inp.val) 32
  hasher_new_exact : ∀ (m : Mode) (hint : Option U64),
    ∃ h : incremental.Hasher,
      rt.hasher_new m hint = ok h ∧
      cvWords h.key = modeKey m ∧
      u8ToWord h.flags = modeFlags m ∧
      h.absorbed = []
  hasher_update_exact : ∀ (h : incremental.Hasher) (inp : Slice U8),
    ∃ (h' : incremental.Hasher) (back : incremental.Hasher → incremental.Hasher),
      rt.hasher_update h inp = ok (h', back) ∧
      (back h').key = h.key ∧
      (back h').flags = h.flags ∧
      (back h').absorbed = h.absorbed ++ inp.val
  hasher_finalize_xof_exact : ∀ h : incremental.Hasher,
    ∃ r : OutputReader,
      rt.hasher_finalize_xof h = ok r ∧
      r.position_within_block = 0#u8 ∧
      r.cache_valid = false ∧
      ∀ outLen : Nat,
        Blake3.output (outputToNode r.inner) outLen =
          Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) outLen

private theorem bytes_map_u8of (b : ByteArray) :
    bytes (b.data.toList.map u8of) = b := by
  cases b with
  | mk arr => simp only [bytes, map_byte_u8of]

private def nodeToOutput (n : Blake3.Node) : hasher.Output :=
  let blk := Blake3.bytesLE n.m.toList
  let hblk : blk.data.toList.length = 64 := by
    have h := bytesLE_size n.m.toList
    rw [Vector.length_toList] at h
    rw [← Array.size_eq_length_toList]; exact h
  { block := Std.Array.from (blk.data.toList.map u8of) (by rw [List.length_map]; exact hblk)
    input_chaining_value := cvFromWords n.h
    block_len := u8of n.len.toUInt8
    counter := ⟨n.t.toBitVec⟩
    flags := u8of n.flags.toUInt8
    platform := .detected }

private theorem outputToNode_nodeToOutput (n : Blake3.Node)
    (hlen : n.len.toNat < 256) (hflags : n.flags.toNat < 256) :
    outputToNode (nodeToOutput n) = n := by
  cases n with
  | mk h m t len flags =>
    unfold outputToNode nodeToOutput
    simp only [cvWords_fromWords, u8ToWord_trunc_eq len hlen, u8ToWord_trunc_eq flags hflags,
               Std.Array.from_val, bytes_map_u8of, wordsLE_bytesLE]

/-- Constructive runtime witnessing `TreeContract`. -/
@[instance_reducible]
def exampleRuntime : TreeRuntime where
  domain_from_mode m := ok { key := cvFromWords (modeKey m), flags := modeFlagsU8 m }
  platform_detect := ok .detected
  platform_own_core := ok .ownCore
  sme2_turn_take p sized :=
    ok { plat := if p = .ownCore then .ownCore else if sized then .sme2 else p
         granted_sme2 := (p != .ownCore) && sized }
  sme2_turn_platform t := ok t.plat
  aarch64_parent_compress key flags left right :=
    let out := c2spCompressFirst8 (cvWords key) (u8ToWord flags) left right
    ok (digestOf out (c2spCompressFirst8_size _ _ _ _))
  cv_on th _ fc inp :=
    let v := (c2spSubtreeNode (cvWords th.domain.key) (u8ToWord th.domain.flags) fc.val (bytes inp.val)).cv
    ok (Std.Array.from ((cvBytesOf v).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl))
  halves_on th _ fc inp :=
    let half := inp.val.length / 2
    let vl := (c2spSubtreeNode (cvWords th.domain.key) (u8ToWord th.domain.flags) fc.val
      ((bytes inp.val).extract 0 half)).cv
    let vr := (c2spSubtreeNode (cvWords th.domain.key) (u8ToWord th.domain.flags) (fc.val + half / 1024)
      ((bytes inp.val).extract half (2 * half))).cv
    let al : CvBytes := Std.Array.from ((cvBytesOf vl).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl)
    let ar : CvBytes := Std.Array.from ((cvBytesOf vr).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl)
    ok (Std.Array.make 2#usize [al, ar])
  hash_one_block_root inp key flags :=
    let out := Blake3.blake3 (cvWords key) (u8ToWord flags) (bytes inp.val) 32
    ok (digestOf out (blake3_size_32 _ _ _))
  hash_chunk_slice_unrolled inp key fc flags _ _ :=
    let n := Blake3.chunkNode (cvWords key) (u8ToWord flags) (bytes inp.val) fc.val
    ok (digestOf (Blake3.output n 32) (output_size_32 n))
  hash_two_chunks_unrolled inp key fc flags :=
    let c0 := (Blake3.chunkNode (cvWords key) (u8ToWord flags) ((bytes inp.val).extract 0 1024) fc.val).cv
    let c1 := (Blake3.chunkNode (cvWords key) (u8ToWord flags) ((bytes inp.val).extract 1024 2048) (fc.val + 1)).cv
    let a0 : CvBytes := Std.Array.from ((cvBytesOf c0).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl)
    let a1 : CvBytes := Std.Array.from ((cvBytesOf c1).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl)
    ok (Std.Array.make 2#usize [a0, a1])
  hash_serial_on inp key flags _ :=
    let out := Blake3.blake3 (cvWords key) (u8ToWord flags) (bytes inp.val) 32
    ok (digestOf out (blake3_size_32 _ _ _))
  hasher_new m _ := ok { key := cvFromWords (modeKey m), flags := modeFlagsU8 m, absorbed := [] }
  hasher_update h inp := ok ({ h with absorbed := h.absorbed ++ inp.val }, fun h' => h')
  hasher_finalize_xof h :=
    let n := c2spSubtreeNode (cvWords h.key) (u8ToWord h.flags) 0 (bytes h.absorbed)
    ok { inner := nodeToOutput n
         position_within_block := 0#u8
         cached_block := Std.Array.repeat 64#usize 0#u8
         cache_valid := false }

private theorem u8ToWord_lt_256 (x : U8) : (u8ToWord x).toNat < 256 := by
  change (BitVec.setWidth 32 x.bv).toNat < 256
  rw [BitVec.toNat_setWidth]
  have hx : x.bv.toNat < 2 ^ 8 := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- **Theorem (`TreeVerify.runtime_consistent`):** `TreeContract` is constructively satisfiable. -/
theorem runtime_consistent : ∃ rt : TreeRuntime, TreeContract rt := by
  refine ⟨exampleRuntime, ⟨?_, rfl, rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro m; exact ⟨_, rfl, cvWords_fromWords _, u8ToWord_modeFlagsU8 m⟩
  · intro key flags left right
    exact ⟨_, rfl, bytes_digestOf _ _⟩
  · intro th p fc inp
    refine ⟨_, rfl, ?_⟩
    simp only [bytes, Std.Array.from_val, List.toList_toArray, map_byte_u8of, c2spSubtreeCv]
  · intro th p fc inp half hlen
    have hdiv : inp.val.length / 2 = half := by omega
    refine ⟨_, rfl, _, _, rfl, rfl, ?_, ?_⟩
    · simp only [hdiv, bytes, Std.Array.from_val, List.toList_toArray, map_byte_u8of, c2spSubtreeCv]
    · simp only [hdiv, bytes, Std.Array.from_val, List.toList_toArray, map_byte_u8of, c2spSubtreeCv]
  · intro inp key flags _; exact ⟨_, rfl, bytes_digestOf _ _⟩
  · intro inp key fc flags extra buf _ _; exact ⟨_, rfl, bytes_digestOf _ _⟩
  · intro inp key fc flags _ _
    refine ⟨_, rfl, _, _, rfl, rfl, ?_, ?_⟩
    · simp only [Std.Array.from_val, cvBytesOf, bytes_map_u8of, wordsLE_bytesLE]
    · simp only [Std.Array.from_val, cvBytesOf, bytes_map_u8of, wordsLE_bytesLE]
  · intro inp key flags p; exact ⟨_, rfl, bytes_digestOf _ _⟩
  · intro m hint; exact ⟨_, rfl, cvWords_fromWords _, u8ToWord_modeFlagsU8 m, rfl⟩
  · intro h inp; exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  · intro h
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro outLen
    set key := cvWords h.key
    set mode := u8ToWord h.flags
    set msg := bytes h.absorbed
    set count := max 1 ((msg.size + 1023) / 1024)
    set chunks := (Array.range count).map fun i =>
      Blake3.chunkNode key mode (msg.extract (1024 * i) (1024 * (i + 1))) (0 + i)
    have hbd : (Blake3.tree key mode chunks).len.toNat < 256 ∧
        (Blake3.tree key mode chunks).flags.toNat < 256 := by
      apply node_bounds_of_tree key mode (u8ToWord_lt_256 h.flags) chunks
      · intro i hi
        have hi' : i < count := by simpa [chunks, Array.size_map, Array.size_range] using hi
        have hget : chunks[i]! = Blake3.chunkNode key mode (msg.extract (1024 * i) (1024 * (i + 1))) (0 + i) := by
          simp [chunks, hi', Array.size_range]
        rw [hget]
        apply node_bounds_of_chunk key mode (u8ToWord_lt_256 h.flags)
        simp only [ByteArray.size, ByteArray.data_extract, Array.size_extract]; omega
      · simp [chunks, Array.size_map, Array.size_range, count]
      · simp [chunks]
    have hnode : outputToNode (nodeToOutput (c2spSubtreeNode key mode 0 msg)) =
        c2spSubtreeNode key mode 0 msg := outputToNode_nodeToOutput _ hbd.1 hbd.2
    rw [hnode]
    unfold c2spSubtreeNode Blake3.blake3
    simp only [Nat.zero_add]

/-! ### Dual-profile (`dev` + `release`) wrapping arithmetic lemmas -/

theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem wrapSub {ty : UScalarTy} (a b c : UScalar ty) (hge : b.val ≤ a.val)
    (h : c.val = a.val - b.val) : UScalar.wrapping_sub a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_sub_val_eq]
  have hb : b.val < UScalar.size ty := by rw [UScalar.size]; exact b.hBounds
  have hlt : a.val - b.val < UScalar.size ty := by rw [← h, UScalar.size]; exact c.hBounds
  have hrew : a.val + (UScalar.size ty - b.val) = UScalar.size ty + (a.val - b.val) := by omega
  rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, h]

theorem wrapMul {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem add_u32_both (a b : U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ c : U32, (a + b = ok c ∧ Std.U32.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  have hm : UScalar.max .U32 = 2 ^ 32 - 1 := by rw [UScalar.max, UScalarTy.U32_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [hm]; omega))
  exact ⟨c, ⟨hok, wrapAdd a b c hv, rfl⟩, hv⟩

theorem sub_u32_both (a b : U32) (h : b.val ≤ a.val) :
    ∃ c : U32, (a - b = ok c ∧ Std.U32.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv, rfl⟩, hv⟩

theorem add_u64_both (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ c : U64, (a + b = ok c ∧ Std.U64.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by rw [UScalar.max, UScalarTy.U64_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [hm]; omega))
  exact ⟨c, ⟨hok, wrapAdd a b c hv, rfl⟩, hv⟩

theorem sub_u64_both (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, (a - b = ok c ∧ Std.U64.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv, rfl⟩, hv⟩

theorem mul_u64_both (a b : U64) (h : a.val * b.val < 2 ^ 64) :
    ∃ c : U64, (a * b = ok c ∧ Std.U64.wrapping_mul a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val * b.val := by
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by rw [UScalar.max, UScalarTy.U64_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) (by rw [hm]; omega))
  exact ⟨c, ⟨hok, wrapMul a b c hv, rfl⟩, hv⟩

theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a * b = ok c ∧ Std.Usize.wrapping_mul a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val * b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapMul a b c hv, rfl⟩, hv⟩

theorem shl_u64_both (a : U64) (s : U32) (hs : s.val < 64) :
    ∃ c : U64, (a <<< s = ok c ∧ Std.U64.wrapping_shl a s = c ∧ Std.lift c = ok c) ∧
      c.val = (a.val * 2 ^ s.val) % 2 ^ 64 := by
  obtain ⟨c, hok, hv, hbv⟩ := Checked.succeeds (U64.ShiftLeft_spec a s hs)
  refine ⟨c, ⟨hok, Checked.wrapShift a s c hs hbv, rfl⟩, ?_⟩
  rw [hv, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]

theorem shr_u64_both (a : U64) (s : U32) (hs : s.val < 64) :
    ∃ c : U64, (a >>> s = ok c ∧ Std.U64.wrapping_shr a s = c ∧ Std.lift c = ok c) ∧
      c.val = a.val / 2 ^ s.val := by
  obtain ⟨c, hok, hv, hbv⟩ := Checked.succeeds (U64.ShiftRight_spec a s hs)
  have hw : Std.U64.wrapping_shr a s = c := by
    apply UScalar.eq_of_val_eq
    change (Std.U64.wrapping_shr a s).bv.toNat = c.bv.toNat
    rw [U64.wrapping_shr_bv_eq, Nat.mod_eq_of_lt hs, hbv]; rfl
  refine ⟨c, ⟨hok, hw, rfl⟩, ?_⟩
  rw [hv, Nat.shiftRight_eq_div_pow]

end TreeVerify
