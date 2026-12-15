import ScalarCompress
import Walk.Codec

/-! Kernel dispatch contracts and `hasher.le_bytes` encoding for the streaming
    `ChunkState` + `Output` + `OutputReader` verification suite. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api Checked
namespace Stream
open OneBlock

/-- 8-word compressed output (low 8 words of C2SP `BLAKE3_COMPRESS`). -/
def compressed (cv : CV) (b : Block) (t : U64) (n f : Nat) : CV :=
  rust (Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv) (Blake3.wordsLE (bytes b.val) 0 16)
    t.val.toUInt64 n.toUInt32 f.toUInt32))

/-- 64-byte full XOF block output of C2SP `BLAKE3_COMPRESS`. -/
def xofBlockBytes (h : Vector Blake3.Word 8) (m : Vector Blake3.Word 16)
    (t : Nat) (len flags : Blake3.Word) : List UInt8 :=
  (Blake3.bytesLE (Blake3.BLAKE3_COMPRESS h m t.toUInt64 len flags).toList).data.toList

theorem xofBlockBytes_length (h : Vector Blake3.Word 8) (m : Vector Blake3.Word 16)
    (t : Nat) (len flags : Blake3.Word) :
    (xofBlockBytes h m t len flags).length = 64 := by
  unfold xofBlockBytes Blake3.bytesLE
  rw [List.toList_toArray]
  have he := Walk.encodedLength (Blake3.BLAKE3_COMPRESS h m t.toUInt64 len flags).toList
  rw [Vector.length_toList] at he
  exact he

def packBlock (xs : List UInt8) (hlen : xs.length = 64) : Block :=
  .from (xs.map fun u => ⟨u.toBitVec⟩) (by rw [List.length_map, hlen]; rfl)

theorem packBlock_bytes (xs : List UInt8) (hlen : xs.length = 64) :
    (packBlock xs hlen).val.map byte = xs := by
  simp [packBlock, byte, Function.comp_def]

def xofBlock (cv : CV) (b : Block) (t : Nat) (n f : Nat) : Block :=
  packBlock
    (xofBlockBytes (words cv) (Blake3.wordsLE (bytes b.val) 0 16) t n.toUInt32 f.toUInt32)
    (xofBlockBytes_length _ _ _ _ _)

/-- Zero-padding above byte 32 (required for the Zen-5 pure-Rust scalar compressor). -/
def zeroTail (b : Block) : Prop :=
  ∀ j : Nat, 32 ≤ j → (hj : j < 64) → b.val[j]'(by rw [b.property, lit]; exact hj) = 0#u8

/-- C2SP 64-byte XOF blocks concatenated from counter `t0` for `cnt` blocks. -/
def xofBlocks (h : Vector Blake3.Word 8) (m : Vector Blake3.Word 16)
    (t0 cnt : Nat) (len flags : Blake3.Word) : List UInt8 :=
  ((List.range cnt).map fun i => xofBlockBytes h m (t0 + i) len flags).flatten

theorem xofBlocks_length (h : Vector Blake3.Word 8) (m : Vector Blake3.Word 16)
    (t0 cnt : Nat) (len flags : Blake3.Word) :
    (xofBlocks h m t0 cnt len flags).length = 64 * cnt := by
  unfold xofBlocks
  rw [List.length_flatten, List.map_map]
  have hmap : List.map (List.length ∘ fun i => xofBlockBytes h m (t0 + i) len flags) (List.range cnt)
      = List.replicate cnt 64 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [Function.comp_def, xofBlockBytes_length]
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Native x86-64 single-block compression premise (`prove_x86.py`). -/
def C1 (host : Runtime) : Prop :=
  (∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8), n.val ≤ 64 →
    host.sse41 cv b n t f = ok (compressed cv b t n.val f.val)) ∧
  (∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8), n.val ≤ 64 →
    host.avx512 cv b n t f = ok (compressed cv b t n.val f.val)) ∧
  (∃ w : Bool, host.wide = ok w)

/-- Native x86-64 XOF single-block and multi-block kernel premise (`prove_x86.py`,
    `prove_output.py`, `prove_output8.py`). -/
def C_xof (host : Runtime) : Prop :=
  (∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8), n.val ≤ 64 →
    host.sse41_xof cv b n t f = ok (xofBlock cv b t.val n.val f.val)) ∧
  (∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8), n.val ≤ 64 →
    host.avx512_xof cv b n t f = ok (xofBlock cv b t.val n.val f.val)) ∧
  (∀ (p : platform.Platform) (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8) (out : Slice U8),
    n.val ≤ 64 → out.val.length % 64 = 0 → t.val + out.val.length / 64 ≤ 2^58 →
    ∃ out', host.xof_many p cv b n t f out = ok out' ∧
      out'.val.length = out.val.length ∧
      out'.val.map byte =
        xofBlocks (words cv) (Blake3.wordsLE (bytes b.val) 0 16) t.val (out.val.length / 64)
          n.val.toUInt32 f.val.toUInt32)

/-- Witness proving `C1` and `C_xof` are jointly satisfiable. -/
abbrev exampleHost (w : Bool := true) : Runtime where
  sse41 cv b n t f := ok (compressed cv b t n.val f.val)
  avx512 cv b n t f := ok (compressed cv b t n.val f.val)
  sse41_xof cv b n t f := ok (xofBlock cv b t.val n.val f.val)
  avx512_xof cv b n t f := ok (xofBlock cv b t.val n.val f.val)
  xof_many _ cv b n t f out :=
    if h : out.val.length % 64 = 0 then
      let xs := xofBlocks (words cv) (Blake3.wordsLE (bytes b.val) 0 16) t.val
        (out.val.length / 64) n.val.toUInt32 f.val.toUInt32
      have hl : (xs.map fun u => (⟨u.toBitVec⟩ : U8)).length = out.val.length := by
        rw [List.length_map, xofBlocks_length]; omega
      ok (.from (xs.map fun u => ⟨u.toBitVec⟩) (by rw [hl]; exact out.property))
    else fail .panic
  wide := ok w

theorem small_usize {n : Nat} (h : n < 2^32) : n < 2^UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  have : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) this)

theorem host_consistent : C1 (exampleHost true) ∧ C_xof (exampleHost true) := by
  refine ⟨⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ⟨true, rfl⟩⟩,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro p cv b n t f out _ hmod _
  let xs := xofBlocks (words cv) (Blake3.wordsLE (bytes b.val) 0 16) t.val
    (out.val.length / 64) n.val.toUInt32 f.val.toUInt32
  have hl : (xs.map fun u => (⟨u.toBitVec⟩ : U8)).length = out.val.length := by
    rw [List.length_map, xofBlocks_length]; omega
  refine ⟨.from (xs.map fun u => ⟨u.toBitVec⟩) (by rw [hl]; exact out.property), dite_eq_left hmod, ?_, ?_⟩
  · simpa [Slice.from_val] using hl
  · simp [Slice.from_val, byte, Function.comp_def, xs]

section Host
variable [host : Runtime]

theorem compress_raw_ok (native : C1 host) (p : platform.Platform) (cv : CV) (b : Block)
    (n : U8) (t : U64) (f : U8) (hn : n.val ≤ 64) (hz : n.val ≤ 32 → zeroTail b) :
    p.compress_in_place_raw cv b n t f = ok (compressed cv b t n.val f.val) := by
  obtain ⟨hsse, havx, ⟨w, hw⟩⟩ := native
  cases p
  · exact hsse cv b n t f hn
  · exact hsse cv b n t f hn
  · simp only [platform.Platform.compress_in_place_raw, platform.wide_avx512, hw, bind_ok]
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte, avx512.compress_in_place]
      exact havx cv b n t f hn
    · simp only [↓reduceIte]
      by_cases hle : n ≤ 32#u8
      · simp only [hle, ↓reduceIte]
        have hn32 : n.val ≤ 32 := by simpa [UScalar.le_equiv] using hle
        exact X86Scalar.compress_eq cv b n t f (hz hn32)
      · simp only [hle, ↓reduceIte, avx512.compress_in_place]
        exact havx cv b n t f hn

theorem compress_ok (native : C1 host) (p : platform.Platform) (cv : CV) (b : Block)
    (n : U8) (t : U64) (f : U8) (hn : n.val ≤ 64) (hz : n.val ≤ 32 → zeroTail b) :
    p.compress_in_place cv b n t f = ok (compressed cv b t n.val f.val) := by
  have check : core.convert.num.FromUsizeU8.from n ≤ BLOCK_LEN := by
    rw [UScalar.le_equiv, BLOCK_LEN, lit]
    change (UScalar.cast .Usize n).val ≤ 64
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]; exact hn
  simp only [platform.Platform.compress_in_place, Std.lift, bind_ok, massert, check, ↓reduceIte,
    trace.counted]
  exact compress_raw_ok native p cv b n t f hn hz

theorem compress_xof_ok (xof : C_xof host) (p : platform.Platform) (cv : CV) (b : Block)
    (n : U8) (t : U64) (f : U8) (hn : n.val ≤ 64) :
    p.compress_xof cv b n t f = ok (xofBlock cv b t.val n.val f.val) := by
  have check : core.convert.num.FromUsizeU8.from n ≤ BLOCK_LEN := by
    rw [UScalar.le_equiv, BLOCK_LEN, lit]
    change (UScalar.cast .Usize n).val ≤ 64
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (small_usize (by omega))]; exact hn
  obtain ⟨hsse, havx, _⟩ := xof
  cases p <;>
    simp only [platform.Platform.compress_xof, Std.lift, bind_ok, massert, check, ↓reduceIte,
      sse41.compress_xof, avx512.compress_xof]
  · exact hsse cv b n t f hn
  · exact hsse cv b n t f hn
  · exact havx cv b n t f hn

theorem compress_xof_too_long (p : platform.Platform) (cv : CV) (b : Block)
    (n : U8) (t : U64) (f : U8) (hn : 64 < n.val) :
    p.compress_xof cv b n t f = fail .assertionFailure := by
  have check : ¬ (n.val ≤ (BLOCK_LEN : Usize).val) := by rw [BLOCK_LEN, lit]; omega
  simp [platform.Platform.compress_xof, Std.lift, massert, check]
end Host

/-! Direct proof of `hasher.le_bytes` (same 8-word little-endian zip pattern as `Encode.lean`). -/
section LeBytes
abbrev Pair := core.iter.adapters.zip.Zip (core.slice.iter.ChunksExactMut U8) (core.slice.iter.Iter U32)

private def it (out : S U8) (cv : CV) (k : Nat) : Pair := ⟨⟨out, 4, 4 * k⟩, ⟨cv.to_slice, k⟩⟩
private def put (k : Nat) (w : U32) (z : Pair) : Pair :=
  { z with fst := { z.fst with buf := z.fst.buf.setSlice! (4 * k) (core.num.U32.to_le_bytes w).val } }

private theorem step (out : S U8) (cv : CV) (k : Nat) (hk : k < cv.val.length)
    (space : 4 * k + 4 ≤ out.val.length) (back : Pair → Pair) :
    hasher.le_bytes_loop.body (it out cv k) back =
      ok (cont (it out cv (k + 1), fun z => back (put k cv.val[k] z))) := by
  have hi : k < cv.to_slice.len.val := by simpa using hk
  have cp := copy (Chunks.view out (4 * k) 4) (core.num.U32.to_le_bytes (cv.to_slice[k]'hi)).to_slice
    (by simp [Chunks.view]; omega)
  simp only [hasher.le_bytes_loop.body, it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    space, ↓reduceIte, core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte, bind_ok,
    uncurry_apply_pair, Std.lift, Option.map_some]
  erw [cp, bind_ok, Slice.getElem_Nat_eq cv.to_slice k hi]
  simp only [put, Nat.mul_succ, Std.Array.val_to_slice]

private theorem last (out : S U8) (cv : CV) (k : Nat) (h : out.val.length = 4 * k) (back : Pair → Pair) :
    hasher.le_bytes_loop.body (it out cv k) back = ok (done (back (it out cv k))) := by
  have no : ¬ 4 * k + 4 ≤ out.val.length := by omega
  simp only [hasher.le_bytes_loop.body, it,
    actual_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    no, ↓reduceIte, bind_ok, uncurry_apply_pair]

private theorem write (s : S U8) (i : Nat) (x : Four) (h : i + 4 ≤ s.val.length) :
    (s.setSlice! i x.val).val.drop i = x.val ++ s.val.drop (i + 4) := by
  rw [Slice.setSlice!_val, List.setSlice!, x.property, lit, Nat.min_eq_left (by omega),
    List.take_of_length_le (show x.val.length ≤ 4 by simp), List.append_assoc,
    List.drop_left' (by rw [List.length_take]; omega)]

private theorem loopFrom (out : S U8) (cv : CV) (len : out.val.length = 32)
    (r k : Nat) (h : k + r = 8) (back : Pair → Pair) :
    ∃ z, hasher.le_bytes_loop (it out cv k) back = ok (back z) ∧
      z.fst.buf.val.length = 32 ∧ (z.fst.buf.val.drop (4 * k)).map byte =
        (((cv.val.drop k).take r).map as32).flatMap octets := by
  induction r generalizing k back with
  | zero =>
    have hk : k = 8 := by omega
    subst hk
    refine ⟨it out cv 8, ?_, len, ?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; simp only [last out cv 8 len, bind_ok]
    · simp [it, List.drop_eq_nil_of_le (Nat.le_of_eq len)]
  | succ r ih =>
    have hk : k < cv.val.length := by simp; omega
    obtain ⟨z, run, l, post⟩ := ih (k + 1) (by omega) (fun e => back (put k cv.val[k] e))
    refine ⟨put k cv.val[k] z, ?_, ?_, ?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; simp only [step out cv k hk (by omega), bind_ok]; exact run
    · simp [put, l]
    · rw [Nat.mul_succ] at post
      simp only [put, write z.fst.buf (4 * k) (core.num.U32.to_le_bytes cv.val[k]) (by omega),
        List.map_append, encode, post,
        List.drop_eq_getElem_cons hk, List.take_succ_cons, List.map_cons, List.flatMap_cons]

theorem le_bytes_ok (cv : CV) :
    hasher.le_bytes cv = ok (Walk.pack (words cv)) := by
  let init := Std.Array.repeat 32#usize 0#u8
  obtain ⟨z, run, l, post⟩ := loopFrom init.to_slice cv (by simp [init]) 8 0 rfl id
  have eqRun : hasher.le_bytes cv = ok (init.from_slice z.fst.buf) := by
    change hasher.le_bytes_loop ⟨⟨init.to_slice, 4, 0⟩, ⟨cv.to_slice, 0⟩⟩ (fun z => z) = ok z at run
    simp only [hasher.le_bytes, Std.lift, Std.Array.to_slice_mut, core.slice.Slice.chunks_exact_mut,
      lit, show ¬ (4 : Nat) = 0 by decide, ↓reduceIte, bind_ok, uncurry_apply_pair,
      actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    rw [show init = Std.Array.repeat 32#usize 0#u8 from rfl] at run
    erw [run, bind_ok]
  rw [eqRun]
  apply congrArg ok; apply Std.Array.ext
  apply (List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
  rw [Std.Array.from_slice_val _ _ (l.trans (by simp)), Walk.packed,
    Blake3.bytesLE, List.toList_toArray, words_list]
  change (z.fst.buf.val.map byte) = (cv.val.map as32).flatMap octets
  simpa [List.take_of_length_le] using post
end LeBytes

/-! Shared polymorphic arithmetic and slice helpers for `Chunk.lean` and `Xof.lean`,
    valid identically in both `dev` (checked) and `release` (wrapping) profiles. -/
section SharedHelpers

theorem add_exact {t : UScalarTy} (a b : UScalar t) (h : a.val + b.val < 2^t.numBits) :
    a + b = ok (word (a.val + b.val)) ∧ UScalar.wrapping_add a b = word (a.val + b.val) := by
  obtain ⟨z, hrun, hval⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [UScalar.max]; omega))
  have hz : z = word (a.val + b.val) := UScalar.eq_of_val_eq (by rw [hval, wval h])
  subst hz
  refine ⟨hrun, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, UScalar.size, Nat.mod_eq_of_lt h, wval h]

theorem sub_exact {t : UScalarTy} (a b : UScalar t) (h : b.val ≤ a.val) :
    a - b = ok (word (a.val - b.val)) ∧ UScalar.wrapping_sub a b = word (a.val - b.val) := by
  have hlt : a.val - b.val < 2^t.numBits := lt_of_le_of_lt (Nat.sub_le _ _) a.hBounds
  obtain ⟨z, hrun, hval, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  have hz : z = word (a.val - b.val) := UScalar.eq_of_val_eq (by rw [hval, wval hlt])
  subst hz
  exact ⟨hrun, wrapSub a b (word (a.val - b.val)) h (wval hlt)⟩

theorem mul_exact {t : UScalarTy} (a b : UScalar t) (h : a.val * b.val < 2^t.numBits) :
    a * b = ok (word (a.val * b.val)) ∧ UScalar.wrapping_mul a b = word (a.val * b.val) := by
  obtain ⟨z, hrun, hval⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) (by rw [UScalar.max]; omega))
  have hz : z = word (a.val * b.val) := UScalar.eq_of_val_eq (by rw [hval, wval h])
  subst hz
  refine ⟨hrun, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, UScalar.size, Nat.mod_eq_of_lt h, wval h]

theorem add_u8 (a b : U8) (h : a.val + b.val < 2^UScalarTy.U8.numBits) :
    a + b = ok (word (a.val + b.val)) ∧ U8.wrapping_add a b = word (a.val + b.val) ∧
      Std.lift (word (a.val + b.val) : U8) = ok (word (a.val + b.val)) :=
  ⟨(add_exact a b h).1, (add_exact a b h).2, rfl⟩
theorem add_u64 (a b : U64) (h : a.val + b.val < 2^UScalarTy.U64.numBits) :
    a + b = ok (word (a.val + b.val)) ∧ U64.wrapping_add a b = word (a.val + b.val) ∧
      Std.lift (word (a.val + b.val) : U64) = ok (word (a.val + b.val)) :=
  ⟨(add_exact a b h).1, (add_exact a b h).2, rfl⟩
theorem add_usize (a b : Usize) (h : a.val + b.val < 2^UScalarTy.Usize.numBits) :
    a + b = ok (word (a.val + b.val)) ∧ Usize.wrapping_add a b = word (a.val + b.val) ∧
      Std.lift (word (a.val + b.val) : Usize) = ok (word (a.val + b.val)) :=
  ⟨(add_exact a b h).1, (add_exact a b h).2, rfl⟩
theorem sub_u64 (a b : U64) (h : b.val ≤ a.val) :
    a - b = ok (word (a.val - b.val)) ∧ U64.wrapping_sub a b = word (a.val - b.val) ∧
      Std.lift (word (a.val - b.val) : U64) = ok (word (a.val - b.val)) :=
  ⟨(sub_exact a b h).1, (sub_exact a b h).2, rfl⟩
theorem sub_usize (a b : Usize) (h : b.val ≤ a.val) :
    a - b = ok (word (a.val - b.val)) ∧ Usize.wrapping_sub a b = word (a.val - b.val) ∧
      Std.lift (word (a.val - b.val) : Usize) = ok (word (a.val - b.val)) :=
  ⟨(sub_exact a b h).1, (sub_exact a b h).2, rfl⟩
theorem sub_u32 (a b : U32) (h : b.val ≤ a.val) :
    a - b = ok (word (a.val - b.val)) ∧ U32.wrapping_sub a b = word (a.val - b.val) ∧
      Std.lift (word (a.val - b.val) : U32) = ok (word (a.val - b.val)) :=
  ⟨(sub_exact a b h).1, (sub_exact a b h).2, rfl⟩
theorem mul_u8 (a b : U8) (h : a.val * b.val < 2^UScalarTy.U8.numBits) :
    a * b = ok (word (a.val * b.val)) ∧ U8.wrapping_mul a b = word (a.val * b.val) ∧
      Std.lift (word (a.val * b.val) : U8) = ok (word (a.val * b.val)) :=
  ⟨(mul_exact a b h).1, (mul_exact a b h).2, rfl⟩
theorem mul_u64 (a b : U64) (h : a.val * b.val < 2^UScalarTy.U64.numBits) :
    a * b = ok (word (a.val * b.val)) ∧ U64.wrapping_mul a b = word (a.val * b.val) ∧
      Std.lift (word (a.val * b.val) : U64) = ok (word (a.val * b.val)) :=
  ⟨(mul_exact a b h).1, (mul_exact a b h).2, rfl⟩
theorem mul_usize (a b : Usize) (h : a.val * b.val < 2^UScalarTy.Usize.numBits) :
    a * b = ok (word (a.val * b.val)) ∧ Usize.wrapping_mul a b = word (a.val * b.val) ∧
      Std.lift (word (a.val * b.val) : Usize) = ok (word (a.val * b.val)) :=
  ⟨(mul_exact a b h).1, (mul_exact a b h).2, rfl⟩

theorem div_exact {t : UScalarTy} (a b : UScalar t) (h : b.val ≠ 0) :
    a / b = ok (word (a.val / b.val)) := by
  obtain ⟨z, hrun, hval⟩ := UScalar.div_spec a h
  have hlt : a.val / b.val < 2^t.numBits := lt_of_le_of_lt (Nat.div_le_self _ _) a.hBounds
  have hz : z = word (a.val / b.val) := UScalar.eq_of_val_eq (by rw [hval, wval hlt])
  rwa [hz] at hrun

theorem rem_exact {t : UScalarTy} (a b : UScalar t) (h : b.val ≠ 0) :
    a % b = ok (word (a.val % b.val)) := by
  obtain ⟨z, hrun, hval⟩ := Checked.succeeds (UScalar.rem_spec (x := a) (y := b) h)
  have hlt : a.val % b.val < 2^t.numBits := lt_of_le_of_lt (Nat.mod_le _ _) a.hBounds
  have hz : z = word (a.val % b.val) := UScalar.eq_of_val_eq (by rw [hval, wval hlt])
  rwa [hz] at hrun

theorem u8_from_usize (x : Usize) (h : x.val ≤ 64) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Ok (word x.val)) := by
  have hm : x.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
  have ht : x.val < 2^UScalarTy.U8.numBits := by rw [UScalarTy.U8_numBits_eq]; omega
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    hm, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, wval ht, Nat.mod_eq_of_lt ht]

theorem u8_from_u64 (x : U64) (h : x.val < 64) :
    U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok (word x.val)) := by
  have hm : x.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
  have ht : x.val < 2^UScalarTy.U8.numBits := by rw [UScalarTy.U8_numBits_eq]; omega
  simp only [U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
    hm, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, wval ht, Nat.mod_eq_of_lt ht]

theorem u8_or_toUInt32 (a b : U8) :
    (a ||| b).val.toUInt32 = (a.val.toUInt32 ||| b.val.toUInt32) := by
  apply UInt32.toNat_inj.mp
  have h (x : U8) : x.val.toUInt32.toNat = x.val := by
    have hx : x.val < 256 := by simpa [UScalarTy.U8_numBits_eq] using x.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h, UScalar.val_or, UInt32.toNat_or, h, h]

theorem slice_take_spec {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨n⟩ = ok s1 ∧
      s1.val = s.val.take n.val ∧ s1.val.length = n.val := by
  obtain ⟨s1, hrun, hval, hlen⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ s (by simpa [Slice.length] using h))
  refine ⟨s1, hrun, ?_, by simpa [Slice.length] using hlen⟩
  rw [hval, List.slice, List.drop_zero, Nat.sub_zero]

theorem slice_drop_spec {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨n⟩ = ok s1 ∧
      s1.val = s.val.drop n.val ∧ s1.val.length = s.val.length - n.val := by
  obtain ⟨s1, hrun, hval, hlen⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ s (by simpa [Slice.length] using h))
  exact ⟨s1, hrun, hval, by simpa [Slice.length] using hlen⟩

theorem array_drop_spec {T : Type} {N : Usize} (a : Std.Array T N) (n : Usize) (h : n.val ≤ N.val) :
    ∃ s1, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a ⟨n⟩ = ok s1 ∧
      s1.val = a.val.drop n.val ∧ s1.val.length = N.val - n.val := by
  obtain ⟨s1, hrun, hval, hlen⟩ := slice_drop_spec a.to_slice n (by simpa using h)
  exact ⟨s1, hrun, by simpa using hval, by simpa using hlen⟩

theorem array_range_mut_spec {T : Type} {N : Usize} [Inhabited T] (a : Std.Array T N)
    (lo hi : Usize) (h0 : lo.val ≤ hi.val) (h1 : hi.val ≤ N.val) :
    ∃ (s : Slice T) (back : Slice T → Std.Array T N),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice T)) a ⟨lo, hi⟩ = ok (s, back) ∧
      s.val.length = hi.val - lo.val ∧
      ∀ s', (back s').val = a.val.setSlice! lo.val s'.val := by
  obtain ⟨⟨s, back⟩, hrun, _, hlen, hback⟩ := Checked.succeeds
    (Std.Array.index_mut_SliceIndexRangeUsizeSlice.step a ⟨lo, hi⟩
      ((UScalar.le_equiv _ _).mpr h0) ((UScalar.le_equiv _ _).mpr h1))
  exact ⟨s, back, hrun, by simpa [Slice.length] using hlen, hback⟩

theorem slice_len_lt_pow {T : Type} (s : Slice T) : s.val.length < 2^UScalarTy.Usize.numBits := by
  simpa [Slice.len] using s.len.hBounds

theorem slice_len_lt_u64 {T : Type} (s : Slice T) : s.val.length < 2^64 := by
  have h1 := slice_len_lt_pow s
  rw [UScalarTy.Usize_numBits_eq] at h1
  have h2 : System.Platform.numBits ≤ 64 := by cases System.Platform.numBits_eq <;> omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

end SharedHelpers

end Stream
