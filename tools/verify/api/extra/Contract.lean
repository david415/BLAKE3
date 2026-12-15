import Blake3
import Checked
import Api.Funs

/-! Shared contracts, C2SP bridges, dual-profile (`dev` + `release`) wrapping
    arithmetic helpers, and constructive consistency witness for
    `tools/verify/api/extra/`. -/
open Aeneas Aeneas.Std Result extra_api Checked
namespace ExtraVerify

abbrev CV := Std.Array U32 8#usize
abbrev CvBytes := Std.Array U8 32#usize

def byte (x : U8) : UInt8 := UInt8.ofBitVec x.bv
def u8of (x : UInt8) : U8 := ⟨x.toBitVec⟩
def word (x : U32) : Blake3.Word := UInt32.ofBitVec x.bv
def u32of (x : Blake3.Word) : U32 := ⟨x.toBitVec⟩

theorem u8of_byte (x : U8) : u8of (byte x) = x := by cases x; rfl
theorem byte_u8of (x : UInt8) : byte (u8of x) = x := by cases x; rfl
theorem map_byte_u8of (l : List UInt8) : (l.map u8of).map byte = l := by
  induction l with | nil => rfl | cons h t ih => simp [byte_u8of, ih]
theorem word_u32of (x : Blake3.Word) : word (u32of x) = x := by cases x; rfl

def bytes (l : List U8) : ByteArray := ⟨(l.map byte).toArray⟩

def cvWords (c : CV) : Vector Blake3.Word 8 :=
  ⟨(c.val.map word).toArray, by rw [List.size_toArray, List.length_map, c.property]; rfl⟩

def cvFromWords (v : Vector Blake3.Word 8) : CV :=
  Std.Array.from (v.toList.map u32of) (by rw [List.length_map, Vector.length_toList]; rfl)

theorem cvWords_fromWords (v : Vector Blake3.Word 8) : cvWords (cvFromWords v) = v := by
  apply Vector.ext; intro i hi
  simp only [cvWords, cvFromWords, Std.Array.from_val, List.map_map, Vector.getElem_mk,
             List.getElem_toArray, List.getElem_map, Function.comp_apply, word_u32of,
             Vector.getElem_toList]

def cvBytesOf (v : Vector Blake3.Word 8) : List UInt8 :=
  (Blake3.bytesLE v.toList).data.toList

theorem cvBytesOf_len (v : Vector Blake3.Word 8) : (cvBytesOf v).length = 32 := by
  unfold cvBytesOf Blake3.bytesLE
  rw [List.toList_toArray, List.length_flatMap]
  have hsum : ∀ l : List Blake3.Word,
      (l.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
      4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 4 + 4 * t.length = 4 * (t.length + 1); omega
  rw [hsum, Vector.length_toList]

def digestOf (b : ByteArray) (h : b.size = 32) : CvBytes :=
  Std.Array.from (b.data.toList.map u8of) (by rw [List.length_map]; exact h)

theorem bytes_digestOf (b : ByteArray) (h : b.size = 32) :
    bytes (digestOf b h).val = b := by
  cases b with
  | mk arr =>
    have hmap : (arr.toList.map u8of).map byte = arr.toList := map_byte_u8of arr.toList
    simp only [bytes, digestOf, Std.Array.from_val, hmap]

/-- C2SP parent chaining-value bytes for two 32-byte child chaining values. -/
def c2spParentCv (key : Vector Blake3.Word 8) (flags : Blake3.Word)
    (left right : CvBytes) : List UInt8 :=
  cvBytesOf (Blake3.parentNode key flags
    (Blake3.wordsLE (bytes left.val) 0 8)
    (Blake3.wordsLE (bytes right.val) 0 8)).cv

/-- Explicit semantic contract for the 4 opaque hooks in `ExtraRuntime`. -/
structure ExtraContract (rt : ExtraRuntime) : Prop where
  ct_eq_32_exact : ∀ a b : CvBytes,
    rt.ct_eq_32 a b = ok (decide (a = b))
  hash_serial_exact : ∀ (input : Slice U8) (key : CV) (flags : U8),
    ∃ out : Hash,
      rt.hash_serial input key flags = ok out ∧
      bytes out.val = Blake3.blake3 (cvWords key) (UInt32.ofBitVec (flags.bv.zeroExtend 32)) (bytes input.val) 32
  words_from_le_bytes_32_exact : ∀ k : CvBytes,
    rt.words_from_le_bytes_32 k = ok (cvFromWords (Blake3.wordsLE (bytes k.val) 0 8))
  bare_parent_cv_exact : ∀ (th : throughput.TreeHasher) (left right : CvBytes),
    ∃ out : CvBytes,
      rt.bare_parent_cv th left right = ok out ∧
      (bytes out.val).data.toList =
        c2spParentCv (cvWords th.domain.key) (UInt32.ofBitVec (th.domain.flags.bv.zeroExtend 32)) left right

/-- Constructive runtime witnessing `ExtraContract`. -/
@[instance_reducible]
def exampleRuntime : ExtraRuntime where
  ct_eq_32 a b := ok (decide (a = b))
  hash_serial input key flags :=
    let out := Blake3.blake3 (cvWords key) (UInt32.ofBitVec (flags.bv.zeroExtend 32)) (bytes input.val) 32
    if h : out.size = 32 then ok (digestOf out h) else fail .panic
  words_from_le_bytes_32 k := ok (cvFromWords (Blake3.wordsLE (bytes k.val) 0 8))
  bare_parent_cv th left right :=
    let v := (Blake3.parentNode (cvWords th.domain.key)
      (UInt32.ofBitVec (th.domain.flags.bv.zeroExtend 32))
      (Blake3.wordsLE (bytes left.val) 0 8)
      (Blake3.wordsLE (bytes right.val) 0 8)).cv
    ok (Std.Array.from ((cvBytesOf v).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl))

private theorem blake3_size_32 (k : Vector Blake3.Word 8) (f : Blake3.Word) (inp : ByteArray) :
    (Blake3.blake3 k f inp 32).size = 32 := by
  unfold Blake3.blake3 Blake3.output Blake3.bytesLE
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
             List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, ByteArray.size, ByteArray.data_extract, Array.size_extract,
             Nat.sub_zero, List.size_toArray, List.length_flatMap]
  have hsum : ∀ l : List Blake3.Word,
      (l.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
      4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 4 + 4 * t.length = 4 * (t.length + 1); omega
  rw [hsum, Vector.length_toList]; decide

/-- **Theorem (`ExtraVerify.runtime_consistent`):** `ExtraContract` is constructively satisfiable. -/
theorem runtime_consistent : ∃ rt : ExtraRuntime, ExtraContract rt := by
  refine ⟨exampleRuntime, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro _ _; rfl
  · intro input key flags
    have hs := blake3_size_32 (cvWords key) (UInt32.ofBitVec (flags.bv.zeroExtend 32)) (bytes input.val)
    refine ⟨digestOf _ hs, ?_, bytes_digestOf _ hs⟩
    change (if h : _ then ok (digestOf _ h) else fail .panic) = _
    rw [dite_eq_left hs]
  · intro _; rfl
  · intro th left right
    refine ⟨_, rfl, ?_⟩
    simp only [bytes, Std.Array.from_val, List.toList_toArray, map_byte_u8of, c2spParentCv]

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
    ∃ c : U32, (a + b = ok c ∧ Std.lift (Std.U32.wrapping_add a b) = ok c ∧
      Std.U32.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  have hm : UScalar.max .U32 = 2 ^ 32 - 1 := by rw [UScalar.max, UScalarTy.U32_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [hm]; omega))
  have hw : Std.U32.wrapping_add a b = c := wrapAdd a b c hv
  exact ⟨c, ⟨hok, congrArg ok hw, hw⟩, hv⟩

theorem sub_u32_both (a b : U32) (h : b.val ≤ a.val) :
    ∃ c : U32, (a - b = ok c ∧ Std.lift (Std.U32.wrapping_sub a b) = ok c ∧
      Std.U32.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  have hw : Std.U32.wrapping_sub a b = c := wrapSub a b c h hv
  exact ⟨c, ⟨hok, congrArg ok hw, hw⟩, hv⟩

theorem add_u64_both (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ c : U64, (a + b = ok c ∧ Std.lift (Std.U64.wrapping_add a b) = ok c ∧
      Std.U64.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by rw [UScalar.max, UScalarTy.U64_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [hm]; omega))
  have hw : Std.U64.wrapping_add a b = c := wrapAdd a b c hv
  exact ⟨c, ⟨hok, congrArg ok hw, hw⟩, hv⟩

theorem mul_u64_both (a b : U64) (h : a.val * b.val < 2 ^ 64) :
    ∃ c : U64, (a * b = ok c ∧ Std.lift (Std.U64.wrapping_mul a b) = ok c ∧
      Std.U64.wrapping_mul a b = c) ∧ c.val = a.val * b.val := by
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by rw [UScalar.max, UScalarTy.U64_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) (by rw [hm]; omega))
  have hw : Std.U64.wrapping_mul a b = c := wrapMul a b c hv
  exact ⟨c, ⟨hok, congrArg ok hw, hw⟩, hv⟩

theorem shl_u64_both (a : U64) (s : U32) (hs : s.val < 64) :
    ∃ c : U64, (a <<< s = ok c ∧ Std.lift (Std.U64.wrapping_shl a s) = ok c ∧
      Std.U64.wrapping_shl a s = c) ∧ c.val = (a.val * 2 ^ s.val) % 2 ^ 64 := by
  obtain ⟨c, hok, hv, hbv⟩ := Checked.succeeds (U64.ShiftLeft_spec a s hs)
  have hw : Std.U64.wrapping_shl a s = c := Checked.wrapShift a s c hs hbv
  refine ⟨c, ⟨hok, congrArg ok hw, hw⟩, ?_⟩
  rw [hv, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]

theorem shr_u64_both (a : U64) (s : U32) (hs : s.val < 64) :
    ∃ c : U64, (a >>> s = ok c ∧ Std.lift (Std.U64.wrapping_shr a s) = ok c ∧
      Std.U64.wrapping_shr a s = c) ∧ c.val = a.val / 2 ^ s.val := by
  obtain ⟨c, hok, hv, hbv⟩ := Checked.succeeds (U64.ShiftRight_spec a s hs)
  have hw : Std.U64.wrapping_shr a s = c := by
    apply UScalar.eq_of_val_eq
    change (Std.U64.wrapping_shr a s).bv.toNat = c.bv.toNat
    rw [U64.wrapping_shr_bv_eq, Nat.mod_eq_of_lt hs, hbv]; rfl
  refine ⟨c, ⟨hok, congrArg ok hw, hw⟩, ?_⟩
  rw [hv, Nat.shiftRight_eq_div_pow]

theorem iv_words_eq : cvWords IV = Blake3.IV := by
  apply Vector.ext; intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [cvWords, IV, Blake3.IV]; rfl

end ExtraVerify
