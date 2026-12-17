import Blake3
import Checked
import Api.Funs

/-! Shared contracts, C2SP helpers, and constructive consistency witness for the
    `blake3-servil-core` `hasher::{push, fill}`, `incremental::*`, `Hash`, and
    `convenience::hash` Lean 4 verification suite (`tools/verify/api/hasher/`). -/
open Aeneas Aeneas.Std Result hasher_api Checked
namespace HasherVerify

abbrev CV := Std.Array U32 8#usize
abbrev Block := Std.Array U8 64#usize
abbrev CvBytes := Std.Array U8 32#usize
abbrev S (T : Type) := Slice T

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

def popcount64 (x : U64) : Nat :=
  (List.range 64).countP fun i => x.bv.getLsbD i

theorem popcount64_le (x : U64) : popcount64 x ≤ 64 := by
  have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
  simpa [popcount64] using h

theorem usize_max_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; omega

theorem usize_lt_2_64 (x : Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rw [UScalarTy.Usize_numBits_eq] at h
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32] at h; omega
  · rw [h64] at h; omega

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

theorem wrapMulAny {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

/-- Exact C2SP single-block 8-word chaining value compression. -/
def c2spCompressCV (h : CV) (blk : Block) (len : U8) (ctr : U64) (flags : U8) : CV :=
  let out := Blake3.BLAKE3_COMPRESS (cvWords h) (Blake3.wordsLE (bytes blk.val) 0 16)
    (UInt64.ofBitVec ctr.bv) (UInt32.ofNat len.val) (UInt32.ofNat flags.val)
  cvFromWords (out.take 8 |>.cast (by decide))

/-- Exact C2SP plain 32-byte digest (`Blake3.hash`). -/
def c2spHash (input : List U8) : List UInt8 :=
  (Blake3.hash (bytes input) 32).data.toList

theorem c2spHash_len (input : List U8) : (c2spHash input).length = 32 := by
  unfold c2spHash Blake3.hash Blake3.blake3 Blake3.output Blake3.bytesLE
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
             List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, ByteArray.data_extract, Array.toList_extract,
             List.extract_eq_take_drop, List.toList_toArray, Nat.sub_zero, List.drop_zero,
             List.length_take, List.length_flatMap]
  have hsum : ∀ l : List Blake3.Word,
      (l.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
      4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ t ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 4 + 4 * t.length = 4 * (t.length + 1); omega
  rw [hsum, Vector.length_toList]; decide

/-- Boundary specification for opaque kernels, `CvStack`, `Stage::len`, `assert_not_poisoned`,
    and `hash_serial_cold`. -/
structure RuntimeContract (rt : HasherRuntime) : Prop where
  hash_serial_cold_plain : ∀ (inp : S U8),
    ∃ h, rt.hash_serial_cold inp IV 0#u8 = ok h ∧ h.val.map byte = c2spHash inp.val
  cv_stack_push_exact : ∀ (st : hasher.CvStack) (cv : CvBytes),
    rt.cv_stack_push st cv = ok (st ++ [cv])
  cv_stack_merge_exact : ∀ {H : Type _} (hi : hasher.Hooks H) (st : hasher.CvStack)
      (k : hasher.Kernels H) (target : Usize),
    ∃ st', rt.cv_stack_merge hi st k target = ok st' ∧
      st'.length ≤ max target.val st.length ∧
      (target.val ≤ st.length → st'.length = target.val)
  compress_in_place_exact : ∀ (p : platform.Platform) (h : CV) (b : Block) (len : U8) (ctr : U64) (fl : U8),
    rt.compress_in_place p h b len ctr fl = ok (c2spCompressCV h b len ctr fl)
  compress_blocks_exact : ∀ (p : platform.Platform) (h : CV) (inp : S U8) (count : Usize)
      (ctr : U64) (fl start : U8) (_hle : count.val * 64 ≤ inp.val.length),
    rt.compress_blocks p h inp count ctr fl start = ok (
      (List.finRange count.val).foldl (fun cv i =>
        let blk : Block := Std.Array.from ((inp.val.drop (i.val * 64)).take 64) (by
          rw [List.length_take, List.length_drop, lit]; have := i.isLt; omega)
        let bfl : U8 := if i.val = 0 then ⟨fl.bv ||| start.bv⟩ else fl
        c2spCompressCV cv blk 64#u8 ctr bfl) h)
  stage_len_exact : ∀ (st : incremental.stage.Stage),
    rt.stage_len st = ok st.staged_len
  assert_not_poisoned_exact : ∀ (h : incremental.Hasher),
    (h.state ≠ 512#u16 → rt.assert_not_poisoned h = ok ()) ∧
    (h.state = 512#u16 → rt.assert_not_poisoned h = fail .panic)

/-- Constructive witness proving `RuntimeContract` is non-vacuous and consistent. -/
@[instance_reducible]
def exampleRuntime : HasherRuntime where
  hash_serial_cold inp _ _ :=
    ok (Std.Array.from ((c2spHash inp.val).map u8of) (by rw [List.length_map, c2spHash_len]; rfl))
  cv_stack_push st cv := ok (st ++ [cv])
  cv_stack_merge _ st _ target := ok (st.take target.val)
  compress_in_place _ h b len ctr fl := ok (c2spCompressCV h b len ctr fl)
  compress_blocks _ h inp count ctr fl start :=
    if hle : count.val * 64 ≤ inp.val.length then
      ok ((List.finRange count.val).foldl (fun cv i =>
        let blk : Block := Std.Array.from ((inp.val.drop (i.val * 64)).take 64) (by
          rw [List.length_take, List.length_drop, lit]; have := i.isLt; omega)
        let bfl : U8 := if i.val = 0 then ⟨fl.bv ||| start.bv⟩ else fl
        c2spCompressCV cv blk 64#u8 ctr bfl) h)
    else fail .panic
  stage_len st := ok st.staged_len
  assert_not_poisoned h := if h.state = 512#u16 then fail .panic else ok ()

/-- **Theorem (`HasherVerify.runtime_consistent`):** `RuntimeContract` is constructively satisfiable. -/
theorem runtime_consistent : ∃ rt : HasherRuntime, RuntimeContract rt := by
  refine ⟨exampleRuntime, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro inp; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _ _; rfl
  · intro _ _ st _ target
    refine ⟨st.take target.val, rfl, by rw [List.length_take]; omega,
            fun h => by rw [List.length_take]; omega⟩
  · intro _ _ _ _ _ _; rfl
  · intro _ h inp count ctr fl start hle
    change (if hle : _ then _ else _) = _; rw [dite_eq_left hle]
  · intro _; rfl
  · intro h
    refine ⟨fun hne => by change (if h.state = 512#u16 then _ else _) = _; simp [hne],
            fun heq => by change (if h.state = 512#u16 then _ else _) = _; simp [heq]⟩

end HasherVerify
