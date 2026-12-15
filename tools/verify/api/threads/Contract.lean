import Blake3
import Checked
import Api.Funs

/-! Shared contracts, C2SP Merkle-tree bridges, dual-profile (`dev` + `release`)
    wrapping arithmetic helpers, and constructive consistency witness for
    `blake3-servil` (`threads/`) verification (`tools/verify/api/threads/`). -/
open Aeneas Aeneas.Std Result threads_api Checked
namespace ThreadsVerify

abbrev CV := Std.Array U32 8#usize
abbrev CvBytes := Std.Array U8 32#usize
abbrev CoreCv := blake3_servil_core.throughput.Cv
abbrev CoreLastCv := blake3_servil_core.throughput.LastCv
abbrev CoreTree := blake3_servil_core.throughput.TreeHasher
abbrev CoreHash := blake3_servil_core.Hash

def byte (x : U8) : UInt8 := UInt8.ofBitVec x.bv
def u8of (x : UInt8) : U8 := ⟨x.toBitVec⟩
def word (x : U32) : Blake3.Word := UInt32.ofBitVec x.bv

theorem byte_u8of (x : UInt8) : byte (u8of x) = x := by cases x; rfl
theorem map_byte_u8of (l : List UInt8) : (l.map u8of).map byte = l := by
  induction l with | nil => rfl | cons h t ih => simp [byte_u8of, ih]

def bytes (l : List U8) : ByteArray := ⟨(l.map byte).toArray⟩

def cvWords (c : CV) : Vector Blake3.Word 8 :=
  ⟨(c.val.map word).toArray, by rw [List.size_toArray, List.length_map, c.property]; rfl⟩

def modeWord (f : U8) : Blake3.Word := UInt32.ofBitVec (f.bv.zeroExtend 32)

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

def cvBytesArray (v : Vector Blake3.Word 8) : CvBytes :=
  Std.Array.from ((cvBytesOf v).map u8of) (by rw [List.length_map, cvBytesOf_len]; rfl)

def placeNat (level index : Nat) : Nat := (level + 1) * 2 ^ 56 + index

def ValidPlace (level index : Nat) : Prop :=
  level ≤ 53 ∧ index < (2 ^ 64 - 1) / 2 ^ (level + 10)

/-- C2SP parent node from two 32-byte chaining values. -/
def c2spParentNode (th : CoreTree) (left right : CvBytes) : Blake3.Node :=
  Blake3.parentNode (cvWords th.key) (modeWord th.flags)
    (Blake3.wordsLE (bytes left.val) 0 8)
    (Blake3.wordsLE (bytes right.val) 0 8)

def c2spParentCvBytes (th : CoreTree) (left right : CvBytes) : List UInt8 :=
  cvBytesOf (c2spParentNode th left right).cv

def c2spRootBytes (th : CoreTree) (left right : CvBytes) : ByteArray :=
  Blake3.output (c2spParentNode th left right) 32

private theorem c2spRootBytes_size (th : CoreTree) (left right : CvBytes) :
    (c2spRootBytes th left right).size = 32 := by
  unfold c2spRootBytes Blake3.output Blake3.bytesLE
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

def popcount64 (x : U64) : Nat :=
  (List.range 64).countP fun i => x.bv.getLsbD i

theorem popcount64_le (x : U64) : popcount64 x ≤ 64 := by
  have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
  simpa [popcount64] using h

/-- Behavioral contract for `blake3_servil_core::throughput::TreeHasher::{parent_cv,
    last_parent_cv, root_hash}` (separately proved in `check.py`/`x86_check.py`/`extra_check.py`). -/
structure ThreadsContract (rt : ThreadsRuntime) : Prop where
  parent_cv_exact : ∀ (th : CoreTree) (left right : CoreCv) (l k : Nat),
    ValidPlace (l + 1) k →
    left.place.val = placeNat l (2 * k) →
    right.place.val = placeNat l (2 * k + 1) →
    ∃ out : CoreCv,
      rt.parent_cv th left right = ok out ∧
      out.place.val = placeNat (l + 1) k ∧
      (bytes out.value.val).data.toList = c2spParentCvBytes th left.value right.value
  last_parent_cv_exact : ∀ (th : CoreTree) (left : CoreCv) (right : CoreLastCv) (l k : Nat),
    ValidPlace l (2 * k) →
    left.place.val = placeNat l (2 * k) →
    right.first_chunk.val = (2 * k + 1) * 2 ^ l →
    1024 * 2 ^ l + right.len.val < 2 ^ 64 →
    ∃ out : CoreLastCv,
      rt.last_parent_cv th left right = ok out ∧
      out.first_chunk.val = 2 * k * 2 ^ l ∧
      out.len.val = 1024 * 2 ^ l + right.len.val ∧
      (bytes out.value.val).data.toList = c2spParentCvBytes th left.value right.value
  root_hash_exact : ∀ (th : CoreTree) (left : CoreCv) (right : CoreLastCv) (l : Nat) (len : U64),
    ValidPlace l 0 →
    left.place.val = placeNat l 0 →
    right.first_chunk.val = 2 ^ l →
    1024 * 2 ^ l + right.len.val = len.val →
    ∃ h : CoreHash,
      rt.root_hash th left right len = ok h ∧
      bytes h.val = c2spRootBytes th left.value right.value
  xof_position_exact : ∀ (r : blake3_servil_core.OutputReader),
    rt.xof_position r = ok r.pos
  xof_set_position_exact : ∀ (r : blake3_servil_core.OutputReader) (p : U64),
    rt.xof_set_position r p = ok { r with pos := p }
  xof_fill_exact : ∀ (r : blake3_servil_core.OutputReader) (buf : Slice U8),
    r.pos.val + buf.val.length < 2 ^ 64 →
    ∃ (r' : blake3_servil_core.OutputReader) (buf' : Slice U8),
      rt.xof_fill r buf = ok (r', buf') ∧
      r'.stream = r.stream ∧
      r'.pos.val = r.pos.val + buf.val.length ∧
      buf'.val.length = buf.val.length ∧
      buf'.val.map byte = (List.range buf.val.length).map fun i => r.stream (r.pos.val + i)

private theorem placeNat_lt_u64 (l i : Nat) (hv : ValidPlace l i) : placeNat l i < 2 ^ 64 := by
  have h1 : 2 ^ 10 ≤ 2 ^ (l + 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 ^ 64 - 1) / 2 ^ (l + 10) ≤ (2 ^ 64 - 1) / 2 ^ 10 := Nat.div_le_div_left h1 (by decide)
  have h3 : (2 ^ 64 - 1) / 2 ^ 10 < 2 ^ 54 := by decide
  have hi : i < 2 ^ 54 := by have := hv.2; omega
  have hl := hv.1
  unfold placeNat; omega

/-- Constructive runtime witnessing `ThreadsContract`. -/
@[instance_reducible]
def exampleRuntime : ThreadsRuntime where
  parent_cv th left right :=
    let l := left.place.val / 2 ^ 56 - 1
    let idx := left.place.val % 2 ^ 56
    let pl := placeNat (l + 1) (idx / 2)
    if h : pl < 2 ^ 64 then
      ok ⟨cvBytesArray (c2spParentNode th left.value right.value).cv,
          UScalar.ofNatCore pl (by rw [UScalarTy.U64_numBits_eq]; exact h)⟩
    else fail .panic
  last_parent_cv th left right :=
    let l := left.place.val / 2 ^ 56 - 1
    let idx := left.place.val % 2 ^ 56
    let fc := idx * 2 ^ l
    let tot := 1024 * 2 ^ l + right.len.val
    if h : fc < 2 ^ 64 ∧ tot < 2 ^ 64 then
      ok ⟨cvBytesArray (c2spParentNode th left.value right.value).cv,
          UScalar.ofNatCore fc (by rw [UScalarTy.U64_numBits_eq]; exact h.1),
          UScalar.ofNatCore tot (by rw [UScalarTy.U64_numBits_eq]; exact h.2)⟩
    else fail .panic
  root_hash th left right _ :=
    let out := c2spRootBytes th left.value right.value
    ok (Std.Array.from (out.data.toList.map u8of)
      (by rw [List.length_map]; exact c2spRootBytes_size th left.value right.value))
  xof_position r := ok r.pos
  xof_set_position r p := ok { r with pos := p }
  xof_fill r buf :=
    if h : r.pos.val + buf.val.length < 2 ^ 64 then
      let outBytes := ((List.range buf.val.length).map fun i => r.stream (r.pos.val + i)).map u8of
      ok ({ r with pos := UScalar.ofNatCore (r.pos.val + buf.val.length) (by rw [UScalarTy.U64_numBits_eq]; exact h) },
          Slice.from outBytes (by rw [List.length_map, List.length_map, List.length_range]; exact buf.property))
    else fail .panic

/-- **Theorem (`ThreadsVerify.runtime_consistent`):** `ThreadsContract` is constructively satisfiable. -/
theorem runtime_consistent : ∃ rt : ThreadsRuntime, ThreadsContract rt := by
  refine ⟨exampleRuntime, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro th left right l k hv hl _
    have hk_lt : 2 * k < 2 ^ 56 := by
      have h1 : 2 ^ 10 ≤ 2 ^ (l + 1 + 10) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : (2 ^ 64 - 1) / 2 ^ (l + 1 + 10) ≤ (2 ^ 64 - 1) / 2 ^ 10 :=
        Nat.div_le_div_left h1 (by decide)
      have h3 : (2 ^ 64 - 1) / 2 ^ 10 < 2 ^ 54 := by decide
      have := hv.2; omega
    have hdiv : left.place.val / 2 ^ 56 - 1 = l := by rw [hl, placeNat]; omega
    have hmod : left.place.val % 2 ^ 56 = 2 * k := by rw [hl, placeNat]; omega
    have hpl_eq : placeNat (left.place.val / 2 ^ 56 - 1 + 1) ((left.place.val % 2 ^ 56) / 2) = placeNat (l + 1) k := by
      rw [hdiv, hmod]; simp
    have hlt : placeNat (left.place.val / 2 ^ 56 - 1 + 1) ((left.place.val % 2 ^ 56) / 2) < 2 ^ 64 := by
      rw [hpl_eq]; exact placeNat_lt_u64 (l + 1) k hv
    refine ⟨⟨cvBytesArray (c2spParentNode th left.value right.value).cv,
             UScalar.ofNatCore (placeNat (left.place.val / 2 ^ 56 - 1 + 1) ((left.place.val % 2 ^ 56) / 2))
               (by rw [UScalarTy.U64_numBits_eq]; exact hlt)⟩, ?_, ?_, ?_⟩
    · change (if h : _ then ok _ else fail .panic) = _; rw [dite_eq_left hlt]
    · simpa [UScalar.ofNatCore_val_eq] using hpl_eq
    · simp only [bytes, cvBytesArray, Std.Array.from_val, List.toList_toArray, map_byte_u8of, c2spParentCvBytes]
  · intro th left right l k hv hl hfc hroom
    have h1 : 2 ^ 10 ≤ 2 ^ (l + 10) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2 ^ 64 - 1) / 2 ^ (l + 10) ≤ (2 ^ 64 - 1) / 2 ^ 10 :=
      Nat.div_le_div_left h1 (by decide)
    have h3 : (2 ^ 64 - 1) / 2 ^ 10 < 2 ^ 54 := by decide
    have hk_lt : 2 * k < 2 ^ 56 := by have := hv.2; omega
    have hdiv : left.place.val / 2 ^ 56 - 1 = l := by rw [hl, placeNat]; omega
    have hmod : left.place.val % 2 ^ 56 = 2 * k := by rw [hl, placeNat]; omega
    have hfc_lt : 2 * k * 2 ^ l < 2 ^ 64 := by
      have hr := right.first_chunk.hBounds
      rw [UScalarTy.U64_numBits_eq] at hr
      have hle := Nat.mul_le_mul_right (2 ^ l) (by omega : 2 * k ≤ 2 * k + 1)
      omega
    have hcond : (left.place.val % 2 ^ 56) * 2 ^ (left.place.val / 2 ^ 56 - 1) < 2 ^ 64 ∧
                 1024 * 2 ^ (left.place.val / 2 ^ 56 - 1) + right.len.val < 2 ^ 64 := by
      rw [hdiv, hmod]; exact ⟨hfc_lt, hroom⟩
    refine ⟨⟨cvBytesArray (c2spParentNode th left.value right.value).cv,
             UScalar.ofNatCore ((left.place.val % 2 ^ 56) * 2 ^ (left.place.val / 2 ^ 56 - 1))
               (by rw [UScalarTy.U64_numBits_eq]; exact hcond.1),
             UScalar.ofNatCore (1024 * 2 ^ (left.place.val / 2 ^ 56 - 1) + right.len.val)
               (by rw [UScalarTy.U64_numBits_eq]; exact hcond.2)⟩, ?_, ?_, ?_, ?_⟩
    · change (if h : _ then ok _ else fail .panic) = _; rw [dite_eq_left hcond]
    · simp only [UScalar.ofNatCore_val_eq, hdiv, hmod]
    · simp only [UScalar.ofNatCore_val_eq, hdiv]
    · simp only [bytes, cvBytesArray, Std.Array.from_val, List.toList_toArray, map_byte_u8of, c2spParentCvBytes]
  · intro th left right _ _ _ _ _ _
    refine ⟨_, rfl, ?_⟩
    have hb : ∀ b : ByteArray, bytes (b.data.toList.map u8of) = b := by
      intro ⟨arr⟩; simp only [bytes, map_byte_u8of]
    simpa [Std.Array.from_val] using hb (c2spRootBytes th left.value right.value)
  · intro _; rfl
  · intro _ _; rfl
  · intro r buf h
    let outBytes := ((List.range buf.val.length).map fun i => r.stream (r.pos.val + i)).map u8of
    refine ⟨{ r with pos := UScalar.ofNatCore (r.pos.val + buf.val.length) (by rw [UScalarTy.U64_numBits_eq]; exact h) },
            Slice.from outBytes (by rw [List.length_map, List.length_map, List.length_range]; exact buf.property),
            by change (if h' : _ then _ else _) = _; rw [dite_eq_left h], rfl,
            UScalar.ofNatCore_val_eq _,
            by rw [Slice.from_val, List.length_map, List.length_map, List.length_range],
            by rw [Slice.from_val]; exact map_byte_u8of _⟩

/-! ### Dual-profile (`dev` + `release`) wrapping arithmetic helpers -/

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

theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a + b = ok c ∧ Std.Usize.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapAdd a b c hv⟩, hv⟩

theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Std.Usize.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv⟩, hv⟩

theorem add_u32_both (a b : U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ c : U32, (a + b = ok c ∧ Std.U32.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  have hm : UScalar.max .U32 = 2 ^ 32 - 1 := by rw [UScalar.max, UScalarTy.U32_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [hm]; omega))
  exact ⟨c, ⟨hok, wrapAdd a b c hv⟩, hv⟩

theorem sub_u32_both (a b : U32) (h : b.val ≤ a.val) :
    ∃ c : U32, (a - b = ok c ∧ Std.U32.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv⟩, hv⟩

theorem sub_u64_both (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, (a - b = ok c ∧ Std.U64.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv⟩, hv⟩

theorem usize_numBits_ge32 : 32 ≤ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; decide

theorem usize_max_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max]
  have h := usize_numBits_ge32
  have hp : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) h
  omega

end ThreadsVerify
