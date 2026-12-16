import Blake3
import Checked
import Api.Funs

/-! Shared C2SP contracts, constructive `StdioRuntime` witness, dual-profile
    (`dev` + `release`) wrapping arithmetic helpers, and polymorphic
    `std::io::Read` stream model (`ReadStep` / `ReadModel`) for
    `tools/verify/api/stdio/`. -/
open Aeneas Aeneas.Std Result threads_std Checked
namespace StdioVerify

abbrev CV := Std.Array U32 8#usize
abbrev CvBytes := Std.Array U8 32#usize

def byte (x : U8) : UInt8 := UInt8.ofBitVec x.bv
def u8of (x : UInt8) : U8 := ⟨x.toBitVec⟩
def word (x : U32) : Blake3.Word := UInt32.ofBitVec x.bv
def u32of (x : Blake3.Word) : U32 := ⟨x.toBitVec⟩
def u8ToWord (x : U8) : Blake3.Word := UInt32.ofBitVec (x.bv.zeroExtend 32)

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

theorem bytesLE_size (ws : List Blake3.Word) : (Blake3.bytesLE ws).size = 4 * ws.length := by
  unfold Blake3.bytesLE
  simp only [ByteArray.size, List.size_toArray, List.length_flatMap]
  induction ws with
  | nil => rfl
  | cons _ t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    change 4 + 4 * t.length = 4 * (t.length + 1); omega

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
    (Blake3.blake3 k f inp 32).size = 32 := output_size_32 _

def digestOf (b : ByteArray) (h : b.size = 32) : CvBytes :=
  Std.Array.from (b.data.toList.map u8of) (by rw [List.length_map]; exact h)

theorem bytes_digestOf (b : ByteArray) (h : b.size = 32) : bytes (digestOf b h).val = b := by
  cases b with
  | mk arr =>
    have hmap := map_byte_u8of arr.toList
    simp only [bytes, digestOf, Std.Array.from_val, hmap]

def modeKey : blake3_servil_core.Mode → Vector Blake3.Word 8
  | .Plain => Blake3.IV
  | .Keyed k => Blake3.wordsLE (bytes k.val) 0 8
  | .DeriveKey ctx =>
      Blake3.wordsLE (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32) 0 8
  | .DeriveKeyWith ck => Blake3.wordsLE (bytes ck.val) 0 8

def modeFlags : blake3_servil_core.Mode → Blake3.Word
  | .Plain => 0
  | .Keyed _ => Blake3.KEYED_HASH
  | .DeriveKey _ => Blake3.DERIVE_KEY_MATERIAL
  | .DeriveKeyWith _ => Blake3.DERIVE_KEY_MATERIAL

def modeFlagsU8 : blake3_servil_core.Mode → U8
  | .Plain => 0#u8
  | .Keyed _ => 16#u8
  | .DeriveKey _ => 64#u8
  | .DeriveKeyWith _ => 64#u8

theorem u8ToWord_modeFlagsU8 (m : blake3_servil_core.Mode) :
    u8ToWord (modeFlagsU8 m) = modeFlags m := by
  cases m <;> rfl

/-- Explicit semantic contract for the `blake3-servil-core` runtime boundary. -/
structure StdioContract (rt : StdioRuntime) : Prop where
  hasher_new_exact : ∀ (m : blake3_servil_core.Mode) (hint : Option U64),
    ∃ h : blake3_servil_core.incremental.Hasher,
      rt.hasher_new m hint = ok h ∧
      cvWords h.key = modeKey m ∧ u8ToWord h.flags = modeFlags m ∧
      -- The core may discard a small hint or round it to a page capacity.
      h.absorbed = [] ∧ (∀ cap : U64, h.hint = some cap → 0 < cap.val) ∧ h.poisoned = false
  hasher_update_ok : ∀ (h : blake3_servil_core.incremental.Hasher) (inp : Slice U8),
    h.poisoned = false → (h.absorbed ++ inp.val).length < 2 ^ 64 →
    ∃ (h' : blake3_servil_core.incremental.Hasher)
      (back : blake3_servil_core.incremental.Hasher → blake3_servil_core.incremental.Hasher),
      rt.hasher_update h inp = ok (h', back) ∧
      back h' = { h with absorbed := h.absorbed ++ inp.val }
  hasher_finalize_exact : ∀ h : blake3_servil_core.incremental.Hasher,
    h.poisoned = false →
    ∃ out : blake3_servil_core.Hash,
      rt.hasher_finalize h = ok out ∧
      bytes out.val = Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) 32
  hasher_finalize_xof_exact : ∀ h : blake3_servil_core.incremental.Hasher,
    h.poisoned = false →
    ∃ r : blake3_servil_core.OutputReader,
      rt.hasher_finalize_xof h = ok r ∧
      r.pos = 0#u64 ∧
      ∀ i : Nat, r.stream i =
        (Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) (i + 1)).get! i
  hasher_length_hint_exact : ∀ h : blake3_servil_core.incremental.Hasher,
    rt.hasher_length_hint h = ok h.hint
  xof_fill_exact : ∀ (r : blake3_servil_core.OutputReader) (buf : Slice U8),
    r.pos.val + buf.val.length < 2 ^ 64 →
    ∃ (r' : blake3_servil_core.OutputReader) (buf' : Slice U8),
      rt.xof_fill r buf = ok (r', buf') ∧
      r'.stream = r.stream ∧
      r'.pos.val = r.pos.val + buf.val.length ∧
      buf'.val = (List.range buf.val.length).map (fun i => u8of (r.stream (r.pos.val + i)))
  xof_position_exact : ∀ r : blake3_servil_core.OutputReader,
    rt.xof_position r = ok r.pos

/-- Constructive runtime witnessing `StdioContract`. -/
@[instance_reducible]
def exampleRuntime : StdioRuntime where
  -- A runtime that ignores scheduling hints suffices to witness consistency.
  hasher_new m _ :=
    ok { key := cvFromWords (modeKey m), flags := modeFlagsU8 m,
         absorbed := [], hint := none, poisoned := false }
  hasher_update h inp :=
    if h.poisoned then fail .panic
    else ok ({ h with absorbed := h.absorbed ++ inp.val }, fun h' => h')
  hasher_finalize h :=
    if h.poisoned then fail .panic
    else
      let out := Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) 32
      ok (digestOf out (blake3_size_32 _ _ _))
  hasher_finalize_xof h :=
    if h.poisoned then fail .panic
    else
      ok { stream := fun i =>
             (Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) (i + 1)).get! i
           pos := 0#u64 }
  hasher_length_hint h := ok h.hint
  xof_fill r buf :=
    if h : r.pos.val + buf.val.length < 2 ^ 64 then
      let out := (List.range buf.val.length).map (fun i => u8of (r.stream (r.pos.val + i)))
      ok ({ r with pos := UScalar.ofNatCore (r.pos.val + buf.val.length) (by rw [UScalarTy.U64_numBits_eq]; exact h) },
          Slice.from out (by rw [List.length_map, List.length_range]; exact buf.property))
    else fail .panic
  xof_position r := ok r.pos
  xof_set_position r p := ok { r with pos := p }
  io_error _ _ := ⟨false,0⟩

theorem example_contract : StdioContract exampleRuntime := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, fun _ => rfl⟩
  · intro m hint
    refine ⟨_, rfl, cvWords_fromWords _, u8ToWord_modeFlagsU8 m, rfl, ?_, rfl⟩
    intro cap h; cases h
  · intro h inp hp _hroom
    refine ⟨{ h with absorbed := h.absorbed ++ inp.val }, fun h' => h', ?_, rfl⟩
    change (if h.poisoned then fail .panic else ok _) = _
    rw [hp]; rfl
  · intro h hp
    refine ⟨digestOf _ (blake3_size_32 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed)), ?_, bytes_digestOf _ _⟩
    change (if h.poisoned then fail .panic else ok _) = _
    rw [hp]; rfl
  · intro h hp
    refine ⟨{ stream := fun i => (Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) (i + 1)).get! i,
              pos := 0#u64 }, ?_, rfl, fun _ => rfl⟩
    change (if h.poisoned then fail .panic else ok _) = _
    rw [hp]; rfl
  · intro r buf hfit
    refine ⟨{ r with pos := UScalar.ofNatCore (r.pos.val + buf.val.length) (by rw [UScalarTy.U64_numBits_eq]; exact hfit) },
            Slice.from ((List.range buf.val.length).map (fun i => u8of (r.stream (r.pos.val + i))))
              (by rw [List.length_map, List.length_range]; exact buf.property), ?_, rfl, ?_, Slice.from_val _ _⟩
    · change (if h : _ then _ else fail .panic) = _; rw [dite_eq_left hfit]
    · exact UScalar.ofNatCore_val_eq _

/-- `StdioContract` is constructively satisfiable. -/
theorem runtime_consistent : ∃ rt : StdioRuntime, StdioContract rt :=
  ⟨exampleRuntime,example_contract⟩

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

theorem wrapMul {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a + b = ok c ∧ Std.Usize.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapAdd a b c hv, rfl⟩, hv⟩

theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Std.Usize.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv, rfl⟩, hv⟩

theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a * b = ok c ∧ Std.Usize.wrapping_mul a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val * b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapMul a b c hv, rfl⟩, hv⟩

theorem sub_u64_both (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, (a - b = ok c ∧ Std.U64.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv, rfl⟩, hv⟩

theorem usize_max_ge_2_32 : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max]
  rcases System.Platform.numBits_eq with e | e
  · rw [UScalarTy.Usize_numBits_eq, e]
  · rw [UScalarTy.Usize_numBits_eq, e]; decide

/-! ### Polymorphic `std::io::Read` stream model -/

/-- One abstract step of a `std::io::Read` stream. -/
inductive ReadStep where
  | interrupted (e : core.io.error.Error)
  | err (e : core.io.error.Error)
  | chunk (bs : List U8)

def ReadStep.measure : ReadStep → Nat
  | .interrupted _ => 1
  | .err _ => 1
  | .chunk bs => bs.length + 1

def stepsMeasure (steps : List ReadStep) : Nat := (steps.map ReadStep.measure).sum

def streamBytes : List ReadStep → List U8
  | [] => []
  | .interrupted _ :: rest => streamBytes rest
  | .err _ :: _ => []
  | .chunk bs :: rest => bs ++ streamBytes rest

def streamOutcome : List ReadStep → core.result.Result Unit core.io.error.Error
  | [] => .Ok ()
  | .interrupted _ :: rest => streamOutcome rest
  | .err e :: _ => .Err e
  | .chunk _ :: rest => streamOutcome rest

/-- Finite traces with fixed data and error positions. Each positive read may
    return any nonempty prefix fitting the buffer, leaving its tail untouched.
    EOF and errors leave the entire buffer unchanged. -/
def ReadModel {R : Type _} (inst : alloc.io.read.Read R) : R → List ReadStep → Prop
  | r, [] => ∀ s : Slice U8, 0 < s.val.length → inst.read r s = ok (.Ok 0#usize, r, s)
  | r, .interrupted e :: rest =>
      e.is_interrupted = true ∧
      ∀ s : Slice U8, 0 < s.val.length →
        ∃ r', inst.read r s = ok (.Err e, r', s) ∧ ReadModel inst r' rest
  | r, .err e :: rest =>
      e.is_interrupted = false ∧
      ∀ s : Slice U8, 0 < s.val.length →
        ∃ r', inst.read r s = ok (.Err e, r', s) ∧ ReadModel inst r' rest
  | r, .chunk bs :: rest =>
      0 < bs.length ∧
      ∀ s : Slice U8, 0 < s.val.length →
        ∃ (k : {i : Nat // 0 < i ∧ i ≤ min bs.length s.val.length})
          (n : Usize) (r' : R) (s' : Slice U8),
          inst.read r s = ok (.Ok n, r', s') ∧
          n.val = k.val ∧
          s'.val = bs.take k.val ++ s.val.drop k.val ∧
          ReadModel inst r' (if k.val < bs.length then .chunk (bs.drop k.val) :: rest else rest)
termination_by _ steps => stepsMeasure steps
decreasing_by
  · simp [stepsMeasure, ReadStep.measure]
  · simp [stepsMeasure, ReadStep.measure]
  · split
    · have := k.property.1
      simp [stepsMeasure, ReadStep.measure, List.length_drop]; omega
    · simp [stepsMeasure, ReadStep.measure]

private def putByte (b : U8) (s : Slice U8) (h : 0 < s.val.length) : Slice U8 :=
  Slice.from (b :: s.val.drop 1) (by
    rw [List.length_cons, List.length_drop, Nat.sub_add_cancel h]; exact s.property)

/-- A reader capped at one byte per call, then one error, then stable EOF. -/
def cappedReader (e : core.io.error.Error) : alloc.io.read.Read (Option (List U8)) where
  read r s :=
    match r with
    | none => ok (.Ok 0#usize, none, s)
    | some [] => ok (.Err e, none, s)
    | some (b :: bs) =>
      if h : 0 < s.val.length then ok (.Ok 1#usize, some bs, putByte b s h)
      else ok (.Ok 0#usize, r, s)

/-- A single multi-byte chunk can arrive through repeated short reads,
    followed immediately by a non-Interrupted error. -/
theorem capped_reader_model (e : core.io.error.Error) (he : e.is_interrupted = false)
    (b : U8) (bs : List U8) :
    ReadModel (cappedReader e) (some (b :: bs)) [.chunk (b :: bs), .err e] := by
  induction bs generalizing b with
  | nil =>
    rw [ReadModel]; refine ⟨by simp, ?_⟩
    intro s hs
    refine ⟨⟨1, by simp; omega⟩, 1#usize, some [], putByte b s hs, ?_, rfl, ?_, ?_⟩
    · simp [cappedReader, hs]
    · simp [putByte, Slice.from_val]
    · simp only [List.length_cons, List.length_nil, lt_self_iff_false, ↓reduceIte]
      rw [ReadModel]; refine ⟨he, fun buf _ => ⟨none, rfl, ?_⟩⟩
      rw [ReadModel]; exact fun _ _ => rfl
  | cons c cs ih =>
    rw [ReadModel]; refine ⟨by simp, ?_⟩
    intro s hs
    refine ⟨⟨1, by simp; omega⟩, 1#usize, some (c :: cs), putByte b s hs, ?_, rfl, ?_, ?_⟩
    · simp [cappedReader, hs]
    · simp [putByte, Slice.from_val]
    · simpa using ih c

end StdioVerify
