import Kernel
import Encode

/-! x86-64 `compress_one_at` proof: proves both the general `0..=64` B contract
    under `C1` AND the `0..=32` B Zen-5 pure-Rust contract with ZERO assembly
    hypotheses. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace OneBlock

private theorem narrow (x : Usize) (h : x.val ≤ 64) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Ok (word x.val)) := by
  have hm : x.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
  have ht : x.val < 2^UScalarTy.U8.numBits := by rw [UScalarTy.U8_numBits_eq]; omega
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    hm, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, wval ht, Nat.mod_eq_of_lt ht]

private def root (f : U8) : U8 := f ||| 1#u8 ||| 2#u8 ||| 8#u8

private theorem flags (f : U8) : (root f).val.toUInt32 =
    (f.val.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END ||| Blake3.ROOT) := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h, root, UScalar.val_or, UScalar.val_or, UScalar.val_or,
    UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, h]
  rfl

private def emptyBlock := Std.Array.repeat 64#usize 0#u8

private theorem buffer (x : S U8) (h : x.val.length ≤ 64) :
    ∃ (s : S U8) (back : S U8 → Block),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) emptyBlock ⟨x.len⟩ = ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s x = ok x ∧
      (back x).val = x.val ++ List.replicate (64 - x.val.length) 0#u8 := by
  obtain ⟨⟨s, back⟩, view, _, hs, hb⟩ := succeeds
    (Std.Array.index_mut_SliceIndexRangeToUsizeSlice emptyBlock ⟨x.len⟩
      ((UScalar.le_equiv x.len 64#usize).mpr (by simpa using h)))
  refine ⟨s, back, view, copy s x hs, ?_⟩
  rw [hb, emptyBlock, Std.Array.repeat, Std.Array.from_val, lit]
  simp only [List.setSlice!, List.take_zero, List.length_replicate, Nat.sub_zero,
    Nat.min_eq_left h, List.take_length, List.nil_append, Nat.zero_add, List.drop_replicate]

private theorem pad_zeroTail (x : S U8) (b : Block)
    (pad : b.val = x.val ++ List.replicate (64 - x.val.length) 0#u8) (h32 : x.val.length ≤ 32) :
    zeroTail b := by
  intro j h1 h2
  have hge : x.val.length ≤ j := by omega
  simp only [pad, List.getElem_append_right hge, List.getElem_replicate]

variable [host : Runtime]

theorem rejected (n : Usize) (x : S U8) (t : U64) (cv : CV) (f : U8) (p : platform.Platform)
    (h : x.val.length > 64) :
    ffi_packed.compress_one_at n x t cv f p = fail .panic := by
  have ng : ¬ x.len ≤ BLOCK_LEN := by simp [UScalar.le_equiv, BLOCK_LEN, h]
  simp only [ffi_packed.compress_one_at, bind_ok, ng, ↓reduceIte,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, core.fmt.rt.Argument, core.fmt.Arguments]

private theorem scalar_from_call (n : Usize) (x : S U8) (t : U64) (cv : CV) (f : U8)
    (p : platform.Platform) (w : n = 16#usize ∨ n = 32#usize) (h : x.val.length ≤ 64)
    (hcall : ∀ (b : Block), b.val = x.val ++ List.replicate (64 - x.val.length) 0#u8 →
      p.compress_in_place cv b (word x.len.val) t (root f) =
        ok (compressed cv b t x.val.length (root f).val)) :
    ∃ out, ffi_packed.compress_one_at n x t cv f p = ok out ∧
      out.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take n.val := by
  have hx : x.len ≤ BLOCK_LEN := by simp [UScalar.le_equiv, BLOCK_LEN, h]
  obtain ⟨s, back, view, cp, pad⟩ := buffer x h
  let count : U8 := word x.len.val
  have len : count.val = x.val.length := by
    change (word x.val.length : U8).val = _
    exact wval (by rw [UScalarTy.U8_numBits_eq]; omega)
  have conv : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x.len = ok (.Ok count) :=
    narrow x.len (by simpa using h)
  let result := compressed cv (back x) t x.val.length (root f).val
  have call : p.compress_in_place cv (back x) count t (root f) = ok result := hcall (back x) pad
  obtain ⟨out, finish, post⟩ := Encode.output result n w
  refine ⟨out, ?_, ?_⟩
  · unfold emptyBlock at view
    unfold root at call
    simp only [ffi_packed.compress_one_at, hx, ↓reduceIte, view, bind_ok, uncurry_apply_pair, cp,
      conv, core.result.Result.expect, show CHUNK_START = ok 1#u8 by rw [CHUNK_START]; rfl,
      show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl, show ROOT = ok 8#u8 by rw [ROOT]; rfl,
      Std.lift, call]
    exact finish
  · rw [post]
    unfold result compressed root32
    rw [words_rust, pad, zeroPad, flags, size]

theorem scalar (native : C1 host) (n : Usize) (x : S U8) (t : U64) (cv : CV) (f : U8)
    (p : platform.Platform) (w : n = 16#usize ∨ n = 32#usize) (h : x.val.length ≤ 64) :
    ∃ out, ffi_packed.compress_one_at n x t cv f p = ok out ∧
      out.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take n.val := by
  apply scalar_from_call n x t cv f p w h
  intro b pad
  have len : (word x.len.val : U8).val = x.val.length := by
    change (word x.val.length : U8).val = _
    exact wval (by rw [UScalarTy.U8_numBits_eq]; omega)
  have bound : (word x.len.val : U8).val ≤ 64 := len ▸ h
  rw [compress_ok native p cv b _ t (root f) bound (fun h32 => pad_zeroTail x b pad (len ▸ h32)), len]

/-- **Zero-Assembly-Hypothesis `compress_one_at`:** For `0..=32`-byte inputs on
    Zen 5 (`AVX512` + `wide_avx512 = true`), `compress_one_at` matches C2SP
    purely from the extracted Rust compression proof (no `C1` premise!). -/
theorem scalar_zen5_le32 (hw : host.wide = ok true) (n : Usize) (x : S U8) (t : U64) (cv : CV)
    (f : U8) (w : n = 16#usize ∨ n = 32#usize) (h : x.val.length ≤ 32) :
    ∃ out, ffi_packed.compress_one_at n x t cv f platform.Platform.AVX512 = ok out ∧
      out.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take n.val := by
  apply scalar_from_call n x t cv f platform.Platform.AVX512 w (by omega)
  intro b pad
  have len : (word x.len.val : U8).val = x.val.length := by
    change (word x.val.length : U8).val = _
    exact wval (by rw [UScalarTy.U8_numBits_eq]; omega)
  rw [compress_zen5_le32 hw cv b _ t (root f) (len ▸ h) (pad_zeroTail x b pad h), len]
end OneBlock
