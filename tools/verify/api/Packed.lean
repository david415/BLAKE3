import Kernel
import Encode

/-! Valid and refused sizes at the common scalar tail. The width is a Rust
    compile-time assertion. `count` below is the original unpadded length. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace OneBlock

-- Shared with the separate `hash_one_block_root` path (Hot.lean).
theorem narrow (x : Usize) (h : x.val ≤ 64) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Ok (word x.val)) := by
  have hm : x.val ≤ UScalar.max .U8 := by rw [UScalar.max,UScalarTy.U8_numBits_eq]; omega
  have ht : x.val < 2^UScalarTy.U8.numBits := by rw [UScalarTy.U8_numBits_eq]; omega
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    hm, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,wval ht,Nat.mod_eq_of_lt ht]

def root (f : U8) : U8 := f ||| 1#u8 ||| 2#u8 ||| 8#u8

theorem flags (f : U8) : (root f).val.toUInt32 =
    (f.val.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END ||| Blake3.ROOT) := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h,root,UScalar.val_or,UScalar.val_or,UScalar.val_or,UInt32.toNat_or,UInt32.toNat_or,UInt32.toNat_or,h]
  rfl

def emptyBlock := Std.Array.repeat 64#usize 0#u8

theorem buffer (x : S U8) (h : x.val.length ≤ 64) :
    ∃ (s : S U8) (back : S U8 → Block),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) emptyBlock ⟨x.len⟩ = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s x = ok x ∧
      (back x).val = x.val ++ List.replicate (64-x.val.length) 0#u8 := by
  obtain ⟨⟨s,back⟩,view,_,hs,hb⟩ := succeeds
    (Std.Array.index_mut_SliceIndexRangeToUsizeSlice emptyBlock ⟨x.len⟩
      ((UScalar.le_equiv x.len 64#usize).mpr (by simpa using h)))
  refine ⟨s,back,view,copy s x hs,?_⟩
  rw [hb,emptyBlock,Std.Array.repeat,Std.Array.from_val,lit]
  simp only [List.setSlice!,List.take_zero,List.length_replicate,Nat.sub_zero,Nat.min_eq_left h,
    List.take_length,List.nil_append,Nat.zero_add,List.drop_replicate]

variable [host : Runtime]

/-- AArch64 `compress_one_at_le32` contract (`blake3_servil_aarch64_compress_at{16,32}`,
    Z3-proved in `tools/verify/prove_packed_aarch64.py` for all `block_len`, `flags`,
    `counter`, `key`, `input`, and `trunc16`). -/
def Short (host : Runtime) : Prop :=
  ∀ (n : Usize) (x : S U8) (t : U64) (cv : CV) (f : U8),
    (n = 16#usize ∨ n = 32#usize) → x.val.length ≤ 32 →
    ∃ out, host.short n x t cv (root f) = ok out ∧
      out.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take n.val

/-- The rejection uses neither C1 nor a size assumption on the oversized
    slice. No statement about the panic payload or unwind behavior. -/
theorem rejected (n : Usize) (x : S U8) (t : U64) (cv : CV) (f : U8) (p : platform.Platform)
    (h : x.val.length > 64) :
    ffi_packed.compress_one_at n x t cv f p = fail .panic := by
  have ng : ¬ x.len ≤ BLOCK_LEN := by simp [UScalar.le_equiv, BLOCK_LEN, h]
  simp only [ffi_packed.compress_one_at, bind_ok, ng, ↓reduceIte,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, core.fmt.rt.Argument, core.fmt.Arguments]

/-- Success (hence neither panic nor divergence) and exactly the requested
    prefix, for arbitrary key, flags, counter, input contents and platform. -/
theorem scalar (native : C1 host) (short : Short host) (n : Usize) (x : S U8) (t : U64) (cv : CV) (f : U8)
    (p : platform.Platform) (w : n = 16#usize ∨ n = 32#usize) (h : x.val.length ≤ 64) :
    ∃ out, ffi_packed.compress_one_at n x t cv f p = ok out ∧
      out.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take n.val := by
  have hx : x.len ≤ BLOCK_LEN := by simp [UScalar.le_equiv, BLOCK_LEN,h]
  by_cases h32 : x.val.length ≤ 32
  · have hle : x.len ≤ 32#usize := by simp [UScalar.le_equiv, h32]
    obtain ⟨out, run, post⟩ := short n x t cv f w h32
    refine ⟨out, ?_, post⟩
    unfold root at run
    simp only [ffi_packed.compress_one_at, hx, hle, ↓reduceIte, bind_ok,
      show CHUNK_START = ok 1#u8 by rw [CHUNK_START]; rfl,
      show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl,
      show ROOT = ok 8#u8 by rw [ROOT]; rfl,
      Std.lift, ffi_packed.compress_one_at_le32]
    exact run
  · have hgt : ¬ x.len ≤ 32#usize := by simp [UScalar.le_equiv, h32]
    obtain ⟨s,back,view,cp,pad⟩ := buffer x h
    let count : U8 := word x.len.val
    have len : count.val = x.val.length := by
      change (word x.val.length : U8).val = _
      exact wval (by rw [UScalarTy.U8_numBits_eq]; omega)
    have bound : count.val ≤ 64 := len ▸ h
    have conv : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x.len = ok (.Ok count) :=
      narrow x.len (by simpa using h)
    let result := compressed cv (back x) t count.val (root f).val
    have call : p.compress_in_place cv (back x) count t (root f) = ok result := by
      rw [dispatch _ _ _ _ _ _ bound,native _ _ _ _ _ bound]
    obtain ⟨out,finish,post⟩ := Encode.output result n w
    refine ⟨out, ?_, ?_⟩
    · unfold emptyBlock at view
      unfold root at call
      simp only [ffi_packed.compress_one_at,hx,hgt,↓reduceIte,view,bind_ok,uncurry_apply_pair,cp,
        conv,core.result.Result.expect,show CHUNK_START = ok 1#u8 by rw [CHUNK_START]; rfl,
        show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl,show ROOT = ok 8#u8 by rw [ROOT]; rfl,
        Std.lift,call]
      exact finish
    · rw [post]
      unfold result compressed root32
      rw [words_rust,pad,zeroPad,len,flags,size]
end OneBlock
