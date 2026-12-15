import Contract

/-! Proofs for heap-backed owning batch types in `threads/src/block.rs`:
    `OwnedBatch::{new, message_len, len, is_empty, blocks, into_blocks, blocks_mut}`
    and `Packed::<N>::{FITS, new}` across both `dev` and `release`. -/
open Aeneas Aeneas.Std Result threads_std Checked
namespace StdioVerify

def blocksPerNat (n : Nat) : Nat := max 1 ((n + 63) / 64)

private theorem ord_usize_max_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdUsize.max
  by_cases h : b.val < a.val <;> simp [h] <;> omega

private theorem blocks_per_exact (len : Usize) :
    ∃ out : Usize, blake3_servil_core.__private.blocks_per len = ok out ∧
      out.val = blocksPerNat len.val := by
  obtain ⟨q, hq, hle, hlt⟩ := Checked.succeeds
    (core.num.Usize.div_ceil.spec_bounds len 64#usize (by decide))
  have hqv : q.val = (len.val + 63) / 64 := by
    change len.val ≤ q.val * 64 at hle; change q.val * 64 < len.val + 64 at hlt; omega
  refine ⟨core.cmp.impls.OrdUsize.max q 1#usize, ?_, ?_⟩
  · unfold blake3_servil_core.__private.blocks_per
    simp only [hq, bind_ok]
  · rw [ord_usize_max_val, hqv]; unfold blocksPerNat
    change max ((len.val + 63) / 64) 1 = max 1 ((len.val + 63) / 64); omega

private theorem checked_next_multiple_64_ok (len : Usize) (h : len.val ≤ UScalar.max .Usize - 63) :
    ∃ m : Usize, core.num.Usize.checked_next_multiple_of len 64#usize = ok (some m) ∧
      m.val = 64 * ((len.val + 63) / 64) := by
  have h64 : (64#usize : Usize).val = 64 := rfl
  have hpos := Nat.two_pow_pos UScalarTy.Usize.numBits
  have hfit : len.val + (if len.val % 64 = 0 then 0 else 64 - len.val % 64) ≤ UScalar.max .Usize := by
    split <;> omega
  refine ⟨UScalar.ofNatCore (len.val + (if len.val % 64 = 0 then 0 else 64 - len.val % 64))
      (by rw [UScalar.max] at hfit; omega), ?_, ?_⟩
  · unfold core.num.Usize.checked_next_multiple_of
    simp only [h64, show (64 : Nat) ≠ 0 by decide, ↓reduceIte, hfit, ↓reduceDIte]
  · rw [UScalar.ofNatCore_val_eq]; split <;> omega

private theorem checked_next_multiple_64_overflow (len : Usize) (h : UScalar.max .Usize - 63 < len.val) :
    core.num.Usize.checked_next_multiple_of len 64#usize = ok none := by
  have h64 : (64#usize : Usize).val = 64 := rfl
  have hmax_mod : (UScalar.max .Usize + 1) % 64 = 0 := by
    rw [UScalar.max]
    rcases System.Platform.numBits_eq with e | e <;> (rw [UScalarTy.Usize_numBits_eq, e]; decide)
  have hle_max : len.val ≤ UScalar.max .Usize := by have := len.hBounds; rw [UScalar.max]; omega
  have hrem_nz : len.val % 64 ≠ 0 := by omega
  have hnofit : ¬ (len.val + (if len.val % 64 = 0 then 0 else 64 - len.val % 64) ≤ UScalar.max .Usize) := by
    simp only [hrem_nz, ↓reduceIte]; omega
  unfold core.num.Usize.checked_next_multiple_of
  simp only [h64, show (64 : Nat) ≠ 0 by decide, ↓reduceIte, hnofit, ↓reduceDIte]

private theorem expect_some {α : Type _} (x : α) (s : Str) :
    core.option.Option.expect (some x) s = ok x := rfl
private theorem expect_none {α : Type _} (s : Str) :
    core.option.Option.expect (none : Option α) s = fail .panic := rfl

/-- **Theorem (`StdioVerify.owned_batch_new_exact`):** When `message_len ≤ Usize.max - 63`
    and `blocksPerNat message_len * count ≤ Usize.max`, `OwnedBatch::new` allocates
    exactly `blocksPerNat message_len * count` zero-filled 64-byte blocks. -/
theorem owned_batch_new_exact [StdioRuntime] (message_len count : Usize)
    (hfit : message_len.val ≤ UScalar.max .Usize - 63)
    (hcap : blocksPerNat message_len.val * count.val ≤ UScalar.max .Usize) :
    ∃ ob : block.OwnedBatch,
      block.OwnedBatch.new message_len count = ok ob ∧
      ob.message_len = message_len ∧
      ob.blocks.val = List.replicate (blocksPerNat message_len.val * count.val)
        (Std.Array.repeat 64#usize 0#u8) := by
  obtain ⟨m, hm, _⟩ := checked_next_multiple_64_ok message_len hfit
  obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact message_len
  have hspec := Usize.checked_mul_bv_spec bp count
  cases hcm : Usize.checked_mul bp count with
  | none =>
    rw [hcm] at hspec
    have hm1 : Usize.max = UScalar.max .Usize := by rw [Usize.max, Usize.numBits, UScalar.max]
    rw [hm1, hbpv] at hspec; omega
  | some n =>
    rw [hcm] at hspec
    have hnv : n.val = blocksPerNat message_len.val * count.val := by rw [hspec.2.1, hbpv]
    obtain ⟨v, hv, hv_val, _⟩ := Checked.succeeds
      (alloc.vec.from_elem_global_spec blake3_servil_core.block.Block.Insts.CoreCloneClone
        (Std.Array.repeat 64#usize 0#u8) n rfl)
    refine ⟨{ blocks := v, message_len }, ?_, rfl, by rw [hv_val, hnv]⟩
    have hclo : block.OwnedBatch.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once
        (message_len, count) m = ok (some n) := by
      unfold block.OwnedBatch.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once
      change (do let i2 ← blake3_servil_core.__private.blocks_per message_len; ok (i2.checked_mul count)) = _
      rw [hbp]; simp [hcm]
    unfold block.OwnedBatch.new blake3_servil_core.BLOCK_LEN
           core.option.Option.and_then
           block.OwnedBatch.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize
           blake3_servil_core.block.Block.ZERO
    simp only [bind_ok, hm, hclo, expect_some, hv]

/-- **Theorem (`StdioVerify.owned_batch_new_refuses_slot_overflow`):** When
    `message_len > Usize.max - 63`, `OwnedBatch::new` panics. -/
theorem owned_batch_new_refuses_slot_overflow [StdioRuntime] (message_len count : Usize)
    (hover : UScalar.max .Usize - 63 < message_len.val) :
    block.OwnedBatch.new message_len count = fail .panic := by
  have hm := checked_next_multiple_64_overflow message_len hover
  unfold block.OwnedBatch.new blake3_servil_core.BLOCK_LEN core.option.Option.and_then
  simp only [bind_ok, hm, expect_none, bind_fail]

/-- **Theorem (`StdioVerify.owned_batch_new_refuses_mul_overflow`):** When
    `blocksPerNat message_len * count > Usize.max`, `OwnedBatch::new` panics. -/
theorem owned_batch_new_refuses_mul_overflow [StdioRuntime] (message_len count : Usize)
    (hfit : message_len.val ≤ UScalar.max .Usize - 63)
    (hover : UScalar.max .Usize < blocksPerNat message_len.val * count.val) :
    block.OwnedBatch.new message_len count = fail .panic := by
  obtain ⟨m, hm, _⟩ := checked_next_multiple_64_ok message_len hfit
  obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact message_len
  have hcm : Usize.checked_mul bp count = none := by
    have hspec := Usize.checked_mul_bv_spec bp count
    cases h : Usize.checked_mul bp count with
    | none => rfl
    | some z =>
      rw [h] at hspec
      have hm1 : Usize.max = UScalar.max .Usize := by rw [Usize.max, Usize.numBits, UScalar.max]
      rw [hm1, hbpv] at hspec; omega
  have hclo : block.OwnedBatch.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once
      (message_len, count) m = ok none := by
    unfold block.OwnedBatch.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once
    change (do let i2 ← blake3_servil_core.__private.blocks_per message_len; ok (i2.checked_mul count)) = _
    rw [hbp]; simp [hcm]
  unfold block.OwnedBatch.new blake3_servil_core.BLOCK_LEN
         core.option.Option.and_then
         block.OwnedBatch.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize
  simp only [bind_ok, hm, hclo, expect_none, bind_fail]

/-- **Theorem (`StdioVerify.owned_batch_accessors_exact`):** `OwnedBatch`
    accessors return exact length, emptiness, and slice views without division
    by zero. -/
theorem owned_batch_accessors_exact [StdioRuntime] (ob : block.OwnedBatch) :
    block.OwnedBatch.impl.message_len ob = ok ob.message_len ∧
    block.OwnedBatch.into_blocks ob = ok ob.blocks ∧
    block.OwnedBatch.impl.blocks ob = ok (alloc.vec.Vec.deref ob.blocks) ∧
    block.OwnedBatch.is_empty ob = ok (decide (ob.blocks.val = [])) ∧
    ∃ n : Usize, block.OwnedBatch.len ob = ok n ∧
      n.val = ob.blocks.val.length / blocksPerNat ob.message_len.val := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · unfold block.OwnedBatch.is_empty alloc.vec.Vec.is_empty
    simp [alloc.vec.Vec.length]
  · obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact ob.message_len
    have hpos : bp.val ≠ 0 := by rw [hbpv]; unfold blocksPerNat; omega
    obtain ⟨n, hn, hnv⟩ := UScalar.div_spec (alloc.vec.Vec.len ob.blocks) hpos
    refine ⟨n, ?_, by rw [hnv, hbpv]; rfl⟩
    unfold block.OwnedBatch.len
    simp only [hbp, bind_ok, hn]

/-- **Theorem (`StdioVerify.owned_batch_blocks_mut_valid`):** When
    `message_len > 0` and `message_len % 64 = 0`, `OwnedBatch::blocks_mut`
    exposes the mutable backing slice and its writeback preserves `message_len`. -/
theorem owned_batch_blocks_mut_valid [StdioRuntime] (ob : block.OwnedBatch)
    (hpos : 0 < ob.message_len.val) (hmod : ob.message_len.val % 64 = 0) :
    ∃ (s : Slice blake3_servil_core.block.Block)
      (back : Slice blake3_servil_core.block.Block → block.OwnedBatch),
      block.OwnedBatch.blocks_mut ob = ok (s, back) ∧
      s.val = ob.blocks.val ∧
      ∀ s', (back s').message_len = ob.message_len ∧ (back s').blocks.val = s'.val := by
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.rem_spec (x := ob.message_len) (y := 64#usize) (by decide))
  have hr0 : r = 0#usize := UScalar.eq_of_val_eq (by rw [hrv]; exact hmod)
  have hgt0 : ob.message_len > 0#usize := (UScalar.lt_equiv ..).mpr hpos
  refine ⟨ob.blocks.slice, fun s' => { ob with blocks := { slice := s' } }, ?_, rfl, fun _ => ⟨rfl, rfl⟩⟩
  unfold block.OwnedBatch.blocks_mut blake3_servil_core.BLOCK_LEN
  simp only [bind_ok, hr, hr0, hgt0, ↓reduceIte, Std.lift, alloc.vec.Vec.deref_mut]
  rfl

/-- **Theorem (`StdioVerify.owned_batch_blocks_mut_refuses`):** When
    `message_len = 0` or `message_len % 64 ≠ 0`, `OwnedBatch::blocks_mut` panics. -/
theorem owned_batch_blocks_mut_refuses [StdioRuntime] (ob : block.OwnedBatch)
    (hbad : ob.message_len.val = 0 ∨ ob.message_len.val % 64 ≠ 0) :
    block.OwnedBatch.blocks_mut ob = fail .panic := by
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.rem_spec (x := ob.message_len) (y := 64#usize) (by decide))
  unfold block.OwnedBatch.blocks_mut blake3_servil_core.BLOCK_LEN
  by_cases hmod : ob.message_len.val % 64 = 0
  · have hm0 : ob.message_len.val = 0 := by rcases hbad with h | h <;> [exact h; exact absurd hmod h]
    have hr0 : r = 0#usize := UScalar.eq_of_val_eq (by rw [hrv]; exact hmod)
    have hngt0 : ¬ (ob.message_len > 0#usize) := fun h => by
      have := (UScalar.lt_equiv ..).mp h; change 0 < ob.message_len.val at this; omega
    simp only [bind_ok, hr, hr0, hngt0, ↓reduceIte,
               threads_std.core.fmt.rt.Argument.new_display, threads_std.core.fmt.Arguments.new]
  · have hrne : r ≠ 0#usize := fun e => by have hv := congrArg UScalar.val e; rw [hrv] at hv; exact hmod hv
    simp only [bind_ok, hr, hrne, ↓reduceIte,
               threads_std.core.fmt.rt.Argument.new_display, threads_std.core.fmt.Arguments.new]

/-- **Theorem (`StdioVerify.packed_fits_exact`):** `Packed::<N>::FITS` succeeds
    iff `N ∈ {16, 32, 64}` and fails with `assertionFailure` for every other width. -/
theorem packed_fits_exact [StdioRuntime] (N : Usize) :
    (N.val = 16 ∨ N.val = 32 ∨ N.val = 64 → block.Packed.FITS N = ok ()) ∧
    (N.val ≠ 16 ∧ N.val ≠ 32 ∧ N.val ≠ 64 → block.Packed.FITS N = fail .assertionFailure) := by
  constructor
  · intro h
    unfold block.Packed.FITS
    rcases h with h16 | h32 | h64
    · have e : N = 16#usize := UScalar.eq_of_val_eq h16; simp [e, massert]
    · have e : N = 32#usize := UScalar.eq_of_val_eq h32; simp [e, massert]
    · have e : N = 64#usize := UScalar.eq_of_val_eq h64; simp [e, massert]
  · intro ⟨h16, h32, h64⟩
    have n16 : N ≠ 16#usize := fun e => h16 (by rw [e]; rfl)
    have n32 : N ≠ 32#usize := fun e => h32 (by rw [e]; rfl)
    have n64 : N ≠ 64#usize := fun e => h64 (by rw [e]; rfl)
    unfold block.Packed.FITS
    simp [n16, n32, n64, massert]

/-- **Theorem (`StdioVerify.packed_new_exact`):** For `N ∈ {16, 32, 64}` and
    `count * N ≤ Usize.max`, `Packed::<N>::new count` allocates exactly
    `ceil(count * N / 128)` zeroed 128-byte cache lines. -/
theorem packed_new_exact [StdioRuntime] (N count : Usize)
    (hN : N.val = 16 ∨ N.val = 32 ∨ N.val = 64)
    (hcap : count.val * N.val ≤ UScalar.max .Usize) :
    ∃ p : block.Packed N,
      block.Packed.new N count = ok p ∧
      p.count = count ∧
      p.lines.val = List.replicate ((count.val * N.val + 127) / 128)
        (Std.Array.repeat 128#usize 0#u8) := by
  have hfits := (packed_fits_exact N).1 hN
  have hspec := Usize.checked_mul_bv_spec count N
  cases hcm : Usize.checked_mul count N with
  | none =>
    rw [hcm] at hspec
    have hm1 : Usize.max = UScalar.max .Usize := by rw [Usize.max, Usize.numBits, UScalar.max]
    rw [hm1] at hspec; omega
  | some b =>
    rw [hcm] at hspec
    obtain ⟨lines, hl, hle, hlt⟩ := Checked.succeeds
      (core.num.Usize.div_ceil.spec_bounds b 128#usize (by decide))
    have hlv : lines.val = (count.val * N.val + 127) / 128 := by
      change b.val ≤ lines.val * 128 at hle; change lines.val * 128 < b.val + 128 at hlt
      rw [hspec.2.1] at hle hlt; omega
    obtain ⟨v, hv, hv_val, _⟩ := Checked.succeeds
      (alloc.vec.from_elem_global_spec block.Line.Insts.CoreCloneClone
        (Std.Array.repeat 128#usize 0#u8) lines rfl)
    refine ⟨{ lines := v, count }, ?_, rfl, by rw [hv_val, hlv]⟩
    unfold block.Packed.new
    simp only [hfits, bind_ok, Std.lift, hcm, expect_some, hl, hv]

/-- **Theorem (`StdioVerify.packed_new_refuses_overflow`):** For `N ∈ {16, 32, 64}`
    and `count * N > Usize.max`, `Packed::<N>::new count` panics. -/
theorem packed_new_refuses_overflow [StdioRuntime] (N count : Usize)
    (hN : N.val = 16 ∨ N.val = 32 ∨ N.val = 64)
    (hover : UScalar.max .Usize < count.val * N.val) :
    block.Packed.new N count = fail .panic := by
  have hfits := (packed_fits_exact N).1 hN
  have hcm : Usize.checked_mul count N = none := by
    have hspec := Usize.checked_mul_bv_spec count N
    cases h : Usize.checked_mul count N with
    | none => rfl
    | some _ =>
      rw [h] at hspec
      have hm1 : Usize.max = UScalar.max .Usize := by rw [Usize.max, Usize.numBits, UScalar.max]
      rw [hm1] at hspec; omega
  unfold block.Packed.new
  simp only [hfits, bind_ok, Std.lift, hcm, expect_none, bind_fail]

end StdioVerify
