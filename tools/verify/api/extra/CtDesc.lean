import Contract

/-! Proofs for constant-time slice comparison (`ct::eq_slice_32`), value views
    (`ContextKey`, `Hash::as_slice`, `HexHash::as_bytes`), and C ABI descriptor
    zero-padding (`output_common::Input::new`). -/
open Aeneas Aeneas.Std Result extra_api
namespace ExtraVerify

/-- **Theorem (`ExtraVerify.eq_slice_32_wrong_len`):** `ct::eq_slice_32`
    immediately returns `ok false` for any slice whose length differs from 32,
    without calling `ct::eq_32`. -/
theorem eq_slice_32_wrong_len [rt : ExtraRuntime] (a : CvBytes) (b : Slice U8)
    (hlen : b.val.length ≠ 32) :
    ct.eq_slice_32 a b = ok false := by
  have hne : b.len ≠ 32#usize := by
    intro h; apply hlen
    have := congrArg UScalar.val h
    simpa [Slice.len] using this
  simp only [ct.eq_slice_32, core.array.TryFromSharedArraySlice.try_from, hne, ↓reduceDIte, bind_ok]

/-- **Theorem (`ExtraVerify.eq_slice_32_exact`):** Under `ExtraContract`
    (`ct::eq_32` exactness), `ct::eq_slice_32 a b = ok (decide (b.val = a.val))`
    for every slice `b`. -/
theorem eq_slice_32_exact [rt : ExtraRuntime] (hc : ExtraContract rt)
    (a : CvBytes) (b : Slice U8) :
    ct.eq_slice_32 a b = ok (decide (b.val = a.val)) := by
  by_cases hlen : b.val.length = 32
  · have hlen' : b.len = 32#usize := by
      apply UScalar.eq_of_val_eq; simpa [Slice.len] using hlen
    simp only [ct.eq_slice_32, core.array.TryFromSharedArraySlice.try_from, hlen', ↓reduceDIte,
               bind_ok, ct.eq_32, hc.ct_eq_32_exact]
    congr 1
    simp only [decide_eq_decide]
    constructor
    · intro h
      have hv := congrArg Std.Array.val h
      rw [Std.Array.from_val] at hv
      exact hv.symm
    · intro h
      exact Std.Array.ext a _ (by rw [Std.Array.from_val]; exact h.symm)
  · have hne : b.val ≠ a.val := fun h => hlen (by rw [h, a.property]; rfl)
    rw [eq_slice_32_wrong_len a b hlen]
    simp [hne]

/-- **Theorem (`ExtraVerify.context_key_roundtrip`):** `ContextKey::from_bytes`
    and `ContextKey::as_bytes` form an exact 32-byte bijection. -/
theorem context_key_roundtrip [ExtraRuntime] (bs : CvBytes) :
    (do let ck ← ContextKey.from_bytes bs; ContextKey.as_bytes ck) = ok bs := by
  simp only [ContextKey.from_bytes, ContextKey.as_bytes, bind_ok]

/-- **Theorem (`ExtraVerify.hash_as_slice_exact`):** `Hash::as_slice` returns
    the exact 32-byte slice view of `h` without copying or truncation. -/
theorem hash_as_slice_exact [ExtraRuntime] (h : Hash) :
    ∃ s : Slice U8, Hash.as_slice h = ok s ∧ s.val = h.val :=
  ⟨h.to_slice, rfl, by simp [Std.Array.to_slice]⟩

/-- **Theorem (`ExtraVerify.hex_hash_as_bytes_exact`):** `HexHash::as_bytes`
    returns the exact 64-byte inline ASCII buffer of `h`. -/
theorem hex_hash_as_bytes_exact [ExtraRuntime] (h : HexHash) :
    HexHash.as_bytes h = ok h := rfl

/-- **Theorem (`ExtraVerify.input_new_zero_pad`):** `output_common::Input::new`
    preserves all four fields verbatim and initializes all 6 trailing C ABI
    padding bytes to `0` (preventing uninitialized memory in SIMD descriptors). -/
theorem input_new_zero_pad [ExtraRuntime]
    (block : Std.Array U8 64#usize) (cv : CV) (len flags : U8) :
    ∃ inp : output_common.Input,
      output_common.Input.new block cv len flags = ok inp ∧
      inp.block = block ∧
      inp.cv = cv ∧
      inp.len = len ∧
      inp.flags = flags ∧
      inp._pad.val = [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by
  refine ⟨⟨block, cv, len, flags, Std.Array.repeat 6#usize 0#u8⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change (Std.Array.repeat 6#usize 0#u8).val = [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
  decide

end ExtraVerify
