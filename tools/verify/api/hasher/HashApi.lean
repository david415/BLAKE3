import Contract

/-! Verification of `Hash::{as_bytes, from_bytes, from_slice}` and `convenience::hash`. -/
open Aeneas Aeneas.Std Result hasher_api Checked
namespace HasherVerify

/-- **Theorem (`HasherVerify.hash_bytes_roundtrip`):** `Hash::from_bytes` and `Hash::as_bytes`
    are exact inverses. -/
theorem hash_bytes_roundtrip [HasherRuntime] (h : Hash) (b : Std.Array U8 32#usize) :
    (do let a ← Hash.as_bytes h; Hash.from_bytes a) = ok h ∧
    (do let x ← Hash.from_bytes b; Hash.as_bytes x) = ok b :=
  ⟨by simp [Hash.as_bytes, Hash.from_bytes], by simp [Hash.as_bytes, Hash.from_bytes]⟩

/-- **Theorem (`HasherVerify.hash_from_slice_ok`):** On any 32-byte slice, `Hash::from_slice`
    succeeds with `Ok h` carrying the exact input bytes. -/
theorem hash_from_slice_ok [HasherRuntime] (s : S U8) (hlen : s.val.length = 32) :
    ∃ h : Hash, Hash.from_slice s = ok (.Ok h) ∧ h.val = s.val := by
  have h32 : s.length = (32#usize).val := by simpa [Slice.length, lit] using hlen
  refine ⟨Std.Array.from s.val h32, ?_, Std.Array.from_val s.val h32⟩
  simp only [Hash.from_slice, core.array.TryFromArrayCopySlice.try_from, h32, ↓reduceDIte,
             bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Hash.from_bytes]

/-- **Theorem (`HasherVerify.hash_from_slice_err`):** On any slice whose length differs from 32,
    `Hash::from_slice` returns `Ok (Err _)`. -/
theorem hash_from_slice_err [HasherRuntime] (s : S U8) (hne : s.val.length ≠ 32) :
    ∃ e, Hash.from_slice s = ok (.Err e) := by
  refine ⟨(), ?_⟩
  simp [Hash.from_slice, core.array.TryFromArrayCopySlice.try_from, hne,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

/-- **Theorem (`HasherVerify.convenience_hash_c2sp`):** `convenience::hash input` invokes
    `hash_serial_cold` with `Blake3.IV` and `flags = 0`, returning the exact 32-byte C2SP
    `Blake3.hash` digest. -/
theorem convenience_hash_c2sp [rt : HasherRuntime] (hc : RuntimeContract rt) (input : S U8) :
    ∃ h : Hash, convenience.hash input = ok h ∧ h.val.map byte = c2spHash input.val := by
  obtain ⟨h, hok, hc2sp⟩ := hc.hash_serial_cold_plain input
  refine ⟨h, ?_, hc2sp⟩
  simp only [convenience.hash, hash_serial_cold, hok]

end HasherVerify
