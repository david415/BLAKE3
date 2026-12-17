import ScalarCompress
import Walk.Steps
import Publication

/-! x86-64 compression dispatch (`Platform::compress_in_place`).
    - On `SSE41` and `AVX2`, dispatches to `sse41::compress_in_place` (Z3-proved in `prove_x86.py`).
    - On `AVX512`, dispatches to the pure-Rust `compress_in_place_x86_scalar_le32`
      (proved directly in `ScalarCompress.lean` with ZERO assembly hypothesis!)
      when `wide_avx512()` is true and `block_len <= 32`, and otherwise to
      `avx512::compress_in_place` (Z3-proved in `prove_x86.py`). -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace OneBlock

def compressed (cv : CV) (b : Block) (t : U64) (n f : Nat) : CV :=
  rust (Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv) (Blake3.wordsLE (bytes b.val) 0 16)
    t.val.toUInt64 n.toUInt32 f.toUInt32))

def zeroTail (b : Block) : Prop :=
  ∀ j : Nat, 32 ≤ j → (hj : j < 64) → b.val[j]'(by rw [b.property, lit]; exact hj) = 0#u8

/-- Native x86-64 single-block compression premise (`prove_x86.py`).
    Does NOT cover the Zen-5 `block_len ≤ 32` scalar path, which is proved
    purely in Lean (`X86Scalar.compress_eq`). -/
def C1 (host : Runtime) : Prop :=
  (∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8), n.val ≤ 64 →
    host.sse41 cv b n t f = ok (compressed cv b t n.val f.val)) ∧
  (∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8), n.val ≤ 64 →
    host.avx512 cv b n t f = ok (compressed cv b t n.val f.val)) ∧
  (∃ w : Bool, host.wide = ok w)

abbrev exampleHost (p : platform.Platform) (w : Bool := true) : Runtime where
  sse41 cv b n t f := ok (compressed cv b t n.val f.val)
  avx512 cv b n t f := ok (compressed cv b t n.val f.val)
  wide := ok w
  startup := Launch.warm (Launch.slot 0#u8 (Launch.tag p))

theorem consistent (p : platform.Platform) :
    C1 (exampleHost p) ∧ @platform.Platform.detect (exampleHost p) = ok p :=
  ⟨⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ⟨true, rfl⟩⟩, Launch.published _ 0#u8 p rfl⟩

variable [host : Runtime]

/-- **Zero-Assembly-Hypothesis Dispatch:** On Zen 5 (`AVX512` with
    `wide_avx512 = true`) and any `block_len ≤ 32` with zero-padded upper half,
    `Platform::compress_in_place` equals C2SP `Blake3.BLAKE3_COMPRESS` without
    requiring `C1` (neither `sse41` nor `avx512` assembly is invoked). -/
theorem compress_zen5_le32 (hw : host.wide = ok true) (cv : CV) (b : Block)
    (n : U8) (t : U64) (f : U8) (hn : n.val ≤ 32) (hz : zeroTail b) :
    platform.Platform.AVX512.compress_in_place cv b n t f =
      ok (compressed cv b t n.val f.val) := by
  have check : core.convert.num.FromUsizeU8.from n ≤ BLOCK_LEN := by
    rw [UScalar.le_equiv, BLOCK_LEN, lit]
    change (UScalar.cast .Usize n).val ≤ 64
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (Walk.small (by omega))]; omega
  have hle : n ≤ 32#u8 := (UScalar.le_equiv n 32#u8).mpr (by simpa using hn)
  simp only [platform.Platform.compress_in_place, Std.lift, bind_ok, massert, check, ↓reduceIte,
    trace.counted, platform.Platform.compress_in_place_raw, platform.wide_avx512, hw, hle]
  exact X86Scalar.compress_eq cv b n t f hz

/-- Full x86-64 `Platform::compress_in_place` correctness across `SSE41`,
    `AVX2`, and `AVX512` (both wide/Zen-5 and standard). -/
theorem compress_ok (native : C1 host) (p : platform.Platform) (cv : CV) (b : Block)
    (n : U8) (t : U64) (f : U8) (hn : n.val ≤ 64) (hz : n.val ≤ 32 → zeroTail b) :
    p.compress_in_place cv b n t f = ok (compressed cv b t n.val f.val) := by
  have check : core.convert.num.FromUsizeU8.from n ≤ BLOCK_LEN := by
    rw [UScalar.le_equiv, BLOCK_LEN, lit]
    change (UScalar.cast .Usize n).val ≤ 64
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (Walk.small (by omega))]; exact hn
  obtain ⟨hsse, havx, ⟨w, hw⟩⟩ := native
  cases p
  · simp only [platform.Platform.compress_in_place, Std.lift, bind_ok, massert, check, ↓reduceIte,
      trace.counted, platform.Platform.compress_in_place_raw, sse41.compress_in_place]
    exact hsse cv b n t f hn
  · simp only [platform.Platform.compress_in_place, Std.lift, bind_ok, massert, check, ↓reduceIte,
      trace.counted, platform.Platform.compress_in_place_raw, sse41.compress_in_place]
    exact hsse cv b n t f hn
  · simp only [platform.Platform.compress_in_place, Std.lift, bind_ok, massert, check, ↓reduceIte,
      trace.counted, platform.Platform.compress_in_place_raw, platform.wide_avx512, hw]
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
end OneBlock
