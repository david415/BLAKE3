import Packed
import Initial

/-! Public x86-64 `TreeHasher` calls (`new`, `on_this_core`, `compress_at`,
    `Hash::as_bytes`), including the zero-assembly-hypothesis end-to-end proof
    `zen5_le32_no_asm` for `0..=32`-byte inputs on Zen 5. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked
namespace OneBlock

def Ready (host : Runtime) := ∃ p, @platform.Platform.detect host = ok p
variable [host : Runtime]

/-- On x86-64, `own_core()` returns the detected platform unchanged (no shared
    SME2 accelerator). -/
theorem selected (s : TreeHasher) (p : platform.Platform) (h : platform.Platform.detect = ok p) :
    s.platform = ok p := by
  cases e : s.on_this_core <;>
    simp [TreeHasher.platform, platform.Platform.own_core, h, e]

theorem selected_compressor (s : Compressor) (p : platform.Platform) (h : platform.Platform.detect = ok p) :
    s.platform = ok p := by
  cases e : s.on_this_core <;>
    simp [Compressor.platform, platform.Platform.own_core, h, e]

omit host in
private theorem size32 (k : KeyWords) (m : UInt32) (b : ByteArray) (t : UInt64) :
    (root32 k m b t).length = 32 := by
  rw [root32, Blake3.bytesLE, List.toList_toArray]
  exact (encodedLength _).trans (by rw [Vector.length_toList])

theorem compress_at (startup : Ready host) (native : C1 host) (s : Compressor)
    (x : S U8) (t : U64) (h : x.val.length ≤ 64) :
    ∃ out, s.compress_at x t = ok out ∧
      out.val.map byte = root32 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) t.val.toUInt64 := by
  obtain ⟨p, hp⟩ := startup
  obtain ⟨out, run, post⟩ := scalar native 32#usize x t s.domain.key s.domain.flags p (.inr rfl) h
  refine ⟨out, ?_, ?_⟩
  · simp only [Compressor.compress_at, domain.Domain.impl.key, domain.Domain.impl.flags, bind_ok,
      selected_compressor s p hp, run, Hash.from_bytes]
  · rw [List.take_of_length_le (by rw [size32, lit])] at post
    exact post

theorem too_long (startup : Ready host) (s : Compressor) (x : S U8) (t : U64)
    (h : x.val.length > 64) : s.compress_at x t = fail .panic := by
  obtain ⟨p, hp⟩ := startup
  simp only [Compressor.compress_at, domain.Domain.impl.key, domain.Domain.impl.flags, bind_ok,
    selected_compressor s p hp, rejected _ _ _ _ _ _ h, bind_fail]

variable [pending : Pending] [hot : RootCalls]
variable {m : Mode} {k : KeyWords} {f : UInt32}

/-- **Zero-Assembly-Hypothesis End-to-End Public API Theorem:** On Zen 5
    (`detect = ok AVX512`, `wide_avx512 = ok true`), the entire public pipeline
    `Compressor::new -> optional on_this_core -> compress_at -> Hash::as_bytes`
    for ALL `0..=32`-byte inputs and ALL `u64` counters equals C2SP without ANY
    native assembly hypothesis (`C1` is NOT assumed!). -/
theorem zen5_le32_no_asm (hd : platform.Platform.detect = ok platform.Platform.AVX512)
    (hw : host.wide = ok true) (mode : DomainOf host m k f)
    (own : Bool) (x : S U8) (t : U64) (h : x.val.length ≤ 32) :
    call m own x t = ok (root32 k f (bytes x.val) t.val.toUInt64) := by
  obtain ⟨d, init, keys, flags⟩ := setup_compressor mode
  have useCore : (if own then Compressor.impl.on_this_core ⟨d, false⟩ else ok ⟨d, false⟩) = ok ⟨d, own⟩ := by
    cases own <;> rfl
  obtain ⟨out, run, post⟩ := scalar_zen5_le32 hw 32#usize x t d.key d.flags (.inr rfl) h
  rw [List.take_of_length_le (by rw [size32, lit])] at post
  simp only [call, init, bind_ok, useCore, Compressor.compress_at, domain.Domain.impl.key,
    domain.Domain.impl.flags, selected_compressor _ _ hd, run, Hash.from_bytes, Hash.as_bytes, post, keys, flags]
end OneBlock
