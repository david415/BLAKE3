import Packed
import Initial

/-! Public AArch64 `TreeHasher` calls. `Ready` and `C1` are different obligations:
    already selected hardware, and the one in-place native compression contract. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked
namespace OneBlock

def Ready (host : Runtime) := ∃ p, @platform.Platform.detect host = ok p
variable [host : Runtime]

theorem selected (s : TreeHasher) (p : platform.Platform) (h : platform.Platform.detect = ok p) :
    s.platform = ok (if s.on_this_core then platform.Platform.NEON else p) := by
  cases p <;> cases e : s.on_this_core <;>
    simp [TreeHasher.platform,platform.Platform.own_core,h,e]

theorem selected_compressor (s : Compressor) (p : platform.Platform) (h : platform.Platform.detect = ok p) :
    s.platform = ok (if s.on_this_core then platform.Platform.NEON else p) := by
  cases p <;> cases e : s.on_this_core <;>
    simp [Compressor.platform,platform.Platform.own_core,h,e]

omit host in
private theorem size32 (k : KeyWords) (m : UInt32) (b : ByteArray) (t : UInt64) :
    (root32 k m b t).length = 32 := by
  rw [root32, Blake3.bytesLE, List.toList_toArray]
  exact (encodedLength _).trans (by rw [Vector.length_toList])

/-- Every existing receiver, every u64 counter, including those beyond the XOF limit. -/
theorem compress_at (startup : Ready host) (native : C1 host) (short : Short host) (s : Compressor)
    (x : S U8) (t : U64) (h : x.val.length ≤ 64) :
    ∃ out, s.compress_at x t = ok out ∧
      out.val.map byte = root32 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) t.val.toUInt64 := by
  obtain ⟨p,hp⟩ := startup
  obtain ⟨out,run,post⟩ := scalar native short 32#usize x t s.domain.key s.domain.flags
    (if s.on_this_core then platform.Platform.NEON else p) (.inr rfl) h
  refine ⟨out,?_,?_⟩
  · simp only [Compressor.compress_at,domain.Domain.impl.key,domain.Domain.impl.flags,bind_ok,
      selected_compressor s p hp,run,Hash.from_bytes]
  · rw [List.take_of_length_le (by rw [size32,lit])] at post
    exact post

/-- A statement on the actual method, not the accessor pipeline: it is
    the call to compress_at that refuses the length. Does not require C1. -/
theorem too_long (startup : Ready host) (s : Compressor) (x : S U8) (t : U64)
    (h : x.val.length > 64) : s.compress_at x t = fail .panic := by
  obtain ⟨p,hp⟩ := startup
  simp only [Compressor.compress_at,domain.Domain.impl.key,domain.Domain.impl.flags,bind_ok,
    selected_compressor s p hp,rejected _ _ _ _ _ _ h,bind_fail]

end OneBlock
