import Packed
import Key

/-! Public x86-64 `TreeHasher` calls (`new`, `on_this_core`, `compress_at`,
    `Hash::as_bytes`), including the zero-assembly-hypothesis end-to-end proof
    `zen5_le32_no_asm` for `0..=32`-byte inputs on Zen 5. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked
namespace OneBlock

def Ready (host : Runtime) := ∃ p, host.detect = ok p
variable [host : Runtime]

/-- On x86-64, `own_core()` returns the detected platform unchanged (no shared
    SME2 accelerator). -/
theorem selected (s : TreeHasher) (p : platform.Platform) (h : host.detect = ok p) :
    s.platform = ok p := by
  cases e : s.on_this_core <;>
    simp [TreeHasher.platform, platform.Platform.own_core, platform.Platform.detect, h, e]

omit host in
private theorem size32 (k : KeyWords) (m : UInt32) (b : ByteArray) (t : UInt64) :
    (root32 k m b t).length = 32 := by
  rw [root32, Blake3.bytesLE, List.toList_toArray]
  exact (encodedLength _).trans (by rw [Vector.length_toList])

theorem compress_at (startup : Ready host) (native : C1 host) (s : TreeHasher)
    (x : S U8) (t : U64) (h : x.val.length ≤ 64) :
    ∃ out, s.compress_at x t = ok out ∧
      out.val.map byte = root32 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) t.val.toUInt64 := by
  obtain ⟨p, hp⟩ := startup
  obtain ⟨out, run, post⟩ := scalar native 32#usize x t s.domain.key s.domain.flags p (.inr rfl) h
  refine ⟨out, ?_, ?_⟩
  · simp only [TreeHasher.compress_at, domain.Domain.impl.key, domain.Domain.impl.flags, bind_ok,
      selected s p hp, run, Hash.from_bytes]
  · rw [List.take_of_length_le (by rw [size32, lit])] at post
    exact post

theorem too_long (startup : Ready host) (s : TreeHasher) (x : S U8) (t : U64)
    (h : x.val.length > 64) : s.compress_at x t = fail .panic := by
  obtain ⟨p, hp⟩ := startup
  simp only [TreeHasher.compress_at, domain.Domain.impl.key, domain.Domain.impl.flags, bind_ok,
    selected s p hp, rejected _ _ _ _ _ _ h, bind_fail]

noncomputable def call (m : Mode) (own : Bool) (x : S U8) (t : U64) : Result (List UInt8) := do
  let s ← TreeHasher.new m
  let s ← if own then TreeHasher.impl.on_this_core s else ok s
  let y ← s.compress_at x t
  let z ← Hash.as_bytes y
  ok (z.val.map byte)

inductive DomainOf (r : Runtime) : Mode → KeyWords → UInt32 → Prop where
  | plain : DomainOf r .Plain Blake3.IV 0
  | keyed (k : Key) : DomainOf r (.Keyed k) (Blake3.wordsLE (bytes k.val) 0 8) Blake3.KEYED_HASH
  | prepared (k : ContextKey) : DomainOf r (.DeriveKeyWith k)
      (Blake3.wordsLE (bytes k.val) 0 8) Blake3.DERIVE_KEY_MATERIAL
  | context (s : Str) (k : ContextKey) (got : r.context s = ok k) : DomainOf r (.DeriveKey s)
      (Blake3.wordsLE (bytes k.val) 0 8) Blake3.DERIVE_KEY_MATERIAL

variable {m : Mode} {k : KeyWords} {f : UInt32}

theorem setup (mode : DomainOf host m k f) :
    ∃ d, TreeHasher.new m = ok ⟨d, false⟩ ∧ words d.key = k ∧ d.flags.val.toUInt32 = f := by
  have iv : words IV = Blake3.IV := by apply Vector.toList_inj.mp; rw [words_list, IV]; rfl
  have keyed : KEYED_HASH = ok 16#u8 := by rw [KEYED_HASH]; rfl
  have derive : DERIVE_KEY_MATERIAL = ok 64#u8 := by rw [DERIVE_KEY_MATERIAL]; rfl
  cases mode with
  | plain => exact ⟨⟨IV, 0#u8⟩, by simp [TreeHasher.new, domain.Domain.from_mode, domain.Domain.plain], iv, rfl⟩
  | keyed p =>
    refine ⟨⟨KeyLoad.cv p, 16#u8⟩, ?_, KeyLoad.layout p, rfl⟩
    simp only [TreeHasher.new, domain.Domain.from_mode, KeyLoad.load, keyed, bind_ok]
  | prepared p =>
    refine ⟨⟨KeyLoad.cv p, 64#u8⟩, ?_, KeyLoad.layout p, rfl⟩
    simp only [TreeHasher.new, domain.Domain.from_mode, ContextKey.as_bytes, KeyLoad.load, derive, bind_ok]
  | context s p got =>
    refine ⟨⟨KeyLoad.cv p, 64#u8⟩, ?_, KeyLoad.layout p, rfl⟩
    simp only [TreeHasher.new, domain.Domain.from_mode, context_key, got, ContextKey.as_bytes, KeyLoad.load, derive, bind_ok]

theorem complete (startup : Ready host) (native : C1 host) (mode : DomainOf host m k f)
    (own : Bool) (x : S U8) (t : U64) :
    call m own x t = if x.val.length ≤ 64 then ok (root32 k f (bytes x.val) t.val.toUInt64)
      else fail .panic := by
  obtain ⟨d, init, keys, flags⟩ := setup mode
  have useCore : (if own then TreeHasher.impl.on_this_core ⟨d, false⟩ else ok ⟨d, false⟩) = ok ⟨d, own⟩ := by
    cases own <;> rfl
  simp only [call, init, bind_ok, useCore]
  split
  · rename_i h
    obtain ⟨y, run, post⟩ := compress_at startup native ⟨d, own⟩ x t h
    simp only [run, bind_ok, Hash.as_bytes, post, keys, flags]
  · rename_i h
    rw [too_long startup _ _ _ (by omega), bind_fail]

theorem xof (startup : Ready host) (native : C1 host) (mode : DomainOf host m k f)
    (own : Bool) (x : S U8) (t : U64) (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    64*t.val+32 < 2^64 ∧ call m own x t =
      ok ((Blake3.blake3 k f (bytes x.val) (64*t.val+32)).data.toList.drop (64*t.val)) := by
  obtain ⟨bound, eq⟩ := window k f (bytes x.val) t.val (by simpa using h) ht
  exact ⟨bound, by rw [complete startup native mode, ite_eq_left h, eq]⟩

/-- **Zero-Assembly-Hypothesis End-to-End Public API Theorem:** On Zen 5
    (`detect = ok AVX512`, `wide_avx512 = ok true`), the entire public pipeline
    `TreeHasher::new -> optional on_this_core -> compress_at -> Hash::as_bytes`
    for ALL `0..=32`-byte inputs and ALL `u64` counters equals C2SP without ANY
    native assembly hypothesis (`C1` is NOT assumed!). -/
theorem zen5_le32_no_asm (hd : host.detect = ok platform.Platform.AVX512)
    (hw : host.wide = ok true) (mode : DomainOf host m k f)
    (own : Bool) (x : S U8) (t : U64) (h : x.val.length ≤ 32) :
    call m own x t = ok (root32 k f (bytes x.val) t.val.toUInt64) := by
  obtain ⟨d, init, keys, flags⟩ := setup mode
  have useCore : (if own then TreeHasher.impl.on_this_core ⟨d, false⟩ else ok ⟨d, false⟩) = ok ⟨d, own⟩ := by
    cases own <;> rfl
  obtain ⟨out, run, post⟩ := scalar_zen5_le32 hw 32#usize x t d.key d.flags (.inr rfl) h
  rw [List.take_of_length_le (by rw [size32, lit])] at post
  simp only [call, init, bind_ok, useCore, TreeHasher.compress_at, domain.Domain.impl.key,
    domain.Domain.impl.flags, selected _ _ hd, run, Hash.from_bytes, Hash.as_bytes, post, keys, flags]
end OneBlock
