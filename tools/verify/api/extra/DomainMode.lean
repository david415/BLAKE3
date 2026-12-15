import Contract

/-! Proofs for `throughput::context_key`, `Domain::{plain, from_mode, key, flags}`,
    and `TreeHasher::of_domain` across all four BLAKE3 `Mode` variants
    (`Plain`, `Keyed`, `DeriveKey`, `DeriveKeyWith`), closing the raw-context
    `context_key` cut against C2SP `Blake3.lean`. -/
open Aeneas Aeneas.Std Result extra_api
namespace ExtraVerify

private theorem keyed_hash_flag : KEYED_HASH = ok 16#u8 := by
  unfold KEYED_HASH
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 4#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem derive_key_context_flag : DERIVE_KEY_CONTEXT = ok 32#u8 := by
  unfold DERIVE_KEY_CONTEXT
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 5#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem derive_key_material_flag : DERIVE_KEY_MATERIAL = ok 64#u8 := by
  unfold DERIVE_KEY_MATERIAL
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 6#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem flag16_eq_c2sp : UInt32.ofBitVec ((16#u8).bv.zeroExtend 32) = Blake3.KEYED_HASH := by
  decide

private theorem flag32_eq_c2sp : UInt32.ofBitVec ((32#u8).bv.zeroExtend 32) = Blake3.DERIVE_KEY_CONTEXT := by
  decide

private theorem flag64_eq_c2sp : UInt32.ofBitVec ((64#u8).bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL := by
  decide

/-- **Theorem (`ExtraVerify.context_key_c2sp`):** `throughput::context_key`
    hashes the UTF-8 bytes of `context` with `Blake3.IV` and
    `Blake3.DERIVE_KEY_CONTEXT = 32` — exact C2SP `Blake3.derive_key` stage 1. -/
theorem context_key_c2sp [rt : ExtraRuntime] (hc : ExtraContract rt) (context : Str) :
    ∃ ck : ContextKey,
      throughput.context_key context = ok ck ∧
      bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes context.val) 32 := by
  let s : Slice U8 := context
  obtain ⟨out, hout, hbytes⟩ := hc.hash_serial_exact s IV 32#u8
  have hstr : core.str.Str.as_bytes context = ok s := rfl
  refine ⟨out, ?_, ?_⟩
  · simp only [throughput.context_key, hstr, derive_key_context_flag, hash_serial, hout,
               ContextKey.from_bytes, bind_ok]
  · rw [hbytes, iv_words_eq, flag32_eq_c2sp]

/-- **Theorem (`ExtraVerify.domain_plain_c2sp`):** `Domain::plain` produces
    `Blake3.IV` and `flags = 0`. -/
theorem domain_plain_c2sp [ExtraRuntime] :
    ∃ d : domain.Domain,
      domain.Domain.plain = ok d ∧
      cvWords d.key = Blake3.IV ∧
      d.flags = 0#u8 :=
  ⟨⟨IV, 0#u8⟩, rfl, iv_words_eq, rfl⟩

/-- **Theorem (`ExtraVerify.domain_from_mode_plain`):** `Domain::from_mode Mode::Plain`
    returns `(Blake3.IV, 0)`. -/
theorem domain_from_mode_plain [ExtraRuntime] :
    ∃ d : domain.Domain,
      domain.Domain.from_mode .Plain = ok d ∧
      cvWords d.key = Blake3.IV ∧
      d.flags = 0#u8 :=
  ⟨⟨IV, 0#u8⟩, rfl, iv_words_eq, rfl⟩

/-- **Theorem (`ExtraVerify.domain_from_mode_keyed`):** `Domain::from_mode (Mode::Keyed k)`
    loads little-endian key words `Blake3.wordsLE k 0 8` with `flags = Blake3.KEYED_HASH`. -/
theorem domain_from_mode_keyed [rt : ExtraRuntime] (hc : ExtraContract rt) (k : CvBytes) :
    ∃ d : domain.Domain,
      domain.Domain.from_mode (.Keyed k) = ok d ∧
      cvWords d.key = Blake3.wordsLE (bytes k.val) 0 8 ∧
      UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.KEYED_HASH := by
  refine ⟨⟨cvFromWords (Blake3.wordsLE (bytes k.val) 0 8), 16#u8⟩, ?_, cvWords_fromWords _, flag16_eq_c2sp⟩
  simp only [domain.Domain.from_mode, platform.words_from_le_bytes_32,
             hc.words_from_le_bytes_32_exact, keyed_hash_flag, bind_ok]

/-- **Theorem (`ExtraVerify.domain_from_mode_derive_key`):**
    `Domain::from_mode (Mode::DeriveKey ctx)` runs exact two-stage C2SP key
    derivation: `wordsLE (blake3 IV DERIVE_KEY_CONTEXT ctx 32) 0 8` with
    `flags = Blake3.DERIVE_KEY_MATERIAL`. -/
theorem domain_from_mode_derive_key [rt : ExtraRuntime] (hc : ExtraContract rt) (ctx : Str) :
    ∃ d : domain.Domain,
      domain.Domain.from_mode (.DeriveKey ctx) = ok d ∧
      cvWords d.key = Blake3.wordsLE (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32) 0 8 ∧
      UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL := by
  obtain ⟨ck, hck, hck_bytes⟩ := context_key_c2sp hc ctx
  refine ⟨⟨cvFromWords (Blake3.wordsLE (bytes ck.val) 0 8), 64#u8⟩, ?_, ?_, flag64_eq_c2sp⟩
  · simp only [domain.Domain.from_mode, hck, ContextKey.as_bytes,
               platform.words_from_le_bytes_32, hc.words_from_le_bytes_32_exact,
               derive_key_material_flag, bind_ok]
  · rw [cvWords_fromWords, hck_bytes]

/-- **Theorem (`ExtraVerify.domain_from_mode_derive_key_with`):**
    `Domain::from_mode (Mode::DeriveKeyWith ck)` loads `wordsLE ck 0 8` with
    `flags = Blake3.DERIVE_KEY_MATERIAL` (matching `DeriveKey` when `ck = context_key ctx`). -/
theorem domain_from_mode_derive_key_with [rt : ExtraRuntime] (hc : ExtraContract rt) (ck : ContextKey) :
    ∃ d : domain.Domain,
      domain.Domain.from_mode (.DeriveKeyWith ck) = ok d ∧
      cvWords d.key = Blake3.wordsLE (bytes ck.val) 0 8 ∧
      UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL := by
  refine ⟨⟨cvFromWords (Blake3.wordsLE (bytes ck.val) 0 8), 64#u8⟩, ?_, cvWords_fromWords _, flag64_eq_c2sp⟩
  simp only [domain.Domain.from_mode, ContextKey.as_bytes,
             platform.words_from_le_bytes_32, hc.words_from_le_bytes_32_exact,
             derive_key_material_flag, bind_ok]

/-- **Theorem (`ExtraVerify.tree_hasher_of_domain_exact`):** `TreeHasher::of_domain`
    and `Domain::{key, flags}` preserve domain key and flags verbatim with
    `on_this_core = false`. -/
theorem tree_hasher_of_domain_exact [ExtraRuntime] (d : domain.Domain) :
    throughput.TreeHasher.of_domain d = ok ⟨d, false⟩ ∧
    domain.Domain.impl.key d = ok d.key ∧
    domain.Domain.impl.flags d = ok d.flags :=
  ⟨rfl, rfl, rfl⟩

end ExtraVerify
