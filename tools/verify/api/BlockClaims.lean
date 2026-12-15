import Public

/-! Public statements in C2SP terminology. See `OneBlock.call` for the sequence
    of extracted methods, `OneBlock.C1` for the exact native assumption. -/
open Aeneas Aeneas.Std Result actual_api
namespace OneBlock
variable [host : Runtime]

/-- The documented XOF equivalence, with no premise on a context-key service. -/
theorem keyed (startup : Ready host) (native : C1 host) (key : Key) (own : Bool)
    (x : S U8) (t : U64) (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    call (.Keyed key) own x t = ok ((Blake3.keyed_hash (bytes key.val) (bytes x.val)
      (64*t.val+32)).data.toList.drop (64*t.val)) :=
  (xof startup native (.keyed key) own x t h ht).2

theorem plain (startup : Ready host) (native : C1 host) (own : Bool)
    (x : S U8) (t : U64) (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    call .Plain own x t = ok ((Blake3.hash (bytes x.val) (64*t.val+32)).data.toList.drop (64*t.val)) :=
  (xof startup native .plain own x t h ht).2

theorem prepared (startup : Ready host) (native : C1 host) (key : ContextKey) (own : Bool)
    (x : S U8) (t : U64) (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    call (.DeriveKeyWith key) own x t = ok ((Blake3.blake3 (Blake3.wordsLE (bytes key.val) 0 8)
      Blake3.DERIVE_KEY_MATERIAL (bytes x.val) (64*t.val+32)).data.toList.drop (64*t.val)) :=
  (xof startup native (.prepared key) own x t h ht).2

/-- Full derive_key depends on the separate first phase, for this context.
    That phase can be an arbitrary-length hash; it is *not* proved here. -/
theorem derive (startup : Ready host) (native : C1 host) (ctx : Str) (key : ContextKey)
    (obtained : host.context ctx = ok key)
    (firstPhase : bytes key.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32)
    (own : Bool) (x : S U8) (t : U64) (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    call (.DeriveKey ctx) own x t = ok ((Blake3.derive_key (bytes ctx.val) (bytes x.val)
      (64*t.val+32)).data.toList.drop (64*t.val)) := by
  rw [Blake3.derive_key, ← firstPhase]
  exact (xof startup native (.context ctx key obtained) own x t h ht).2

omit host in
/-- Initialized detection and C1 are simultaneously satisfiable for either
    platform. This witness does not supply the context derivation service. -/
theorem instance_exists (p : platform.Platform) :
    ∃ r : Runtime, r.detect = ok p ∧ Ready r ∧ C1 r :=
  ⟨exampleHost p,rfl,⟨p,rfl⟩,(consistent p).1⟩
end OneBlock
