import Entry

/-! One ordinary scalar kernel suffices on Arm64 through one chunk.
    No prefetch, atomic, batch, pair, unrolled or parent premise. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput OneBlock Walk
namespace Serial

variable [host : Runtime] [pending : Pending] [hot : RootCalls]
variable (ready : Ready host) (native : ChunkKernel.Calls hot false)
include ready native

private theorem cold (x : Input) (small : x.val.length ≤ 1024) : Entry.Exact hash_serial_cold x := by
  intro k f
  obtain ⟨v,call,_,value⟩ := short ready native x k f small
  exact ⟨v,call,value⟩

theorem plain_short (x : Input) (small : x.val.length ≤ 1024) :
    ∃ v, convenience.hash x = ok v ∧ convenience.hash_with .Plain x = ok v ∧
      v.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList :=
  Entry.plain_from x (cold ready native x small)

theorem keyed_short (k : Key) (x : Input) (small : x.val.length ≤ 1024) :
    ∃ v, convenience.hash_with (.Keyed k) x = ok v ∧
      v.val.map byte = (Blake3.keyed_hash (bytes k.val) (bytes x.val) 32).data.toList :=
  Entry.with_from (.Keyed k) x (.keyed k) (cold ready native x small)

/-- The two size bounds are independent. Prepare once for every material slice. -/
theorem derive_short (ctx : Str) (fits : ctx.val.length ≤ 1024) :
    ∃ ck, context_key ctx = ok ck ∧
      bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 ∧
      ∀ x : Input, x.val.length ≤ 1024 → ∃ v,
        convenience.hash_with (.DeriveKey ctx) x = ok v ∧
        convenience.hash_with (.DeriveKeyWith ck) x = ok v ∧
        v.val.map byte = (Blake3.derive_key (bytes ctx.val) (bytes x.val) 32).data.toList := by
  have first : Entry.Exact hash_serial ctx := by
    intro k f
    obtain ⟨v,_,call,value⟩ := short ready native ctx k f fits
    exact ⟨v,call,value⟩
  obtain ⟨ck,got,key⟩ := Entry.context_from ctx first
  refine ⟨ck,got,key,?_⟩
  intro x small
  obtain ⟨v,call,value⟩ := Entry.with_from (.DeriveKeyWith ck) x (.prepared ck) (cold ready native x small)
  refine ⟨v,?_,call,?_⟩
  · rw [(Entry.first ctx false).2 x,got,bind_ok,call]
  · rw [Blake3.derive_key,← key]; exact value
end Serial
