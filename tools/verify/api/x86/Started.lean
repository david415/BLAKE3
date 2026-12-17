import Initialize

/-! The first public calls after the observed startup, on x86-64. The
    platform is the one the self-test reported and `initialize` published,
    so the kernel law is required of each variant and no detection result
    is assumed. Padding is needed only for an empty or partial last block. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api OneBlock Checked
namespace Launch
open Walk X86Chunk
variable [pending : Pending] [hot : RootCalls]

/-- Before publication, even a nonzero high byte cannot license hashing.
    No assumption on any native worker. -/
theorem too_early (r : Runtime) (hi : U8) (x : Input)
    (read : r.startup.read ⟨0#u16⟩ .Relaxed = ok (slot hi 0#u8)) :
    @convenience.hash r pending hot x = fail .panic := by
  rw [convenience.hash,hash_serial_cold,premature r hi read,bind_fail]

/-- The first call after initialization, without a detection premise. -/
theorem short (r : Runtime) (pid : I32) (before now : U8) (checks : Result (Platform × Usize))
    (seen : U16) (native : ∀ p, Kernel hot p) (x : Input) (fit : Fits hot x) :
    invoke r pid before now checks seen (fun h => @convenience.hash h pending hot x) =
      expected now checks seen (Blake3.hash (bytes x.val) 32).data.toList ∧
    (∀ k : Key, invoke r pid before now checks seen (fun h => @convenience.hash_with h pending hot (.Keyed k) x) =
      expected now checks seen (Blake3.keyed_hash (bytes k.val) (bytes x.val) 32).data.toList) ∧
    ∀ ctx : Str, Fits hot ctx →
      invoke r pid before now checks seen (fun h => @convenience.hash_with h pending hot (.DeriveKey ctx) x) =
        expected now checks seen (Blake3.derive_key (bytes ctx.val) (bytes x.val) 32).data.toList := by
  refine ⟨?_,?_,?_⟩
  · apply deliver; intro h ready
    let _ : Runtime := h
    obtain ⟨p,det⟩ := ready
    obtain ⟨v,call,_,value⟩ := X86Chunk.plain p det (native p) x fit
    exact ⟨v,call,value⟩
  · intro k
    apply deliver; intro h ready
    let _ : Runtime := h
    obtain ⟨p,det⟩ := ready
    exact X86Chunk.keyed p det (native p) k x fit
  · intro ctx small
    apply deliver; intro h ready
    let _ : Runtime := h
    obtain ⟨p,det⟩ := ready
    obtain ⟨_,_,_,_,_,_,use⟩ := X86Chunk.derive p det (native p) ctx small false
    obtain ⟨v,_,call,_,value⟩ := use x fit
    exact ⟨v,call,value⟩

end Launch
