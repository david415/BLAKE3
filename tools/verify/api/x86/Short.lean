import Entry

/-! Only the selected chunk kernel and, for an empty or partial final
    block, padding. No law about parent compression, either batch worker,
    `wide_avx512`, or a hash of a message or context. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked OneBlock Walk
namespace X86Chunk

/-- A prepared context key needs no bound on the context it came from.
    A raw context must itself fit, independently of its material. -/
def Fits (r : RootCalls) (x : Input) : Prop :=
  x.val.length ≤ 1024 ∧ (¬ Whole x.val.length → Padding r)

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

theorem serial (p : platform.Platform) (x : Input) (cv : CV) (f : U8)
    (short : x.val.length ≤ 1024) (law : Laws hot p x.val.length) :
    ∃ v, hash_serial_on x cv f p = ok v ∧ v.val.map byte =
      (Blake3.blake3 (words cv) f.val.toUInt32 (bytes x.val) 32).data.toList := by
  have hx : x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,short]
  let d : Walk.Domain := ⟨words cv, f.val.toUInt32⟩
  refine ⟨digest (chunk d x 0 0),?_,?_⟩
  · rw [hash_serial_on,tree.hash,ite_eq_left hx]
    change Std.bind (tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunk_root
      ⟨cv,f,p⟩ x) ok = _
    rw [Backend.chunkArgs,root _ x cv f short law,bind_ok]
  · rw [digest_spec,at_root d x,show count x = 1 by unfold count; omega,leaf d x 0 (count_pos x)]

variable (p : platform.Platform) (det : host.detect = ok p) (kern : Kernel hot p)
include det kern

private theorem cold (x : Input) (fit : Fits hot x) : Entry.Exact hash_serial_cold x := by
  intro cv f
  rw [hash_serial_cold,platform.Platform.detect,det,bind_ok,Serial.route]
  exact serial p x cv f fit.1 ⟨kern,fit.2⟩

theorem plain (x : Input) (fit : Fits hot x) :
    ∃ v, convenience.hash x = ok v ∧ convenience.hash_with .Plain x = ok v ∧
      v.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList :=
  Entry.plain_from x (cold p det kern x fit)

theorem keyed (k : Key) (x : Input) (fit : Fits hot x) :
    ∃ v, convenience.hash_with (.Keyed k) x = ok v ∧
      v.val.map byte = (Blake3.keyed_hash (bytes k.val) (bytes x.val) 32).data.toList :=
  Entry.with_from (.Keyed k) x (.keyed k) (cold p det kern x fit)

theorem context (ctx : Str) (fit : Fits hot ctx) :
    ∃ ck, context_key ctx = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 := by
  have same : hash_serial = hash_serial_cold := by
    funext x cv f
    rw [hash_serial,hash_serial_cold,platform.Platform.detect,det,bind_ok,bind_ok,Serial.route,Serial.route]
  exact Entry.context_from ctx (same.symm ▸ cold p det kern ctx fit)

/-- Reuse one receiver for all short messages, with either value of
    `on_this_core`. Independently, `hash_with` gives the same C2SP bytes. -/
theorem paired (m : Mode) (own : Bool) (ctx : ∀ c, m = .DeriveKey c → Fits hot c) :
    ∃ s, Entry.prepare m own = ok s ∧ s.on_this_core = own ∧ ∀ x : Input, Fits hot x → ∃ v,
      s.hash x = ok v ∧ convenience.hash_with m x = ok v ∧ Hash.as_bytes v = ok v ∧
      v.val.map byte = Entry.output m x := by
  have mode := Entry.mode_from m (fun c h => context p det kern c (ctx c h))
  obtain ⟨d,init,w,tag⟩ := setup mode
  refine ⟨⟨d,own⟩,?_,rfl,?_⟩
  · rw [Entry.prepare,init,bind_ok]; cases own <;> rfl
  intro x fit
  obtain ⟨v,run,value⟩ := serial p x d.key d.flags fit.1 ⟨kern,fit.2⟩
  obtain ⟨u,once,post⟩ := Entry.with_from m x mode (cold p det kern x fit)
  rw [w,tag] at value
  have eq : u = v := Entry.same (post.trans value.symm)
  refine ⟨v,?_,eq ▸ once,rfl,value⟩
  rw [HashAll.route _ _ _ det]; exact run

theorem derive (ctx : Str) (fit : Fits hot ctx) (own : Bool) :
    ∃ ck s, context_key ctx = ok ck ∧
      bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 ∧
      Entry.prepare (.DeriveKey ctx) own = ok s ∧ Entry.prepare (.DeriveKeyWith ck) own = ok s ∧
      ∀ x : Input, Fits hot x → ∃ v, s.hash x = ok v ∧ convenience.hash_with (.DeriveKey ctx) x = ok v ∧
        convenience.hash_with (.DeriveKeyWith ck) x = ok v ∧
        v.val.map byte = (Blake3.derive_key (bytes ctx.val) (bytes x.val) 32).data.toList := by
  obtain ⟨ck,got,key⟩ := context p det kern ctx fit
  obtain ⟨s,init,_,use⟩ := paired p det kern (.DeriveKeyWith ck) own (by simp)
  refine ⟨ck,s,got,key,?_,init,?_⟩
  · rw [(Entry.first ctx own).1,got,bind_ok,init]
  intro x fits
  obtain ⟨v,run,once,_,post⟩ := use x fits
  refine ⟨v,run,?_,once,?_⟩
  · rw [(Entry.first ctx own).2 x,got,bind_ok,once]
  · rw [Blake3.derive_key,← key]; exact post

end X86Chunk
