import HashRoute

/-! `TreeHasher::hash` to C2SP, all input lengths. Separate statements
    expose the different native boundaries on the three size ranges.
    No contract for a digest of the message, a long worker or a tree walk. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput OneBlock Walk
open tree.PlatformKernels.Insts
namespace HashAll

/-- Two *unrooted* values. The first chunk is full, the second may be
    short. ROOT and the order at the parent are the Rust caller's job. -/
def Pairs (r : RootCalls) : Prop :=
  ∀ (x : Input) (cv : CV) (f : U8), 1024 < x.val.length → x.val.length ≤ 2048 →
    let d : Walk.Domain := ⟨words cv,f.val.toUInt32⟩
    r.pair x cv 0#u64 f = ok (pairBytes (chunk d x 0 0).cv (chunk d x 0 1).cv)

/-- Only success, not a particular platform, scheduling or cleanup law. -/
def Available (r : RootCalls) : Prop := ∀ p large, ∃ turn, @platform.Sme2Turn.take r p large = ok turn

/-- What the standard library owes for the turn flag: a load returns some
    Bool and a store returns. Nothing about which value or about other threads. -/
def Flag (r : RootCalls) : Prop :=
  (∀ q o, ∃ b, r.load q o = ok b) ∧ ∀ q v o, r.store q v o = ok ()

/-- Taking the turn is the extracted Rust. With those two replies it
    returns for every platform and size. -/
theorem available (r : RootCalls) (flag : Flag r) : Available r := by
  intro p large
  obtain ⟨b,read⟩ := flag.1 ⟨false⟩ .Relaxed
  cases large <;> cases p <;> cases b <;> simp +instances [platform.Sme2Turn.take,platform.SME2_BUSY,
    core.sync.atomic.AtomicBoolAlign1U8.new,core.sync.atomic.AtomicBoolAlign1U8.load,
    core.sync.atomic.AtomicBoolAlign1U8.store,read,flag.2,trace.ran]

theorem shortOutput (d : Walk.Domain) (x : Input) (short : x.val.length ≤ 1024) :
    (digest (chunk d x 0 0)).val.map byte = (Blake3.blake3 d.key d.mode (bytes x.val) 32).data.toList := by
  have n : count x = 1 := by unfold count; omega
  rw [digest_spec,at_root,n,leaf d x 0 (count_pos x)]

section
variable [host : Runtime] [pending : Pending] [hot : RootCalls]

/-- Empty through 1024 inclusive. Up to and including 64 bytes we take
    the one-block path. Both paths need only detection and the separate-
    output unrolled chunk contract. -/
theorem one (ready : Ready host) (native : ChunkKernel.Calls hot true) (s : TreeHasher) (x : Input)
    (short : x.val.length ≤ 1024) :
    ∃ out, s.hash x = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  by_cases small : x.val.length ≤ 64
  · exact Hot.hash ready (ChunkKernel.one native) s x small
  obtain ⟨p,hp⟩ := ready
  refine ⟨_,?_,shortOutput (Top.domainOf s) x short⟩
  let out := Std.Array.repeat 32#usize 0#u8
  have run := ChunkKernel.unrolled native x s.domain.key s.domain.flags out short
  rw [(ChunkInput.arguments x _ _ _ _ _ short).2] at run
  rw [HashRoute.medium s x (by omega) short,hp,bind_ok]
  exact run

/-- From the plain public constructor to the 32 output bytes, with just
    detection and the separate-output C1u contract. No batch, parent,
    turn, prefetch or context service law. -/
theorem one_plain (ready : Ready host) (native : ChunkKernel.Calls hot true)
    (own : Bool) (x : Input) (short : x.val.length ≤ 1024) :
    Hot.call .Plain own x = ok (Blake3.hash (bytes x.val) 32).data.toList := by
  obtain ⟨s,_,key,flags,use⟩ := Hot.receiver (host := host) (pending := pending) (hot := hot) .plain own x
  obtain ⟨out,run,value⟩ := one ready native s x short
  rw [use,run,bind_ok,value,key,flags]; rfl

/-- Same complete hash under the two different shims, even when the
    short-message worker passes a padded block as the prefix pointer. -/
theorem same (ready : Ready host) (unrolled : ChunkKernel.Calls hot true)
    (ordinary : ChunkKernel.Calls hot false) (s : TreeHasher) (x : Input) (short : x.val.length ≤ 1024) :
    s.hash x = hash_one_chunk_root x s.domain.key s.domain.flags := by
  obtain ⟨out,run,post⟩ := one ready unrolled s x short
  rw [run,ChunkKernel.ordinary ordinary x _ _ short]
  apply congrArg ok; apply Std.Array.ext
  apply (List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
  exact post.trans (shortOutput (Top.domainOf s) x short).symm

/-- Two chunks get one parent, with ROOT. No batch, scalar chunk-root
    or turn-acquisition premise. -/
theorem two (ready : Ready host) (pairs : Pairs hot) (parent : Top.C1u host) (s : TreeHasher) (x : Input)
    (over : 1024 < x.val.length) (le : x.val.length ≤ 2048) :
    ∃ out, s.hash x = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  obtain ⟨p,hp⟩ := ready
  let d := Top.domainOf s
  let l := (chunk d x 0 0).cv
  let r := (chunk d x 0 1).cv
  refine ⟨digest (Blake3.parentNode d.key d.mode l r),?_,?_⟩
  · rw [HashRoute.children s x over le (pack l) (pack r) (pairs x _ _ over le),hp,bind_ok]
    exact Top.parent parent _ _ l r
  · have n : count x = 2 := by unfold count; omega
    change _ = (Blake3.blake3 d.key d.mode _ _).data.toList
    rw [digest_spec,at_root,n,forkNode _ _ _ _ (by decide),show Blake3.leftCount 2 = 1 by decide,
        leaf d x 0 (by omega),leaf d x 1 (by omega)]

/-- The large arm needs the ordinary *in-place* parent law and the
    four batch laws for whichever platform is returned. No separate-output
    scalar-chunk law, pair service or unrolled parent premise. -/
theorem many (ready : Ready host) (turns : Available hot) (native : C1 host) (s : TreeHasher) (x : Input)
    (over : 2048 < x.val.length)
    (batch : ∀ p, Batches Blake3_servil_coreTreeKernels ⟨s.domain.key,s.domain.flags,p⟩
      (Backend.width p) (Top.domainOf s) x.val.length) :
    ∃ out, s.hash x = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  obtain ⟨p,hp⟩ := ready
  obtain ⟨turn,taken⟩ := turns (if s.on_this_core then .NEON else p) (decide (16384 ≤ x.val.length))
  rw [HashRoute.serial s x over p hp,taken,bind_ok]
  exact Backend.serial native x _ _ turn.platform (fun _ => by omega) (batch _)
end

/-- Joint premises across all lengths. In particular there is no slot for
    `hash_long`, `hash_serial_on`, either root method or `TreeHasher.hash`. -/
structure Inputs (h : Runtime) (b : Pending) (r : RootCalls) : Prop where
  ready : Ready h
  unrolled : ChunkKernel.Calls r true
  pairs : Pairs r
  parent : Top.C1u h
  turns : Available r
  ordinary : C1 h
  batch : ∀ (k : Backend.K) (stop : Nat), Batches (@Blake3_servil_coreTreeKernels h b r)
    k (Backend.width k.platform) (Backend.domain k) stop

/-- The assumptions can all hold at once, even together with the ordinary
    separate-output law used in `same`. This is a value witness only. -/
theorem realized (p : platform.Platform) :
    ∃ h b r, @platform.Platform.detect h = ok p ∧ Inputs h b r ∧ ChunkKernel.Calls r false := by
  obtain ⟨h,detected,c1,c1u⟩ := Top.compatible p
  let r : RootCalls := {
    chunk _ ptr blocks last n cv t f first finish _ :=
      ok (ChunkKernel.compress ptr blocks last n cv t f first finish)
    pair x cv t f :=
      let d : Walk.Domain := ⟨words cv,f.val.toUInt32⟩
      ok (pairBytes (chunk d x t.val 0).cv (chunk d x t.val 1).cv)
    load _ _ := ok false
    store _ _ _ := ok () }
  have scalar (u : Bool) : ChunkKernel.Calls r u := by rw [ChunkKernel.calls_iff]; intros; rfl
  have pairs : Pairs r := by unfold Pairs; intros; rfl
  have turns : Available r := by
    intro q large
    cases large <;> cases q <;> simp +instances [platform.Sme2Turn.take,platform.SME2_BUSY,
      core.sync.atomic.AtomicBoolAlign1U8.new,core.sync.atomic.AtomicBoolAlign1U8.load,
      core.sync.atomic.AtomicBoolAlign1U8.store,r,trace.ran]
  exact ⟨h,Backend.exampleRows,r,detected,⟨⟨p,detected⟩,scalar true,pairs,c1u,
    turns,c1,Backend.witness h r⟩,scalar false⟩

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

theorem hash (laws : Inputs host pending hot) (s : TreeHasher) (x : Input) :
    ∃ out, s.hash x = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  by_cases short : x.val.length ≤ 1024
  · exact one laws.ready laws.unrolled s x short
  by_cases pair : x.val.length ≤ 2048
  · exact two laws.ready laws.pairs laws.parent s x (by omega) pair
  exact many laws.ready laws.turns laws.ordinary s x (by omega) (fun _ => laws.batch _ _)

/-- Actual constructor through byte accessor, with either pinning choice.
    As in `compress_at`, raw context strings require `context_key`'s result. -/
theorem configured (laws : Inputs host pending hot) {m : Mode} {k : KeyWords} {f : UInt32}
    (mode : DomainOf host m k f) (own : Bool) (x : Input) :
    Hot.call m own x = ok (Blake3.blake3 k f (bytes x.val) 32).data.toList := by
  obtain ⟨s,_,keys,flags,use⟩ := Hot.receiver mode own x
  obtain ⟨v,run,post⟩ := hash laws s x
  rw [use,run,bind_ok,post,keys,flags]

theorem plain (laws : Inputs host pending hot) (own : Bool) (x : Input) :
    Hot.call .Plain own x = ok (Blake3.hash (bytes x.val) 32).data.toList :=
  configured laws .plain own x

theorem keyed (laws : Inputs host pending hot) (key : Key) (own : Bool) (x : Input) :
    Hot.call (.Keyed key) own x = ok (Blake3.keyed_hash (bytes key.val) (bytes x.val) 32).data.toList :=
  configured laws (.keyed key) own x

theorem prepared (laws : Inputs host pending hot) (key : ContextKey) (own : Bool) (x : Input) :
    Hot.call (.DeriveKeyWith key) own x = ok (Blake3.blake3 (Blake3.wordsLE (bytes key.val) 0 8)
      Blake3.DERIVE_KEY_MATERIAL (bytes x.val) 32).data.toList :=
  configured laws (.prepared key) own x

/-- Only the raw context mode needs the separate first phase to be correct. -/
theorem derive (laws : Inputs host pending hot) (ctx : Str) (key : ContextKey)
    (obtained : context_key ctx = ok key)
    (firstPhase : bytes key.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32)
    (own : Bool) (x : Input) :
    Hot.call (.DeriveKey ctx) own x = ok (Blake3.derive_key (bytes ctx.val) (bytes x.val) 32).data.toList := by
  rw [Blake3.derive_key,← firstPhase]
  exact configured laws (.context ctx key obtained) own x

end HashAll
