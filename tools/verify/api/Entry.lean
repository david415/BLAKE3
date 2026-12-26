import Route
import BlockClaims

/-! The same four entry modes for both architectures. The raw context's
    bytes go through the non-prefetching serial path, not an oracle. The
    input message may be empty and need not have the shape of the context. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput OneBlock Walk
namespace Entry
open Serial

/-- Contexts are byte strings in the source model. No terminating NUL,
    case folding or other text conversion. -/
def domainOf : Mode → Walk.Domain
  | .Plain => ⟨Blake3.IV,0⟩
  | .Keyed k => ⟨Blake3.wordsLE (bytes k.val) 0 8,Blake3.KEYED_HASH⟩
  | .DeriveKey c => ⟨Blake3.wordsLE
      (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes c.val) 32) 0 8,Blake3.DERIVE_KEY_MATERIAL⟩
  | .DeriveKeyWith ck => ⟨Blake3.wordsLE (bytes ck.val) 0 8,Blake3.DERIVE_KEY_MATERIAL⟩

def output (m : Mode) (x : Input) : List UInt8 :=
  (Blake3.blake3 (domainOf m).key (domainOf m).mode (bytes x.val) 32).data.toList

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

noncomputable def prepare (m : Mode) (own : Bool) : Result TreeHasher := do
  let s ← TreeHasher.new m
  if own then TreeHasher.impl.on_this_core s else ok s

/-- Before assuming anything about the services, factor the raw context
    through the actual prepared-key API. This includes failure: a failed
    first phase cannot become an accepted key or a returned digest. -/
theorem first (ctx : Str) (own : Bool) :
    prepare (.DeriveKey ctx) own = Std.bind (context_key ctx) (fun k => prepare (.DeriveKeyWith k) own) ∧
    ∀ x : Input, convenience.hash_with (.DeriveKey ctx) x =
      Std.bind (context_key ctx) (fun k => convenience.hash_with (.DeriveKeyWith k) x) := by
  constructor
  · simp only [prepare,TreeHasher.new,domain.Domain.from_mode,Std.bind_assoc]
  · intro x
    simp only [domain.Domain.from_mode,convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,
      Mode.key,Mode.key_and_flags,bind_ok,Std.bind_assoc]

/-- Correctness at just this input, so the API proofs can use either
    the general tree proof or the one-chunk path with fewer assumptions. -/
abbrev Exact (run : Input → CV → U8 → Result Hash) (x : Input) :=
  ∀ (key : CV) (f : U8), ∃ v, run x key f = ok v ∧ v.val.map byte =
    (Blake3.blake3 (words key) f.val.toUInt32 (bytes x.val) 32).data.toList

theorem regular (law : Lower host pending hot) (x : Input) : Exact hash_serial x := by
  intro key f
  obtain ⟨p,detected⟩ : ∃ p, platform.Platform.detect = ok p := law.ready
  rw [hash_serial,detected,bind_ok]
  exact from_platform law p x key f false (by simp)

theorem cold (law : Lower host pending hot) (hint : Prefetch host) (x : Input) : Exact hash_serial_cold x := by
  intro key f
  obtain ⟨p,detected⟩ : ∃ p, platform.Platform.detect = ok p := law.ready
  rw [hash_serial_cold,detected,bind_ok]
  exact from_platform law p x key f true (fun _ => hint)

theorem context_from (ctx : Str) (serial : Exact hash_serial ctx) :
    ∃ ck, context_key ctx = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 := by
  let s : Input := ctx
  have utf8 : core.str.Str.as_bytes ctx = ok s := rfl
  obtain ⟨v,run,post⟩ := serial IV 32#u8
  change hash_serial s IV 32#u8 = ok v at run
  refine ⟨v,?_,?_⟩
  · simp only [context_key,utf8,show DERIVE_KEY_CONTEXT = ok 32#u8 by rw [DERIVE_KEY_CONTEXT]; rfl,
      bind_ok,run,ContextKey.from_bytes]
  · apply ByteArray.ext; apply Array.toList_inj.mp
    rw [data,post,iv_words]; rfl

/-- The full first phase for every context. No prefetch premise. -/
theorem context (law : Lower host pending hot) (ctx : Str) :
    ∃ ck, context_key ctx = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 :=
  context_from ctx (regular law ctx)

theorem mode_from (m : Mode) (phase : ∀ ctx, m = .DeriveKey ctx →
    ∃ ck, context_key ctx = ok ck ∧ bytes ck.val =
      Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32) :
    DomainOf host m (domainOf m).key (domainOf m).mode := by
  cases m with
  | Plain => exact .plain
  | Keyed k => exact .keyed k
  | DeriveKeyWith k => exact .prepared k
  | DeriveKey c =>
    obtain ⟨k,run,post⟩ := phase c rfl
    simp only [domainOf,← post]
    exact .context c k run

theorem mode (law : Lower host pending hot) (m : Mode) :
    DomainOf host m (domainOf m).key (domainOf m).mode :=
  mode_from m (fun ctx _ => context law ctx)

theorem with_from (m : Mode) (x : Input) (domain : DomainOf host m (domainOf m).key (domainOf m).mode)
    (serial : Exact hash_serial_cold x) :
    ∃ v, convenience.hash_with m x = ok v ∧ v.val.map byte = output m x := by
  obtain ⟨k,f,found,w,tag⟩ := scratch domain none
  obtain ⟨v,run,post⟩ := serial k f
  refine ⟨v,?_,by rw [post,w,tag]; rfl⟩
  simp only [convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,bind_ok,found,uncurry_apply_pair,run]

theorem hash_with (law : Lower host pending hot) (hint : Prefetch host) (m : Mode) (x : Input) :
    ∃ v, convenience.hash_with m x = ok v ∧ v.val.map byte = output m x :=
  with_from m x (mode law m) (cold law hint x)

theorem plain_from (x : Input) (serial : Exact hash_serial_cold x) :
    ∃ v, convenience.hash x = ok v ∧ convenience.hash_with .Plain x = ok v ∧
      v.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList := by
  obtain ⟨v,run,post⟩ := serial IV 0#u8
  refine ⟨v,?_,?_,?_⟩
  · simp only [convenience.hash,run]
  · simp only [convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,
      Mode.key,bind_ok,uncurry_apply_pair,run]
  · rw [post,iv_words]; rfl

theorem plain (law : Lower host pending hot) (hint : Prefetch host) (x : Input) :
    ∃ v, convenience.hash x = ok v ∧ convenience.hash_with .Plain x = ok v ∧
      v.val.map byte = (Blake3.hash (bytes x.val) 32).data.toList :=
  plain_from x (cold law hint x)

/-- No cold-call prefetch premise, even for a raw derive-key context. -/
theorem receiver (law : Lower host pending hot) (tree : HashAll.Inputs host pending hot) (m : Mode) (own : Bool) :
    ∃ s, prepare m own = ok s ∧ s.on_this_core = own ∧ ∀ x : Input, ∃ v,
      s.hash x = ok v ∧ Hash.as_bytes v = ok v ∧ v.val.map byte = output m x := by
  obtain ⟨d,init,w,tag⟩ := setup (mode law m)
  refine ⟨⟨d,own⟩,?_,rfl,?_⟩
  · rw [prepare,init,bind_ok]; cases own <;> rfl
  · intro x
    obtain ⟨u,run,value⟩ := HashAll.hash tree ⟨d,own⟩ x
    exact ⟨u,run,rfl,by simp only [output,← w,← tag]; exact value⟩

omit host pending hot in
theorem same {v u : Hash} (h : v.val.map byte = u.val.map byte) : v = u := by
  apply Std.Array.ext
  exact List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun t : UInt8 => (⟨t.toBitVec⟩ : U8)) e) h

/-- The public contract: constructing once and hashing repeatedly gives
    precisely the same `Hash` as calling `hash_with` each time. Both return
    the C2SP bytes, not just values equal to each other. -/
theorem equivalent (law : Lower host pending hot) (hint : Prefetch host)
    (tree : HashAll.Inputs host pending hot) (m : Mode) (own : Bool) :
    ∃ s, prepare m own = ok s ∧ s.on_this_core = own ∧ ∀ x : Input, ∃ v,
      s.hash x = ok v ∧ convenience.hash_with m x = ok v ∧ Hash.as_bytes v = ok v ∧
      v.val.map byte = output m x := by
  obtain ⟨s,init,pinned,run⟩ := receiver law tree m own
  refine ⟨s,init,pinned,?_⟩
  intro x
  obtain ⟨u,hotCall,access,result⟩ := run x
  obtain ⟨v,once,value⟩ := hash_with law hint m x
  have eq : v = u := same (value.trans result.symm)
  exact ⟨u,hotCall,eq ▸ once,access,result⟩

/-- Derive once and reuse: a single key and a single receiver serve all
    subsequent inputs. Agreement holds for either choice of `on_this_core`. -/
theorem derive (law : Lower host pending hot) (hint : Prefetch host)
    (tree : HashAll.Inputs host pending hot) (ctx : Str) (own : Bool) :
    ∃ ck s, context_key ctx = ok ck ∧
      bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32 ∧
      prepare (.DeriveKey ctx) own = ok s ∧ prepare (.DeriveKeyWith ck) own = ok s ∧
      ∀ x : Input, ∃ v, s.hash x = ok v ∧ convenience.hash_with (.DeriveKey ctx) x = ok v ∧
        convenience.hash_with (.DeriveKeyWith ck) x = ok v ∧
        v.val.map byte = (Blake3.derive_key (bytes ctx.val) (bytes x.val) 32).data.toList := by
  obtain ⟨ck,got,bytes_eq⟩ := context law ctx
  obtain ⟨s,init,_,use⟩ := equivalent law hint tree (.DeriveKey ctx) own
  have same := (first ctx own).1
  rw [got,bind_ok] at same
  refine ⟨ck,s,got,bytes_eq,init,same ▸ init,?_⟩
  intro x
  obtain ⟨v,run,raw,_,value⟩ := use x
  refine ⟨v,run,raw,?_,value⟩
  rw [(first ctx own).2 x,got,bind_ok] at raw
  exact raw

/-- The same first phase also discharges the raw-context obligation in
    `compress_at` for every representable C2SP 32-byte XOF window. -/
theorem window (law : Lower host pending hot) (short : OneBlock.Short host) (ctx : Str) (own : Bool) (x : Input) (t : U64)
    (h : x.val.length ≤ 64) (ht : t.val < 2^58) :
    OneBlock.call (.DeriveKey ctx) own x t = ok ((Blake3.derive_key (bytes ctx.val) (bytes x.val)
      (64*t.val+32)).data.toList.drop (64*t.val)) := by
  obtain ⟨ck,got,phase⟩ := context law ctx
  exact OneBlock.derive law.ready law.ordinary short ctx ck got phase own x t h ht

end Entry
