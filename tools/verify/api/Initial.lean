import Key
import Walk.Steps

/-! The two native suites use the same Rust mode setup. `DomainOf` records
    the result of the *extracted* first phase, if needed. `Entry` will
    discharge this observation against C2SP for arbitrary context lengths. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked

/-- Both `TreeHasher` and serial entry points evaluate this threshold,
    including on x86-64 where the resulting size bit has no effect. -/
theorem HashRoute.start : SME2_SIZED_LEN = ok 16384#usize := by
  obtain ⟨v,pair,val⟩ := Walk.limit 16#usize (by rw [lit,maxDegree,lit]; decide)
  have e : v = 16384#usize := UScalar.eq_of_val_eq (by rw [val,lit,lit])
  rw [SME2_SIZED_LEN,pair.1,e]

namespace OneBlock

theorem iv_words : words IV = Blake3.IV := by
  apply Vector.toList_inj.mp; rw [words_list,IV]; rfl

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

/-- Constructor through byte accessor. The Bool chooses whether to call
    on_this_core. The only observation after as_bytes is a change of byte type. -/
noncomputable def call (m : Mode) (own : Bool) (x : S U8) (t : U64) : Result (List UInt8) := do
  let s ← Compressor.new m
  let s ← if own then Compressor.impl.on_this_core s else ok s
  let y ← s.compress_at x t
  let z ← Hash.as_bytes y
  ok (z.val.map byte)

inductive DomainOf (r : Runtime) : Mode → KeyWords → UInt32 → Prop where
  | plain : DomainOf r .Plain Blake3.IV 0
  | keyed (k : Key) : DomainOf r (.Keyed k) (Blake3.wordsLE (bytes k.val) 0 8) Blake3.KEYED_HASH
  | prepared (k : ContextKey) : DomainOf r (.DeriveKeyWith k)
      (Blake3.wordsLE (bytes k.val) 0 8) Blake3.DERIVE_KEY_MATERIAL
  | context (s : Str) (k : ContextKey) (got : @context_key r pending hot s = ok k) :
      DomainOf r (.DeriveKey s) (Blake3.wordsLE (bytes k.val) 0 8) Blake3.DERIVE_KEY_MATERIAL

variable {m : Mode} {k : KeyWords} {f : UInt32}

theorem load (mode : DomainOf host m k f) :
    ∃ d, domain.Domain.from_mode m = ok d ∧ words d.key = k ∧ d.flags.val.toUInt32 = f := by
  have keyed : KEYED_HASH = ok 16#u8 := by rw [KEYED_HASH]; rfl
  have derive : DERIVE_KEY_MATERIAL = ok 64#u8 := by rw [DERIVE_KEY_MATERIAL]; rfl
  cases mode with
  | plain => exact ⟨⟨IV,0#u8⟩,by simp [domain.Domain.from_mode,domain.Domain.plain],iv_words,rfl⟩
  | keyed p =>
    refine ⟨⟨KeyLoad.cv p,16#u8⟩,?_,KeyLoad.layout p,rfl⟩
    simp only [domain.Domain.from_mode,KeyLoad.load,keyed,bind_ok]
  | prepared p =>
    refine ⟨⟨KeyLoad.cv p,64#u8⟩,?_,KeyLoad.layout p,rfl⟩
    simp only [domain.Domain.from_mode,ContextKey.as_bytes,KeyLoad.load,derive,bind_ok]
  | context s p got =>
    refine ⟨⟨KeyLoad.cv p,64#u8⟩,?_,KeyLoad.layout p,rfl⟩
    simp only [domain.Domain.from_mode,got,ContextKey.as_bytes,KeyLoad.load,derive,bind_ok]

theorem setup (mode : DomainOf host m k f) :
    ∃ d, TreeHasher.new m = ok ⟨d,false⟩ ∧ words d.key = k ∧ d.flags.val.toUInt32 = f := by
  obtain ⟨d,found,key,flags⟩ := load mode
  exact ⟨d,by rw [TreeHasher.new,found,bind_ok],key,flags⟩

theorem setup_compressor (mode : DomainOf host m k f) :
    ∃ d, Compressor.new m = ok ⟨d,false⟩ ∧ words d.key = k ∧ d.flags.val.toUInt32 = f := by
  obtain ⟨d,found,key,flags⟩ := load mode
  exact ⟨d,by rw [Compressor.new,found,bind_ok],key,flags⟩

/-- `Mode::key` borrows the IV and leaves scratch unchanged for `Plain`.
    Every other mode writes the returned key, including a derived key. -/
theorem scratch (mode : DomainOf host m k f) (room : Option CV) :
    ∃ v t, m.key room = ok ((v,t),match m with | .Plain => room | _ => some v) ∧
      words v = k ∧ t.val.toUInt32 = f := by
  obtain ⟨d,found,key,flags⟩ := load mode
  have args : m.key_and_flags = ok (d.key,d.flags) := by
    simp only [Mode.key_and_flags,found,bind_ok,domain.Domain.impl.key,domain.Domain.impl.flags]
  cases mode with
  | plain => exact ⟨IV,0#u8,rfl,iv_words,rfl⟩
  | _ =>
    refine ⟨d.key,d.flags,?_,key,flags⟩
    simp only [Mode.key,args,core.mem.maybe_uninit.MaybeUninit.write,bind_ok,uncurry_apply_pair]
end OneBlock
