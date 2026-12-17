import Short

/-! Observe one uncontended call to `initialize`. Compare the exchange
    requests, including their orderings, with the expected values. Keep
    the barrier, self-test and completion replies arbitrary to observe
    their order. Only the second read supplies the published high byte. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api OneBlock Checked
namespace Launch

def owner (pid : I32) : U64 := word (2^32 + pid.bv.toNat)

theorem owner_value (pid : I32) : (owner pid).val = 2^32 + pid.bv.toNat := by
  have bound : pid.bv.toNat < 2^32 := pid.bv.isLt
  exact wval (show 2^32 + pid.bv.toNat < 2^64 by omega)

private theorem combine (pid : I32) :
    4294967296#u64 ||| core.convert.num.FromU64U32.from ⟨pid.bv⟩ = owner pid := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or,core.convert.num.FromU64U32.from_val_eq,lit,owner_value]
  have bound : pid.bv.toNat < 2^32 := pid.bv.isLt
  have high : (2^32 ||| pid.bv.toNat) / 2^32 = 1 := by
    rw [Nat.or_div_two_pow,Nat.div_eq_of_lt bound]; rfl
  have low : (2^32 ||| pid.bv.toNat) % 2^32 = pid.bv.toNat := by
    rw [Nat.or_mod_two_pow,Nat.mod_eq_of_lt bound,Nat.mod_self,Nat.zero_or]
  change 2^32 ||| pid.bv.toNat = 2^32 + pid.bv.toNat
  omega

/-- The two profiles have different shift operations. The signed shift
    count in Rust and its conversion for wrapping_shl both denote 32. -/
theorem slow (h : Runtime) (pid : I32) (id : h.startup.pid = ok pid) :
    @self_test.ensure_slow h = @self_test.ensure_slow_loop h (owner pid) 0#u64 := by
  have bit : 1#u64 <<< 32#i32 = ok 4294967296#u64 ∧
      U64.wrapping_shl 1#u64 (IScalar.hcast .U32 32#i32) = 4294967296#u64 := by
    rw [show IScalar.hcast .U32 32#i32 = 32#u32 by rfl']
    exact ⟨by rfl',by rfl'⟩
  simp only [self_test.ensure_slow,Std.lift,bit,bind_ok,self_test.ensure_slow.getpid,id,
    core.num.I32.cast_unsigned,combine]

/-- Even a failed CAS gives the next loop iteration exactly its observed word. -/
theorem record_step (h : Runtime) (hi old : U8) (p : Platform) :
    @platform.Platform.record_loop.body h ⟨0#u16⟩ p (slot hi old) = (do
      let r ← h.startup.record ⟨0#u16⟩ (slot hi old) (slot hi (tag p)) .Release .Relaxed
      match r with
      | .Ok _ => ok (done ())
      | .Err now => ok (cont now)) := by
  have code : UScalar.cast .U8 (platform.Platform.read_discriminant p) = tag p := (tags p).1
  simp only [platform.Platform.record_loop.body,Std.lift,code,replace,bind_ok,
    core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak]
  congr 1

/-- A candidate published word must be accepted by the actual code.
    A wrong exchange, wrong completion store or wait cannot succeed here. -/
abbrev cold (pid : I32) (before now : U8) (claim : Result Unit) (checks : Result (Platform × Usize))
    (candidate : U16) (complete : Result Unit) : Startup where
  read _ o := match o with
    | .Acquire => ok (slot before 0#u8)
    | .Relaxed => ok (slot now 0#u8)
    | _ => fail .panic
  record _ x y a b := match a,b with
    | .Release,.Relaxed => if x = slot now 0#u8 ∧ y = candidate then ok (.Ok x) else fail .assertionFailure
    | _,_ => fail .panic
  pid := ok pid
  enter _ x y a b := match a,b with
    | .Acquire,.Acquire => if x = 0#u64 ∧ y = owner pid then (do claim; ok (.Ok x)) else fail .panic
    | _,_ => fail .panic
  finish _ x o := match o with
    | .Release => if x = 2#u64 then complete else fail .panic
    | _ => fail .panic
  wait _ := fail .panic
  checks := checks

private theorem record (r : Runtime) (pid : I32) (before now : U8) (claim : Result Unit)
    (checks : Result (Platform × Usize)) (v : U16) (complete : Result Unit) (p : Platform) :
    @platform.Platform.record {r with startup := cold pid before now claim checks v complete} p =
      if slot now (tag p) = v then ok () else fail .assertionFailure := by
  simp only [platform.Platform.record,initial,core.sync.atomic.AtomicU16Align2U16.load,bind_ok]
  unfold platform.Platform.record_loop
  rw [loop.eq_1]
  simp only [record_step,cold,true_and]
  split <;> simp only [bind_ok,bind_fail]

private theorem return_unit (x : Result Unit) : (do x; ok ()) = x := Std.bind_pure x

/-- The monitor observes the claim before the self-test. A failure in
    `claim` stops the model; a lost race (`.Err`) is a separate case. -/
theorem first (r : Runtime) (pid : I32) (before now : U8) (claim : Result Unit)
    (checks : Result (Platform × Usize)) (v : U16) (complete : Result Unit) :
    @«initialize» {r with startup := cold pid before now claim checks v complete} = (do
      claim
      let result ← checks
      if slot now (tag result.1) = v then complete else fail .assertionFailure) := by
  let h := {r with startup := cold pid before now claim checks v complete}
  have acquire : @platform.is_initialized h = ok false := by
    rw [inspected h before 0#u8 rfl]; rfl'
  have enter : h.startup.enter ⟨0#u64⟩ 0#u64 (owner pid) .Acquire .Acquire = (do claim; ok (.Ok 0#u64)) := by
    change (if 0#u64 = 0#u64 ∧ owner pid = owner pid then (do claim; ok _) else fail .panic) = _
    rw [ite_eq_left ⟨rfl,rfl⟩]
  have finish : h.startup.finish ⟨0#u64⟩ 2#u64 .Release = complete := by rfl'
  have step : @self_test.ensure_slow_loop.body h (owner pid) 0#u64 = (do
      claim
      let _ ← @self_test.run h
      complete
      ok (done ())) := by
    simp only [self_test.ensure_slow_loop.body,initial,bind_ok,core.sync.atomic.AtomicU64Align8U64.compare_exchange,
      enter,core.mem.forget,core.sync.atomic.AtomicU64Align8U64.store,finish,Std.bind_assoc]
  have ck : @self_test.run_checks h = checks := rfl
  change @«initialize» h = _
  simp only [«initialize»,self_test.ensure,acquire,bind_ok,Bool.false_eq_true,↓reduceIte,slow h pid rfl,
    self_test.ensure_slow_loop]
  rw [loop.eq_1,step]
  simp only [self_test.run,ck,bind_ok,Std.bind_assoc]
  apply congrArg (Std.bind claim)
  funext _
  apply congrArg (Std.bind checks)
  funext result
  obtain ⟨p,n⟩ := result
  simp only [uncurry_apply_pair,h,record]
  split <;> simp only [bind_ok,bind_fail,return_unit]

theorem reused (r : Runtime) (hi : U8) (p : Platform) :
    @«initialize» {r with startup := warm (slot hi (tag p))} = ok () := by
  have read := inspected {r with startup := warm (slot hi (tag p))} hi (tag p) rfl
  simp only [«initialize»,self_test.ensure,read,bind_ok]
  cases p <;> rfl'

/-- First initialization, a public call and its byte accessor. The runtime
    hands the candidate word to subsequent reads. `reused` checks re-entry. -/
noncomputable def invoke (r : Runtime) (pid : I32) (before now : U8) (checks : Result (Platform × Usize))
    (seen : U16) (action : Runtime → Result Hash) : Result (List UInt8) := do
  @«initialize» {r with startup := cold pid before now (ok ()) checks seen (ok ())}
  let d ← action {r with startup := warm seen}
  let raw ← Hash.as_bytes d
  ok (raw.val.map byte)

def expected (now : U8) (checks : Result (Platform × Usize)) (seen : U16) (value : List UInt8) :=
  Std.bind checks fun result => if slot now (tag result.1) = seen then ok value else fail .assertionFailure

/-- A call that is correct on every initialized host is correct after this startup. -/
theorem deliver (r : Runtime) (pid : I32) (before now : U8) (checks : Result (Platform × Usize))
    (seen : U16) (action : Runtime → Result Hash) (value : List UInt8)
    (correct : ∀ h : Runtime, Ready h → ∃ d, action h = ok d ∧ d.val.map byte = value) :
    invoke r pid before now checks seen action = expected now checks seen value := by
  simp only [invoke,first,bind_ok,Std.bind_assoc,expected]
  apply congrArg (Std.bind checks)
  funext result
  split
  · subst seen
    let h := {r with startup := warm (slot now (tag result.1))}
    obtain ⟨d,call,answer⟩ := correct h ⟨result.1,published h now _ rfl⟩
    unfold h at call
    simp only [bind_ok,call,Hash.as_bytes,answer]
  · rw [bind_fail]

/-- The runtime as later calls see it once `p` has been published. -/
abbrev after (r : Runtime) (now : U8) (p : Platform) : Runtime :=
  {r with startup := warm (slot now (tag p))}

private theorem ready_after (r : Runtime) (now : U8) (p : Platform) : Ready (after r now p) :=
  ⟨p,published _ now p rfl⟩

/-- `deliver` for a call that is correct on exactly the published runtime. -/
theorem deliver_at (r : Runtime) (pid : I32) (before now : U8) (checks : Result (Platform × Usize))
    (seen : U16) (action : Runtime → Result Hash) (value : List UInt8)
    (correct : ∀ p, ∃ d, action (after r now p) = ok d ∧ d.val.map byte = value) :
    invoke r pid before now checks seen action = expected now checks seen value := by
  simp only [invoke,first,bind_ok,Std.bind_assoc,expected]
  apply congrArg (Std.bind checks)
  funext result
  split
  · subst seen
    obtain ⟨d,call,answer⟩ := correct result.1
    unfold after at call
    simp only [bind_ok,call,Hash.as_bytes,answer]
  · rw [bind_fail]

open Walk
variable [pending : Pending] [hot : RootCalls]

/-- Every message length after the observed startup. The worker contracts
    are stated on the published runtime, where detection is a fact: no
    `Ready` premise is left. Their `ready` field is supplied here. -/
theorem long (r : Runtime) (pid : I32) (before now : U8) (checks : Result (Platform × Usize)) (seen : U16)
    (law : ∀ p, Ready (after r now p) → Serial.Lower (after r now p) pending hot)
    (hint : ∀ p, Serial.Prefetch (after r now p)) (x : Input) :
    invoke r pid before now checks seen (fun h => @convenience.hash h pending hot x) =
      expected now checks seen (Blake3.hash (bytes x.val) 32).data.toList ∧
    ∀ m : Mode, invoke r pid before now checks seen (fun h => @convenience.hash_with h pending hot m x) =
      expected now checks seen (Entry.output m x) := by
  constructor
  · apply deliver_at; intro p
    let _ : Runtime := after r now p
    obtain ⟨v,call,_,value⟩ := Entry.plain (law p (ready_after r now p)) (hint p) x
    exact ⟨v,call,value⟩
  · intro m
    apply deliver_at; intro p
    let _ : Runtime := after r now p
    exact Entry.hash_with (law p (ready_after r now p)) (hint p) m x

end Launch
