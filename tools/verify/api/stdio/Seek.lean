import Contract

/-! `std::io::Seek` on the real wrapper. Resolve relative positions over
    mathematical integers. No wrapping around the end, and neither kind
    of refused request may move the cursor. -/
open Aeneas Aeneas.Std Result threads_std Checked
namespace StdioVerify.Seek

abbrev Reader := wrappers.OutputReader
abbrev From := core.io.seek.SeekFrom
abbrev Reply := core.result.Result U64 core.io.error.Error
abbrev seek [StdioRuntime] := wrappers.OutputReader.Insts.CoreIoSeekSeek.seek

def limit : Nat := 2^64 - 1

def clip (n : Nat) : U64 := UScalar.ofNatCore (min n limit) (by
  rw [UScalarTy.U64_numBits_eq,limit]; omega)

theorem clip_val (n : Nat) : (clip n).val = min n limit := UScalar.ofNatCore_val_eq _

def target (start : U64) : From → Option U64
  | .Start x => some x
  | .End _ => none
  | .Current d =>
    let n : Int := start.val + d.val
    if n < 0 then none else some (clip n.toNat)

private theorem bound (x : U64) : x.val ≤ limit := by
  have h := x.hBounds; rw [UScalarTy.U64_numBits_eq] at h
  unfold limit; omega

private theorem widen (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  have le : (x.val : Int) ≤ IScalar.max .I128 := by
    have := bound x; unfold limit at this; rw [IScalar.max,IScalarTy.I128_numBits_eq]; omega
  have step := UScalar.hcast_inBounds_spec .I128 x le
  rwa [Std.lift,WP.spec_ok] at step

/-- Even `u64::MAX + i64::MAX` and `0 + i64::MIN` are exact, for
    both the checked and wrapping operations emitted by the compiler. -/
theorem relative (x : U64) (d : I64) :
    let a := UScalar.hcast .I128 x
    let b := IScalar.cast .I128 d
    ∃ sum, (a + b = ok sum ∧ Std.lift (I128.wrapping_add a b) = ok sum) ∧
      sum.val = (x.val : Int) + d.val := by
  intro a b
  have dx := d.hBounds
  have hx := bound x
  unfold limit at hx
  rw [IScalarTy.I64_numBits_eq] at dx
  have lo : IScalar.min .I128 = -(2^127) := by rw [IScalar.min]; rfl
  have hi : IScalar.max .I128 = 2^127-1 := by rw [IScalar.max]; rfl
  have va : a.val = x.val := widen x
  have vb : b.val = d.val := by
    have cast := IScalar.cast_inBounds_spec .I128 d (by rw [lo,hi]; omega)
    rw [Std.lift,WP.spec_ok] at cast; exact cast
  obtain ⟨s,add,v,bits⟩ := succeeds
    (IScalar.add_bv_spec (x := a) (y := b) (by rw [lo]; omega) (by rw [hi]; omega))
  refine ⟨s,⟨add,?_⟩,by rwa [va,vb] at v⟩
  apply congrArg ok
  apply IScalar.eq_of_val_eq
  change (I128.wrapping_add a b).bv.toInt = s.bv.toInt
  rw [I128.wrapping_add_bv_eq,bits]

private theorem convert (n : I128) (nonneg : 0 ≤ n.val) :
    ∃ m, core.cmp.min core.cmp.OrdI128 n (UScalar.hcast .I128 core.num.U64.MAX) = ok m ∧
      U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from m = ok (.Ok (clip n.val.toNat)) := by
  let top := UScalar.hcast .I128 core.num.U64.MAX
  let m := core.cmp.impls.OrdI128.min n top
  have high : top.val = (limit : Int) := by rw [show top.val = _ from widen core.num.U64.MAX]; rfl
  have low : m.val = min n.val (limit : Int) := by
    unfold m; rw [core.cmp.impls.OrdI128.min_val,high]
  have okRange : 0 ≤ m.val ∧ m.val < 2^64 := by unfold limit at low; omega
  have val := IScalar.hcast_inBounds_spec .U64 m (by rw [UScalar.max,UScalarTy.U64_numBits_eq]; omega)
  rw [Std.lift,WP.spec_ok] at val
  refine ⟨m,rfl,?_⟩
  have eq : IScalar.hcast .U64 m = clip n.val.toNat := by
    apply UScalar.eq_of_val_eq; rw [clip_val]; omega
  rw [U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from,ite_eq_left okRange,eq]

variable [rt : StdioRuntime]

/-- The returned position must be that of the *updated* reader. -/
def move (r : Reader) (p : U64) : Result (Reply × Reader) :=
  Std.bind (rt.xof_set_position r p) fun t => Std.bind (rt.xof_position t) fun j => ok (.Ok j,t)

def refuse (r : Reader) (why : String) : Result (Reply × Reader) :=
  ok (.Err (rt.io_error .InvalidInput (threads_std.toStr why)),r)

/-- No position, setter or stream premise, even on their failure paths. -/
theorem from_end (r : Reader) (d : I64) :
    seek r (.End d) = refuse r "seek from end not supported" := by
  simp only [seek,wrappers.OutputReader.Insts.CoreIoSeekSeek.seek,Std.lift,bind_ok,
    alloc.io.error.Error.new,refuse]

theorem absolute (r : Reader) (x : U64) : seek r (.Start x) = move r x := by
  have nonneg : 0 ≤ (UScalar.hcast .I128 x).val := by rw [widen]; omega
  obtain ⟨m,pick,cast⟩ := convert _ nonneg
  have back : clip (UScalar.hcast .I128 x).val.toNat = x := by
    apply UScalar.eq_of_val_eq; rw [clip_val,widen,Int.toNat_natCast,Nat.min_eq_left (bound x)]
  have no : ¬ (UScalar.hcast .I128 x) < 0#i128 := by simpa using nonneg
  rw [back] at cast
  simp only [seek,wrappers.OutputReader.Insts.CoreIoSeekSeek.seek,Std.lift,bind_ok,no,↓reduceIte,
    pick,cast,core.result.Result.expect,wrappers.OutputReader.set_position,wrappers.OutputReader.position,
    blake3_servil_core.OutputReader.set_position,blake3_servil_core.OutputReader.position,Std.bind_pure,move]

/-- No assumption that either observation, or the setter, succeeds.
    Negative offsets are allowed precisely down to position zero. -/
theorem current (r : Reader) (d : I64) : seek r (.Current d) =
    Std.bind (rt.xof_position r) fun now =>
      if (now.val : Int) + d.val < 0 then refuse r "seek before start"
      else move r (clip ((now.val : Int) + d.val).toNat) := by
  rw [seek,wrappers.OutputReader.Insts.CoreIoSeekSeek.seek,Std.lift,bind_ok,
    wrappers.OutputReader.position,blake3_servil_core.OutputReader.position]
  apply congrArg (Std.bind _); funext now
  obtain ⟨sum,add,v⟩ := relative now d
  have neg : sum < 0#i128 ↔ (now.val : Int) + d.val < 0 := by simp [v]
  rw [Std.lift,bind_ok,Std.lift,bind_ok]
  by_cases below : (now.val : Int) + d.val < 0
  · simp only [add,bind_ok,neg,below,↓reduceIte,alloc.io.error.Error.new,refuse]
  · obtain ⟨m,pick,cast⟩ := convert sum (by omega)
    rw [v] at cast
    simp only [add,bind_ok,neg,below,↓reduceIte,pick,cast,core.result.Result.expect,
      wrappers.OutputReader.set_position,wrappers.OutputReader.position,
      blake3_servil_core.OutputReader.position,blake3_servil_core.OutputReader.set_position,
      Std.bind_pure,move]

/-- A negative target never calls the setter, even if the setter
    would fail. A negative *offset* alone need not be refused. -/
theorem before_start (r : Reader) (p : U64) (d : I64) (atPos : rt.xof_position r = ok p)
    (below : (p.val : Int) + d.val < 0) :
    seek r (.Current d) = refuse r "seek before start" := by
  rw [current,atPos,bind_ok,ite_eq_left below]

/-- The setter assumption is *additional*, not silently included in
    any pre-existing read theorem. `Reader` has only a stream and cursor. -/
def Sets (lib : StdioRuntime) : Prop :=
  ∀ (r : Reader) (x : U64), lib.xof_set_position r x = ok { r with pos := x }

omit rt in
theorem consistent : ∃ lib : StdioRuntime, StdioContract lib ∧ Sets lib :=
  ⟨exampleRuntime,example_contract,fun _ _ => rfl⟩

def after (p : U64) (q : From) := (target p q).getD p

def answer (p : U64) (q : From) : Reply :=
  match target p q with
  | some x => .Ok x
  | none => .Err (rt.io_error .InvalidInput (threads_std.toStr (match q with
      | .End _ => "seek from end not supported"
      | _ => "seek before start")))

/-- All requests. Both the return value and stored cursor follow the
    integer specification. Failure preserves the whole reader. -/
theorem cursor (observe : ∀ r, rt.xof_position r = ok r.pos) (setter : Sets rt)
    (r : Reader) (q : From) :
    seek r q = ok (answer r.pos q,{ r with pos := after r.pos q }) := by
  cases q with
  | End d => rw [from_end]; rfl
  | Start x => simp only [absolute,move,setter r x,bind_ok,observe,answer,target,after,Option.getD_some]
  | Current d =>
    simp only [current,observe,bind_ok,answer,target,after]
    split
    · rfl
    · simp only [move,setter r _,bind_ok,observe,Option.getD_some]

/-- Large positive relative seeks saturate at the last *cursor*,
    not the last readable byte. No `i64`-width addition. -/
theorem clamped (observe : ∀ r, rt.xof_position r = ok r.pos) (setter : Sets rt)
    (r : Reader) (d : I64) (high : (limit : Int) ≤ (r.pos.val : Int) + d.val) :
    seek r (.Current d) = ok (.Ok core.num.U64.MAX,{ r with pos := core.num.U64.MAX }) := by
  have hi : clip ((r.pos.val : Int) + d.val).toNat = core.num.U64.MAX := by
    apply UScalar.eq_of_val_eq; rw [clip_val,Nat.min_eq_right (by omega)]; decide
  have valid : ¬ (r.pos.val : Int) + d.val < 0 := by omega
  rw [current,observe,bind_ok,ite_eq_right valid,hi]
  simp only [move,setter r _,bind_ok,observe]

/-- A pair of opposite, representable relative offsets undoes the
    seek whenever the intermediate position neither underflows nor clips.
    No premise about further reads or the content of the stream. -/
theorem inverse (observe : ∀ r, rt.xof_position r = ok r.pos) (setter : Sets rt)
    (r : Reader) (d back : I64) (opposite : d.val + back.val = 0)
    (lo : 0 ≤ (r.pos.val : Int) + d.val) (hi : (r.pos.val : Int) + d.val ≤ limit) :
    ∃ p, p.val = (r.pos.val : Int) + d.val ∧
      seek r (.Current d) = ok (.Ok p,{ r with pos := p }) ∧
      seek { r with pos := p } (.Current back) = ok (.Ok r.pos,r) := by
  let p := clip ((r.pos.val : Int) + d.val).toNat
  have val : (p.val : Int) = (r.pos.val : Int) + d.val := by unfold p; rw [clip_val]; omega
  have prev : clip ((p.val : Int) + back.val).toNat = r.pos := by
    apply UScalar.eq_of_val_eq; rw [clip_val]; have := bound r.pos; omega
  refine ⟨p,val,?_,?_⟩
  · rw [current,observe,bind_ok,ite_eq_right (not_lt.mpr lo)]
    simp only [move,setter r _,bind_ok,observe,p]
  · have valid : ¬ (p.val : Int) + back.val < 0 := by omega
    simp only [current,observe,bind_ok,valid,↓reduceIte,prev,move,setter _ r.pos]

end StdioVerify.Seek
