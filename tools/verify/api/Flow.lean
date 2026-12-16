/-! The structured-LLBC change in `hot.py` is just tail distribution:

      prefix; switch tag { a; b }; tail
      prefix; switch tag { a ++ tail; b ++ tail }

    The checker interns *whole* statements, including any cleanup edges,
    not just their opcodes. The two sequences for each case are recovered
    independently from the saved files. `Effects` allows any state-dependent
    interpretation of those atoms and either branch selection. Return,
    panic, etc. may stop the sequence at any point. This is an order and
    control-flow lemma, not a semantics of Rust, borrows or raw pointers. -/
namespace HotFlow

structure Plan where
  initial : List Nat
  tag : Nat
  full : List Nat
  partialBlock : List Nat
  tail : List Nat

structure Effects (State Stop : Type) where
  step : Nat → State → Except Stop State
  choose : Nat → State → Except Stop (Bool × State)

variable {State Stop : Type} (e : Effects State Stop)

def run : List Nat → State → Except Stop State
  | [], s => .ok s
  | i :: rest, s => match e.step i s with
    | .error x => .error x
    | .ok t => run rest t

def execute (p : Plan) (s : State) : Except Stop State :=
  match run e p.initial s with
  | .error x => .error x
  | .ok t => match e.choose p.tag t with
    | .error x => .error x
    | .ok (full, u) => match run e (if full then p.full else p.partialBlock) u with
      | .error x => .error x
      | .ok v => run e p.tail v

theorem append (xs ys : List Nat) (s : State) :
    run e (xs ++ ys) s = match run e xs s with
      | .error x => .error x
      | .ok t => run e ys t := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append,run]
    cases e.step i s with
    | error => rfl
    | ok t => exact ih t

/-- `FlowCheck.lean` instantiates this theorem on each extraction. -/
theorem distribute (p q : Plan) (pre : p.initial = q.initial) (tag : p.tag = q.tag)
    (a : p.full ++ p.tail = q.full ++ q.tail)
    (b : p.partialBlock ++ p.tail = q.partialBlock ++ q.tail) (s : State) :
    execute e p s = execute e q s := by
  unfold execute
  rw [pre,tag]
  cases run e q.initial s with
  | error => rfl
  | ok t =>
    simp only
    cases e.choose q.tag t with
    | error => rfl
    | ok pair =>
      obtain ⟨bit,u⟩ := pair
      cases bit
      · exact (append e p.partialBlock p.tail u).symm.trans
          ((congrArg (fun xs => run e xs u) b).trans (append e q.partialBlock q.tail u))
      · exact (append e p.full p.tail u).symm.trans
          ((congrArg (fun xs => run e xs u) a).trans (append e q.full q.tail u))

end HotFlow
