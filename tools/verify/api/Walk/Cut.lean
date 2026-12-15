import Theorems

/-! A cut of the reference tree. There is no Rust, SIMD width or walk
    in this definition. A tip covers one whole reference subtree, not
    necessarily a single chunk. A fork partitions an interval exactly at
    leftCount. The left row has power-of-two length, at least the right's. -/
namespace Walk
open Blake3
abbrev Words := Vector UInt32 8
abbrev Forest := Array Blake3.Node

structure Domain where
  key : Words
  mode : UInt32

def node (d : Domain) (a : Forest) (i n : Nat) := Blake3.tree.go d.key d.mode a i n

def pair (d : Domain) (a : Forest) (i n : Nat) :=
  [(node d a i (leftCount n)).cv, (node d a (i+leftCount n) (n-leftCount n)).cv]

theorem forkNode (d : Domain) (a : Forest) (i n : Nat) (h : 2 ≤ n) :
    node d a i n = parentNode d.key d.mode (node d a i (leftCount n)).cv
      (node d a (i+leftCount n) (n-leftCount n)).cv := by
  unfold node
  rw [Blake3.tree.go, dite_eq_right (by omega)]

/-- One horizontal layer of ordinary (not ROOT) parents, with an
    unpaired last value carried unmodified. -/
def layer (d : Domain) : List Words → List Words
  | [] => []
  | [v] => [v]
  | x::y::vs => (parentNode d.key d.mode x y).cv :: layer d vs

theorem layer_size (d : Domain) (xs : List Words) :
    (layer d xs).length = (xs.length+1)/2 := by
  match xs with
  | [] | [_] => simp [layer]
  | _::_::xs =>
    rw [layer,List.length_cons,layer_size,List.length_cons,List.length_cons]; omega

private theorem layer_append (d : Domain) (xs ys : List Words) (even : xs.length % 2 = 0) :
    layer d (xs ++ ys) = layer d xs ++ layer d ys := by
  match xs with
  | [] => rfl
  | [_] => simp at even
  | _::_::xs =>
    simp only [List.length_cons] at even
    rw [List.cons_append,List.cons_append,layer,layer,List.cons_append,layer_append d xs ys (by omega)]

inductive Cut (d : Domain) (a : Forest) : Nat → Nat → List Words → Prop where
  | tip {i n : Nat} (pos : 0 < n) (fits : i+n ≤ a.size) : Cut d a i n [(node d a i n).cv]
  | fork {i n : Nat} {xs ys : List Words} (split : 2 ≤ n)
      (left : Cut d a i (leftCount n) xs)
      (right : Cut d a (i+leftCount n) (n-leftCount n) ys)
      (pow : ∃ k, xs.length = 2^k) (big : ys.length ≤ xs.length) : Cut d a i n (xs ++ ys)

namespace Cut
variable {d : Domain} {a : Forest} {i n : Nat} {vs : List Words}

theorem sizes (c : Cut d a i n vs) : 0 < vs.length ∧ vs.length ≤ n ∧ i+n ≤ a.size := by
  induction c with
  | tip pos fits => exact ⟨Nat.zero_lt_one,pos,fits⟩
  | @fork i n xs ys split left right _ _ hl hr =>
    have := leftCount_lt n split
    rw [List.length_append]; omega

theorem one (c : Cut d a i n vs) (h : vs.length = 1) : vs = [(node d a i n).cv] := by
  cases c with
  | tip => rfl
  | fork _ l r _ _ =>
    have := l.sizes; have := r.sizes; rw [List.length_append] at h; omega

theorem two (c : Cut d a i n vs) (h : vs.length = 2) : vs = pair d a i n := by
  cases c with
  | tip => simp at h
  | fork _ l r _ _ =>
    have := l.sizes; have := r.sizes; rw [List.length_append] at h
    rw [l.one (by omega),r.one (by omega)]; rfl

/-- Parallel pairing cannot join across a reference split prematurely:
    either the left cut is even, or both children are already singletons. -/
theorem reduce (c : Cut d a i n vs) : Cut d a i n (layer d vs) := by
  induction c with
  | tip p b => exact .tip p b
  | @fork i n xs ys split l r pow big hl hr =>
    obtain ⟨k,hk⟩ := pow
    cases k with
    | zero =>
      rw [Nat.pow_zero] at hk
      have := r.sizes
      have endBound := leftCount_lt n split
      have tip : Cut d a i n [(node d a i n).cv] := .tip (by omega) (by omega)
      rw [forkNode d a i n split] at tip
      rw [l.one hk,r.one (by omega)]
      exact tip
    | succ k =>
      rw [Nat.pow_succ] at hk
      rw [layer_append d xs ys (by omega)]
      exact .fork split hl hr ⟨k, by rw [layer_size]; omega⟩ (by rw [layer_size,layer_size]; omega)
end Cut

/-- All leaves, in their original order, form a cut. -/
def leaves (a : Forest) (i n : Nat) := (List.range' i n).map fun j => a[j]!.cv

@[simp] theorem leaves_size (a : Forest) (i n : Nat) : (leaves a i n).length = n := by
  simp [leaves]

theorem leaves_cut (d : Domain) (a : Forest) (i n : Nat) (pos : 0 < n) (bound : i+n ≤ a.size) :
    Cut d a i n (leaves a i n) := by
  by_cases h : n = 1
  · subst n
    have eq : node d a i 1 = a[i]! := by rw [node,Blake3.tree.go,dite_eq_left (by decide)]
    have t := Cut.tip (d:=d) (a:=a) (i:=i) (n:=1) pos bound
    rw [eq] at t; exact t
  · have hn : 2 ≤ n := by omega
    have lt := leftCount_lt n hn
    have lp := leftCount_pos n
    have l := leaves_cut d a i (leftCount n) lp (by omega)
    have r := leaves_cut d a (i+leftCount n) (n-leftCount n) (by omega) (by omega)
    have s := Cut.fork hn l r (by rw [leaves_size]; exact left_power_of_two n)
      (by rw [leaves_size,leaves_size]; exact left_big n hn)
    unfold leaves at s
    rw [← List.map_append,List.range'_append_1,Nat.add_sub_of_le (Nat.le_of_lt lt)] at s
    exact s
termination_by n
decreasing_by all_goals omega
end Walk
