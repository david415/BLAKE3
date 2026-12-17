import Walk.Codec

/-! Sufficient conditions on the seven existing `tree::Kernels` methods.
    No premise on tree::wide, tree::children, tree::root_children or the hash
    of a multi-chunk message. `Model.lean` gives a simultaneous witness. -/
open Aeneas Aeneas.Std Result actual_api Blake3
namespace Walk

def Full (n : Nat) := ∃ k, n = 2^k

structure Degree (w : Nat) : Prop where
  lo : 2 ≤ w
  hi : w ≤ maxDegree.val
  power : Full w

/-- The arithmetic endpoint `stop` is fixed throughout the recursion. At
    the root it is the actual input length. This tracks the distance, not
    permission for a native operation to read beyond the current slice. -/
structure Room (x : Input) (ahead : Usize) (t : U64) (i stop : Nat) : Prop where
  tail : x.val.length + ahead.val < 2^UScalarTy.Usize.numBits
  numbers : t.val + count x ≤ 2^64
  endpoint : 1024*i + x.val.length + ahead.val = stop

/-- A proper cut does not collapse the last two children. Full subtrees
    at least as wide as the degree must occupy all degree slots. -/
structure Wide (d : Domain) (a : Forest) (i n bytes w : Nat) (vs : List Words) : Prop where
  cut : Cut d a i n vs
  bound : vs.length ≤ w
  proper : 2 ≤ n → 2 ≤ vs.length
  full : bytes = 1024*n → Full n → w ≤ n → vs.length = w

/-- `w` is this instance's SIMD degree. Optional accelerators may decline.
    Successful subtree shortcuts owe an ordered cut of at least two values
    (the count range asserted by Rust alone is insufficient). Full width
    is required only at power-of-two byte lengths. The children shortcut
    owes the *unrooted* reference split, never the final hash. -/
structure Batches {K : Type} (ops : tree.Kernels K) (k : K) (w : Usize) (d : Domain) (stop : Nat) : Prop where
  chunks : ∀ (x : Input) (t : U64) (out : Row), 0 < x.val.length → count x ≤ w.val →
    t.val + count x ≤ 2^64 → count x ≤ out.val.length → Flat out →
    ∃ n buf, ops.chunks k x t out = ok (n,buf) ∧ n.val = count x ∧ Filled out buf (singles d x t.val)
  parents : ∀ (xs : List Words) (src out : Row), src.val = xs.map pack →
    2 ≤ xs.length → xs.length ≤ 2*w.val → (xs.length+1)/2 ≤ out.val.length → Flat out →
    ∃ n buf, ops.parents k src out = ok (n,buf) ∧ n.val = (xs.length+1)/2 ∧ Filled out buf (layer d xs)
  subtree : ∀ (x : Input) (ahead : Usize) (t : U64) (out : Row) (a : Forest) (i : Nat),
    View d a i x t → Room x ahead t i stop → w.val < count x → w.val ≤ out.val.length →
    (∃ buf, ops.subtree k x ahead t out = ok (none,buf) ∧ buf.val.length = out.val.length) ∨
      ∃ m buf vs, ops.subtree k x ahead t out = ok (some m,buf) ∧ Filled out buf vs ∧
        Cut d a i (count x) vs ∧ m.val = vs.length ∧ 2 ≤ m.val ∧ m.val ≤ w.val ∧
        (x.val.length.isPowerOfTwo → m = w)
  children : ∀ (x : Input) (ahead : Usize) (t : U64) (a : Forest) (i : Nat),
    View d a i x t → Room x ahead t i stop → 2 ≤ count x →
    ops.children k x ahead t = ok none ∨ ops.children k x ahead t = ok (some (answer d a i (count x)))

/-- The fifth operation is needed only at the root, on a one-chunk
    message. Multi-chunk callers incur no scalar chunk-root premise. -/
structure Rows {K : Type} (ops : tree.Kernels K) (k : K) (w : Usize) (d : Domain) (stop : Nat) : Prop
    extends Batches ops k w d stop where
  chunk_root : ∀ x : Input, x.val.length = stop → x.val.length ≤ 1024 →
    ops.chunk_root k x = ok (digest (chunk d x 0 0))

/-- Degree and parent root require no multi-block compressor. -/
structure Laws {K : Type} (ops : tree.Kernels K) (k : K) (w : Usize) (d : Domain) (stop : Nat) : Prop
    extends Rows ops k w d stop where
  degree : ops.degree k = ok w
  valid : Degree w.val
  parent_root : ∀ x y : Words,
    ops.parent_root k (pairBytes x y) = ok (digest (parentNode d.key d.mode x y))

variable {d : Domain} {a : Forest} {w i n : Nat} {xs ys : List Words}

theorem Degree.fits_left (g : Degree w) (h : w < n) : w ≤ leftCount n := by
  have := g.lo
  obtain ⟨k,e⟩ := g.power
  rw [e,leftCount,Nat.pow_le_pow_iff_right (by decide : 1 < 2),Nat.le_log2 (by omega)]
  omega

theorem halves (f : Full n) (h : 2 ≤ n) : n - leftCount n = leftCount n := by
  obtain ⟨k,rfl⟩ := f
  cases k with
  | zero => simp at h
  | succ k => rw [full_splits_in_half,Nat.pow_succ]; omega

/-- The design reason for the Rust equality check `ln == degree`.
    Concatenation cannot leave a gap at the start of the second row. -/
theorem Wide.join {u v len : Nat} (g : Degree w) (h : w < n) (whole : u = 1024*leftCount n)
    (total : u+v = len) (l : Wide d a i (leftCount n) u w xs)
    (r : Wide d a (i+leftCount n) (n-leftCount n) v w ys) :
    Wide d a i n len w (layer d (xs ++ ys)) := by
  have gl := g.lo
  have lw := g.fits_left h
  have size := l.full whole (left_power_of_two n) lw
  have upper := r.bound
  have pos := r.cut.sizes
  have c := Cut.fork (by omega : 2 ≤ n) l.cut r.cut (by rw [size]; exact g.power) (by omega)
  refine ⟨c.reduce,?_,?_,?_⟩
  · rw [layer_size,List.length_append]; omega
  · intro; rw [layer_size,List.length_append]; omega
  · intro all f _
    have eq := halves f (by omega)
    have rs := r.full (by omega) (by rw [eq]; exact left_power_of_two n) (by omega)
    rw [layer_size,List.length_append]; omega
end Walk
