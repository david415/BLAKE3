import Walk.Children

/-! The actual root-children calls, all scratch tiers and the generic hash. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Walk
variable {K : Type} {ops : tree.Kernels K} {k : K} {w : Usize} {d : Domain} {stop : Nat}

private theorem tier (laws : Laws ops k w d stop) (x : Input) (ahead : Usize) (t : U64)
    (a : Forest) (i : Nat) (view : View d a i x t) (room : Room x ahead t i stop) (h : 2 ≤ count x)
    (n m : Usize) (fits : min w.val (count x) ≤ n.val) (half : n.val = 2*m.val) (bound : n.val ≤ 256) :
    tree.root_children_with n m ops k x ahead t = ok (answer d a i (count x)) := by
  obtain ⟨buf,row,run⟩ := children laws x ahead t (zeroes n).to_slice (zeroes m).to_slice
    a i view room h (by rw [Std.Array.val_to_slice,(zeroes n).property]; exact fits)
    (by rw [Std.Array.val_to_slice,(zeroes m).property]; omega)
    (Flat.small (by rw [Std.Array.val_to_slice,(zeroes n).property]; exact bound))
    (Flat.small (by rw [Std.Array.val_to_slice,(zeroes m).property]; omega))
  unfold zeroes at run
  simp only [tree.root_children_with,Std.lift,Std.Array.to_slice_mut,bind_ok,uncurry_apply_pair,run]

-- Only release lifts the two wrapping multiplications at this call site.
private theorem tierLimit {n z : Usize}
    (h : n * CHUNK_LEN = ok z ∧ Usize.wrapping_mul n CHUNK_LEN = z) :
    n * CHUNK_LEN = ok z ∧ Std.lift (Usize.wrapping_mul n CHUNK_LEN) = ok z :=
  ⟨h.1,by rw [h.2]; rfl⟩

/-- The two children are the reference tree's unrooted CVs, in order.
    The left child always covers leftCount chunks, even at powers of two. -/
theorem root_children (laws : Laws ops k w d stop) (x : Input) (ahead : Usize) (t : U64)
    (a : Forest) (i : Nat) (view : View d a i x t) (room : Room x ahead t i stop) (h : 2 ≤ count x) :
    tree.root_children ops k x ahead t = ok (answer d a i (count x)) := by
  rcases laws.children x ahead t a i view room h with skip|fast
  · obtain ⟨tiny,mt,vt⟩ := limit tree.TINY (by rw [tree.TINY,lit]; decide)
    obtain ⟨small,ms,vs⟩ := limit tree.SMALL (by rw [tree.SMALL,lit]; decide)
    have len : x.len.val = x.val.length := by simp
    rw [tree.TINY,lit] at vt
    rw [tree.SMALL,lit] at vs
    simp only [tree.root_children,skip,bind_ok,tierLimit mt,tierLimit ms]
    split
    · rename_i c
      have := (UScalar.le_equiv ..).mp c
      apply tier laws x ahead t a i view room h _ _ _ (by rfl) (by rw [lit]; decide)
      rw [lit]; unfold count; omega
    · split
      · rename_i c
        have := (UScalar.le_equiv ..).mp c
        apply tier laws x ahead t a i view room h _ _ _ (by rfl) (by rw [lit]; decide)
        rw [lit]; unfold count; omega
      · apply tier laws x ahead t a i view room h _ _ _ (by rfl) (by have := maxDegree_le; scalar_tac)
        exact Nat.le_trans (Nat.min_le_left _ _) laws.valid.hi
  · simp only [tree.root_children,fast,bind_ok]

theorem leaf (d : Domain) (x : Input) (j : Nat) (hj : j < count x) :
    node d (chunks d x 0) j 1 = chunk d x 0 j := by
  have eq := (full d x 0#u64).same j hj
  rw [lit,Nat.zero_add] at eq
  rw [node,Blake3.tree.go,dite_eq_left (by decide)]
  exact eq

/-- Every input, including the empty input. No whole-message hypothesis
    for multi-chunk messages. This is about the generic Rust tree algorithm,
    *not* yet the implementation of its kernel interface. -/
theorem hash (x : Input) (laws : Laws ops k w d x.val.length) :
    ∃ out, tree.hash ops k x = ok out ∧
      out.val.map byte = (Blake3.blake3 d.key d.mode (bytes x.val) 32).data.toList := by
  refine ⟨digest (node d (chunks d x 0) 0 (count x)),?_,?_⟩
  · have len : x.len.val = x.val.length := by simp
    by_cases h : x.len ≤ CHUNK_LEN
    · have short : x.val.length ≤ 1024 := by
        have := (UScalar.le_equiv ..).mp h; rwa [len,CHUNK_LEN,lit] at this
      rw [show count x = 1 by unfold count; omega,leaf d x 0 (count_pos x)]
      simp only [tree.hash,h,↓reduceIte,laws.chunk_root x rfl short]
    · have many : 2 ≤ count x := by
        have := mt (UScalar.le_equiv ..).mpr h
        rw [len,CHUNK_LEN,lit] at this; unfold count; omega
      have space : Room x 0#usize 0#u64 0 x.val.length := by
        constructor
        · rw [lit,Nat.add_zero,← len]; exact x.len.hBounds
        · rw [lit]; have := size64 x.len; unfold count; omega
        · simp
      have c := root_children laws x 0#usize 0#u64 _ 0 (full d x _) space many
      rw [lit] at c
      rw [forkNode _ _ _ _ many]
      simp only [tree.hash,h,↓reduceIte,tree.hash_tree,c,bind_ok,answer,laws.parent_root]
  · rw [at_root,digest_spec]
end Walk
