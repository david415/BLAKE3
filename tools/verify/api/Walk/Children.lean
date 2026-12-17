import Walk.Wide

/-! The in-place copy between successive pairwise reductions and the two
    final reads. We use a decreasing *actual* row length, never fuel. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api Checked
namespace Walk

private theorem overwrite (buf : Row) (n : Usize) (h : n.val ≤ buf.val.length) :
    ∃ (part : Row) (back : Row → Row),
      core.slice.index.Slice.index_mut RangeTo buf ⟨n⟩ = ok (part,back) ∧
      part.val.length = n.val ∧ ∀ s : Row, s.val.length = n.val →
        (back s).val.length = buf.val.length ∧ (back s).val.take n.val = s.val := by
  obtain ⟨⟨part,back⟩,run,_,l,post⟩ := succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨n⟩ buf h)
  refine ⟨part,back,run,l,?_⟩
  intro s ls
  rw [post]
  refine ⟨by simp,?_⟩
  rw [List.setSlice!,List.take_zero,List.nil_append,Nat.sub_zero,ls,Nat.min_eq_left h,
    List.take_of_length_le ls.le,List.take_left' ls]

variable {K : Type} {ops : tree.Kernels K} {k : K} {w : Usize} {d : Domain} {stop : Nat}

private theorem advanceLayer (laws : Laws ops k w d stop) (cvs next : Row) (n : Usize) (vs : List Words)
    (more : 2 < n.val) (lim : n.val ≤ w.val) (nv : n.val = vs.length)
    (fits : n.val ≤ cvs.val.length) (values : cvs.val.take n.val = vs.map pack)
    (cap : (n.val+1)/2 ≤ next.val.length) (flat : Flat next) :
    ∃ m buf row, tree.children_loop.body ops k cvs next n = ok (cont (buf,row,m)) ∧
      m.val = (n.val+1)/2 ∧ buf.val.length = cvs.val.length ∧ row.val.length = next.val.length ∧
      buf.val.take m.val = (layer d vs).map pack := by
  have test : n > 2#usize := (UScalar.lt_equiv ..).mpr (by rw [lit]; exact more)
  obtain ⟨src,read,sv,_⟩ := takeRow cvs n fits
  obtain ⟨m,row,run,mv,post⟩ := laws.parents vs src next (sv.trans values) (by omega) (by omega) (by omega) flat
  have eq : m.val = (layer d vs).length := mv.trans (layer_size d vs).symm
  obtain ⟨dst,back,borrow,len,write⟩ := overwrite cvs m (by omega)
  obtain ⟨s,get,ls,ss⟩ := takeRow row m (eq ▸ post.fits)
  have same : dst.len = s.len := UScalar.eq_of_val_eq (by simp [len,ss])
  have cp : core.slice.Slice.copy_from_slice (Std.Array.Insts.CoreMarkerCopy 32#usize
      core.marker.CopyU8) dst s = ok s := by
    simp only [core.slice.Slice.copy_from_slice,same,↓reduceIte]
  refine ⟨m,back s,row,?_,by omega,(write s ss).1,post.extent,?_⟩
  · simp only [tree.children_loop.body,test,↓reduceIte,read,run,borrow,get,cp,bind_ok,uncurry_apply_pair]
  · rw [(write s ss).2,ls,eq,post.values]

theorem finish (laws : Laws ops k w d stop) (a : Forest) (i size : Nat)
    (cvs next : Row) (n : Usize) (vs : List Words) (cut : Cut d a i size vs)
    (two : 2 ≤ n.val) (lim : n.val ≤ w.val) (nv : n.val = vs.length)
    (fits : n.val ≤ cvs.val.length) (values : cvs.val.take n.val = vs.map pack)
    (cap : (n.val+1)/2 ≤ next.val.length) (flat : Flat next) :
    ∃ buf row, tree.children_loop ops k cvs next n = ok (buf,row) ∧
      buf.val.take 2 = (pair d a i size).map pack := by
  by_cases more : 2 < n.val
  · obtain ⟨m,buf,row,step,mv,l,r,pref⟩ := advanceLayer laws cvs next n vs more lim nv fits values cap flat
    obtain ⟨result,final,run,post⟩ := finish laws a i size buf row m (layer d vs) cut.reduce
      (by omega) (by omega) (by rw [layer_size]; omega) (by omega) pref (by omega) (flat.same (by omega))
    refine ⟨result,final,?_,post⟩
    unfold tree.children_loop
    rw [loop.eq_1]; simp only [step,bind_ok]; exact run
  · have test : ¬ n > 2#usize := mt (UScalar.lt_equiv ..).mp (by rw [lit]; exact more)
    refine ⟨cvs,next,?_,?_⟩
    · unfold tree.children_loop
      rw [loop.eq_1]; simp only [tree.children_loop.body,test,↓reduceIte,bind_ok]
    · rw [← cut.two (by omega),← values, show n.val = 2 by omega]
termination_by n.val
decreasing_by omega

private theorem readPair (cvs : Row) (x y : Digest) (h : cvs.val.take 2 = [x,y]) :
    Slice.index_usize cvs 0#usize = ok x ∧ Slice.index_usize cvs 1#usize = ok y := by
  have e0 := congrArg (fun l : List Digest => l[0]?) h
  have e1 := congrArg (fun l : List Digest => l[1]?) h
  simp at e0 e1
  simp [Slice.index_usize,e0,e1]

/-- Separate the final reads from the CV formula. Reordering the pair
    should fail on abstract bytes, without unfolding compression. -/
private theorem readResult {x : Input} {ahead : Usize} {t : U64} {cvs next cvs1 buf row : Row}
    {n : Usize} {l r : Digest} (run : tree.wide ops k x ahead t cvs = ok (n,cvs1))
    (loop : tree.children_loop ops k cvs1 next n = ok (buf,row)) (h : buf.val.take 2 = [l,r]) :
    tree.children ops k x ahead t cvs next = ok (Std.Array.make 2#usize [l,r],buf,row) := by
  obtain ⟨first,second⟩ := readPair buf l r h
  simp only [tree.children,run,loop,first,second,bind_ok,uncurry_apply_pair]

theorem children (laws : Laws ops k w d stop) (x : Input) (ahead : Usize) (t : U64) (cvs next : Row)
    (a : Forest) (i : Nat) (view : View d a i x t) (room : Room x ahead t i stop)
    (h : 2 ≤ count x) (cap : min w.val (count x) ≤ cvs.val.length)
    (half : (min w.val (count x)+1)/2 ≤ next.val.length) (flatCvs : Flat cvs) (flatNext : Flat next) :
    ∃ buf row, tree.children ops k x ahead t cvs next = ok (answer d a i (count x),buf,row) := by
  have pos : 0 < x.val.length := by unfold count at h; omega
  obtain ⟨n,cvs1,vs,walk,len,fill,cut⟩ := wide laws x ahead t cvs a i view room pos cap flatCvs
  have bounds := cut.cut.sizes
  have lim := cut.bound
  obtain ⟨buf,row,condense,post⟩ := finish laws a i (count x) cvs1 next n vs cut.cut
    (by rw [len]; exact cut.proper h) (by omega) len (by rw [len]; exact fill.fits)
    (by rw [len]; exact fill.values) (by omega) flatNext
  unfold pair at post
  rw [List.map_cons,List.map_cons,List.map_nil] at post
  exact ⟨buf,row,readResult walk condense post⟩
end Walk
