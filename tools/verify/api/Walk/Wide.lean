import Walk.Steps

/-! Total correctness of the translated recursive Rust walk. -/
open Aeneas Aeneas.Std Result actual_api Checked
namespace Walk
variable {K : Type} {ops : tree.Kernels K} {k : K} {w : Usize} {d : Domain}

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
/-- Write a proper cut of the specified reference interval. A small message
    needs only as many slots as there are chunks, not the full SIMD width. -/
theorem wide {stop : Nat} (laws : Laws ops k w d stop) (x : Input) (ahead : Usize) (t : U64) (out : Row)
    (a : Forest) (i : Nat) (view : View d a i x t) (room : Room x ahead t i stop)
    (pos : 0 < x.val.length) (cap : min w.val (count x) ≤ out.val.length) (flat : Flat out) :
    ∃ n buf vs, tree.wide ops k x ahead t out = ok (n,buf) ∧ n.val = vs.length ∧
      Filled out buf vs ∧ Wide d a i (count x) x.val.length w.val vs := by
  have lo := laws.valid.lo
  have hi := laws.valid.hi
  have h128 : maxDegree.val ≤ 128 := maxDegree_le
  have h2 := twiceMaxDegree_eq
  obtain ⟨size,mul,sz⟩ := limit w hi
  have eq : x.len.val = x.val.length := by simp
  by_cases short : x.len ≤ size
  · have few : count x ≤ w.val := by
      have := (UScalar.le_equiv ..).mp short
      unfold count; omega
    obtain ⟨n,buf,run,nn,fill⟩ := laws.chunks x t out pos few room.numbers (by omega) flat
    refine ⟨n,buf,singles d x t.val,?_,by rw [nn,singles_size],fill,view.leaves,?_,?_,?_⟩
    · rw [tree.wide.eq_1]
      simp only [laws.degree,Std.lift,bind_ok,mul,short,↓reduceIte,run]
    · rw [singles_size]; exact few
    · rw [singles_size]; exact id
    · rw [singles_size]; intro _ _ _; omega
  have many : w.val < count x := by
    have := mt (UScalar.le_equiv ..).mpr short
    unfold count; omega
  have fits : w.val ≤ out.val.length := by omega
  rcases laws.subtree x ahead t out a i view room many fits with
    ⟨scratchOut,skip,extent⟩ | ⟨m,buf,vs,fast,fill,c,mv,two,bound,width⟩
  · obtain ⟨l,cut,prop⟩ := Split.walk x.len (by unfold count at many; omega)
    rw [eq] at prop
    obtain ⟨len,lp,lt,_⟩ := prop
    change l.val = 1024*Blake3.leftCount (count x) at len
    let p := Blake3.leftCount (count x)
    have pc : p < count x := Blake3.leftCount_lt _ (by omega)
    have pd : w.val ≤ p := laws.valid.fits_left many
    obtain ⟨⟨u,v⟩,divide,lu,lv,vu,vv⟩ := succeeds (core.slice.Slice.split_at.spec x l lt.le)
    change u.val.length = l.val at lu
    change v.val.length = x.val.length - l.val at lv
    rw [len] at vu vv
    have tail := room.tail
    have nums := room.numbers
    have stopAt := room.endpoint
    have vlen : v.len.val = v.val.length := by simp
    obtain ⟨before,plusTail,beforeVal⟩ := plus v.len ahead (by omega)
    obtain ⟨q,z,div,plusCounter,zval⟩ := advance t l p len (by omega)
    obtain ⟨uc,vc,leftView,rightView⟩ := view.split u v z (by omega) p rfl vu vv zval
    obtain ⟨s,r,back,loan,ls,lr,close⟩ := scratch w hi
    obtain ⟨ln,lbuf,xs,left,leftN,leftFill,wl⟩ := wide laws u before t s a i leftView
      ⟨by omega,by omega,by omega⟩ (by omega) (by omega) (Flat.small (by omega))
    rw [uc] at wl
    have whole : u.val.length = 1024*p := lu.trans len
    have lengthL := wl.full whole (Blake3.left_power_of_two _) pd
    have degree : ln = w := UScalar.eq_of_val_eq (leftN.trans lengthL)
    subst ln
    obtain ⟨rn,rbuf,ys,right,rightN,rightFill,wr⟩ := wide laws v ahead z r a (i+p) rightView
      ⟨by omega,by omega,by rw [Nat.mul_add]; omega⟩ (by omega) (by omega) (Flat.small (by omega))
    rw [vc] at wr
    have bound := wr.bound
    have nonempty := wr.cut.sizes
    obtain ⟨total,plusCount,totalVal⟩ := plus w rn (small (by omega))
    obtain ⟨input,read,inputVals⟩ := close leftFill rightFill lengthL (show total.val = _ by omega)
    obtain ⟨n,buf,final,resultN,fill⟩ := laws.parents (xs++ys) input scratchOut inputVals
      (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega) (flat.same extent)
    refine ⟨n,buf,layer d (xs++ys),?_,by rw [layer_size,resultN],
      ⟨fill.extent.trans extent,fill.fits,fill.values⟩,Wide.join laws.valid many whole (by omega) wl wr⟩
    rw [tree.wide.eq_1]
    simp only [laws.degree,Std.lift,bind_ok,uncurry_apply_pair,mul,short,↓reduceIte,skip,cut,divide,
      Std.Array.to_slice_mut,plusTail,div,plusCounter]
    unfold zeroes at loan read
    simp only [loan,bind_ok,uncurry_apply_pair,left,↓reduceIte,right,plusCount,read,final]
  · refine ⟨m,buf,vs,?_,mv,fill,c,by omega,by omega,?_⟩
    · rw [shortcut laws.degree laws.valid many fast,ite_eq_left ⟨by omega,bound⟩,
        ite_eq_right (fun h => h.2 (width h.1))]
    · intro complete power _
      obtain ⟨k,hk⟩ := power
      have same := width ⟨10+k,by rw [complete,hk,Nat.pow_add]⟩
      rw [← mv,same]
termination_by x.val.length
decreasing_by all_goals omega
end Walk
