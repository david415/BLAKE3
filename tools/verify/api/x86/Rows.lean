import Single

/-! x86-64 `PlatformKernels::parents`, translated down to the batch worker
    `hash_many_rounded`: the flat views of both rows, the 64-byte pairs,
    the pointer table (`StackVec`), and the odd child copied through. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api Checked OneBlock Walk
namespace Rows

/-- The bytes of a list of fixed-size values, in order. -/
def flat {N : Usize} (bs : List (Std.Array U8 N)) : List U8 := bs.flatMap Std.Array.val

theorem flat_length {N : Usize} (bs : List (Std.Array U8 N)) : (flat bs).length = N.val * bs.length := by
  unfold flat
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.length_append,b.property,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- Values of one size are determined by their bytes, whatever follows. -/
theorem flat_inj {N : Usize} (bs cs : List (Std.Array U8 N)) (t u : List U8)
    (h : flat bs ++ t = flat cs ++ u) (l : bs.length = cs.length) : bs = cs ∧ t = u := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl,h⟩
    | cons c cs => cases l
  | cons b bs ih =>
    cases cs with
    | nil => cases l
    | cons c cs =>
      simp only [flat,List.flatMap_cons,List.append_assoc] at h
      obtain ⟨hd,tl⟩ := List.append_inj h (by rw [b.property,c.property])
      obtain ⟨rest,last⟩ := ih cs tl (by simpa using l)
      have same : b = c := by apply Std.Array.ext; exact hd
      exact ⟨by rw [same,rest],last⟩

theorem flat_drop {N : Usize} (bs : List (Std.Array U8 N)) (m : Nat) :
    (flat bs).drop (N.val * m) = flat (bs.drop m) := by
  induction m generalizing bs with
  | zero => simp
  | succ m ih =>
    cases bs with
    | nil => simp [flat]
    | cons b bs =>
      have step := ih bs
      simp only [flat,List.flatMap_cons,List.drop_succ_cons] at step ⊢
      rw [Nat.mul_succ,Nat.add_comm,← List.drop_drop,List.drop_left' b.property,step]

private theorem collect {N : Usize} (x : List U8) (n : Nat) (f : Fin n → Std.Array U8 N)
    (each : ∀ i, (f i).val = (x.drop (i.val * N.val)).take N.val) :
    flat (List.ofFn f) = x.take (n * N.val) := by
  unfold flat
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ih _ (fun i => each i.castSucc),each,Nat.succ_mul,List.take_add]
    rfl

/-- Cutting bytes into values of one size loses nothing and keeps the order. -/
theorem regroup {N : Usize} (x : Slice U8) :
    flat (Chunks.full N x).val ++ (Chunks.tail N x).val = x.val ∧
      (Chunks.full N x).val.length = x.val.length / N.val := by
  simp only [Chunks.full,Chunks.tail,Slice.from_val,List.length_ofFn]
  refine ⟨?_,trivial⟩
  rw [collect x.val _ _ (fun i => by rw [Chunks.item,Std.Array.from_val]),List.take_append_drop]

private theorem prefix_step {α : Type} (l : List α) (k : Nat) (v : α) (h : k < l.length) :
    (l.set k v).take (k+1) = l.take k ++ [v] := by
  rw [List.take_add_one,List.take_set_of_le (Nat.le_refl k)]
  simp [h]

/-- Writing `T` at the front of the tail `R` of `A ++ R`, through both loans. -/
private theorem patch {α : Type} (A R T : List α) (h : T.length ≤ R.length) :
    (A ++ R).setSlice! A.length (R.setSlice! 0 T) = A ++ T ++ R.drop T.length := by
  have inner : R.setSlice! 0 T = T ++ R.drop T.length := by
    simp [List.setSlice!,Nat.min_eq_left h]
  have size : (T ++ R.drop T.length).length = R.length := by
    rw [List.length_append,List.length_drop]; omega
  rw [inner]
  simp [List.setSlice!,size]

/-- The two forms an addition takes: checked in `dev`, a lifted wrapping sum in `release`. -/
private theorem lifted {x y z : Usize} (h : x + y = ok z ∧ Usize.wrapping_add x y = z) :
    x + y = ok z ∧ Std.lift (Usize.wrapping_add x y) = ok z := ⟨h.1,by rw [h.2]; rfl⟩

/-- One pass of the fill loop: the next block is written at the next slot. -/
private theorem push (s : Slice Block) (k : Nat) (h : k < s.val.length) (cap : s.val.length ≤ 32)
    (a : Std.Array (Option Block) 32#usize) (i : Usize) (hi : i.val = k)
    (ha : a.val.take k = (s.val.take k).map some) :
    ∃ a' i', compress_parents_parallel_loop.body ⟨s,k⟩ a i = ok (cont (⟨s,k+1⟩,a',i')) ∧
      i'.val = k+1 ∧ a'.val.take (k+1) = (s.val.take (k+1)).map some := by
  have h0 : k < s.len.val := by simpa using h
  have room : i.val < a.val.length := by rw [a.property,lit]; omega
  obtain ⟨⟨mu,back⟩,get,_,bk⟩ := succeeds (Std.Array.index_mut_usize_spec a i room)
  obtain ⟨j,add,jv⟩ := plus i 1#usize (small (by rw [lit]; omega))
  have add := lifted add
  change back = a.set i at bk
  subst bk
  refine ⟨a.set i (some s[k]),j,?_,by rw [jv,hi,lit],?_⟩
  · simp only [compress_parents_parallel_loop.body,core.slice.iter.IteratorSliceIter.next,h0,↓reduceDIte,
      bind_ok,stack_vec.StackVec.push,core.mem.maybe_uninit.MaybeUninit.write,get,add,uncurry_apply_pair]
  · rw [Std.Array.set_val_eq,hi,prefix_step _ _ _ (hi ▸ room),ha,List.take_add_one,List.map_append]
    simp [List.getElem?_eq_getElem h]
    rfl

private theorem stop (s : Slice Block) (a : Std.Array (Option Block) 32#usize) (i : Usize) :
    compress_parents_parallel_loop.body ⟨s,s.val.length⟩ a i = ok (done (a,i)) := by
  have h0 : ¬ s.val.length < s.len.val := by simp
  simp only [compress_parents_parallel_loop.body,core.slice.iter.IteratorSliceIter.next,h0,↓reduceDIte,bind_ok]
  rfl

/-- The loop writes every block of `s`, in order, and counts them. -/
private theorem fill (s : Slice Block) (cap : s.val.length ≤ 32) (rem k : Nat) (hk : k + rem = s.val.length)
    (a : Std.Array (Option Block) 32#usize) (i : Usize) (hi : i.val = k)
    (ha : a.val.take k = (s.val.take k).map some) :
    ∃ a' i', compress_parents_parallel_loop ⟨s,k⟩ a i = ok (a',i') ∧ i'.val = s.val.length ∧
      a'.val.take s.val.length = s.val.map some := by
  induction rem generalizing k a i with
  | zero =>
    have e : k = s.val.length := by omega
    rw [e] at ha ⊢
    refine ⟨a,i,?_,hi.trans e,by simpa using ha⟩
    unfold compress_parents_parallel_loop
    rw [loop.eq_1]; simp only [stop,bind_ok]
  | succ rem ih =>
    obtain ⟨a1,i1,step,iv,av⟩ := push s k (by omega) cap a i hi ha
    obtain ⟨a2,i2,run,post⟩ := ih (k+1) (by omega) a1 i1 iv av
    refine ⟨a2,i2,?_,post⟩
    unfold compress_parents_parallel_loop
    rw [loop.eq_1]; simp only [step,bind_ok]; exact run

/-- Reading the table back gives the blocks pushed: the model of
    `StackVec::as_slice` accepts exactly a written prefix. -/
private theorem view (s : Slice Block) (a : Std.Array (Option Block) 32#usize) (i : Usize)
    (hi : i.val = s.val.length) (ha : a.val.take s.val.length = s.val.map some)
    (inst : core.marker.Copy Block) :
    stack_vec.StackVec.Insts.CoreOpsDerefDerefSlice.deref inst ⟨a,i⟩ = ok s := by
  have all : (a.val.take s.val.length).filterMap id = s.val := by
    rw [ha,List.filterMap_map]; simp
  simp only [stack_vec.StackVec.Insts.CoreOpsDerefDerefSlice.deref,stack_vec.StackVec.as_slice,hi,all,↓reduceDIte]
  apply congrArg ok; apply Slice.ext; rw [Slice.from_val]

/-- The pairs of a row of values, each as the 64-byte input of its parent. -/
def pairs : List Words → List Block
  | x::y::vs => Top.joined (pack x) (pack y) :: pairs vs
  | _ => []

/-- The bytes of an odd last value. -/
def odd : List Words → List U8
  | _::_::vs => odd vs
  | [x] => (pack x).val
  | [] => []

theorem pairs_length (xs : List Words) : (pairs xs).length = xs.length / 2 := by
  induction xs using pairs.induct with
  | case1 x y vs ih => simp only [pairs,List.length_cons,ih]; omega
  | case2 xs h =>
    match xs with
    | [] => rfl
    | [x] => simp [pairs]
    | x::y::vs => exact absurd rfl (h x y vs)

theorem odd_length (xs : List Words) : (odd xs).length = 32 * (xs.length % 2) := by
  induction xs using pairs.induct with
  | case1 x y vs ih => simp only [odd,ih,List.length_cons]; omega
  | case2 xs h =>
    match xs with
    | [] => rfl
    | [x] => simp only [odd,(pack x).property,List.length_cons,List.length_nil]; rfl
    | x::y::vs => exact absurd rfl (h x y vs)

/-- A row's bytes are its pairs' bytes, then an odd last value's. -/
theorem split (xs : List Words) : flat (xs.map pack) = flat (pairs xs) ++ odd xs := by
  induction xs using pairs.induct with
  | case1 x y vs ih =>
    simp only [flat,List.map_cons,List.flatMap_cons,pairs,odd,Top.joined,Std.Array.from_val,
      List.append_assoc] at ih ⊢
    rw [ih]
  | case2 xs h =>
    match xs with
    | [] => rfl
    | [x] => simp [flat,pairs,odd]
    | x::y::vs => exact absurd rfl (h x y vs)

/-- What one compression of a pair returns, as a value of the next layer. -/
def above (cv : CV) (f : U8) (b : Block) : Digest := pack (words (compressed cv b 0#u64 64 f.val))

private theorem parentFlags (f : U8) : (f ||| 4#u8).val.toUInt32 = (f.val.toUInt32 ||| Blake3.PARENT) := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [h,UScalar.val_or,UInt32.toNat_or,h]; rfl

/-- The pairs' compressions and an odd last value are the next layer. -/
theorem next (cv : CV) (f : U8) (xs : List Words) :
    flat ((pairs xs).map (above cv (f ||| 4#u8))) ++ odd xs =
      flat ((layer ⟨words cv,f.val.toUInt32⟩ xs).map pack) := by
  induction xs using pairs.induct with
  | case1 x y vs ih =>
    have one : above cv (f ||| 4#u8) (Top.joined (pack x) (pack y)) =
        pack (Blake3.parentNode (words cv) f.val.toUInt32 x y).cv := by
      rw [above,compressed,words_rust,Top.blockWords,parentFlags]; rfl
    simp only [flat,pairs,odd,layer,List.map_cons,List.flatMap_cons,one,List.append_assoc] at ih ⊢
    rw [ih]
  | case2 xs h =>
    match xs with
    | [] => rfl
    | [x] => simp [flat,pairs,odd,layer]
    | x::y::vs => exact absurd rfl (h x y vs)

variable [pending : Pending]

/-- The worker on whole 64-byte inputs with one fixed counter and no start
    or end flags: one compression each, written in order at the front of
    `out`. The rest of `out` is unchanged. Nothing is said about other
    block sizes, counters or flags. -/
def Blocks (b : Pending) : Prop :=
  ∀ (p : platform.Platform) (xs : Slice Block) (cv : CV) (f : U8) (out : Slice U8),
    xs.val.length ≤ 32 → 32 * xs.val.length ≤ out.val.length →
    ∃ buf, b.many p xs cv 0#u64 IncrementCounter.No f 0#u8 0#u8 out = ok buf ∧
      buf.val = flat (xs.val.map (above cv f)) ++ out.val.drop (32 * xs.val.length)

omit pending in
private theorem inRange (n : Usize) (lo : 2 ≤ n.val) (hi : n.val ≤ 64) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize ⟨2#usize,64#usize,false⟩ n = ok true := by
  simp [core.ops.range.RangeInclusive.contains,liftFun2,core.cmp.impls.PartialOrdUsize.le,lo,hi]

/-- The translated `compress_parents_parallel` on the flat views. -/
private theorem flatParents (law : Blocks pending) (cv : CV) (f : U8) (p : platform.Platform)
    (xs : List Words) (F O : Slice U8) (fv : F.val = flat (xs.map pack)) (two : 2 ≤ xs.length)
    (most : xs.length ≤ 64) (room : 32 * ((xs.length+1)/2) ≤ O.val.length) :
    ∃ n buf, compress_parents_parallel F cv f p O = ok (n,buf) ∧ n.val = (xs.length+1)/2 ∧
      buf.val = flat ((layer ⟨words cv,f.val.toUInt32⟩ xs).map pack) ++
        O.val.drop (32 * ((xs.length+1)/2)) := by
  have fl : F.val.length = 32 * xs.length := by rw [fv,flat_length,List.length_map]; rfl
  obtain ⟨cover,count⟩ := regroup (N := 64#usize) F
  rw [lit] at count
  obtain ⟨blocks,tail⟩ := flat_inj _ _ _ _ (cover.trans (fv.trans (split xs)))
    (by rw [count,pairs_length,fl]; omega)
  have few : (Chunks.full 64#usize F).val.length ≤ 32 := by rw [blocks,pairs_length]; omega
  obtain ⟨a,i,loop,iv,av⟩ := fill (Chunks.full 64#usize F) few _ 0 (Nat.zero_add _)
    (Std.Array.repeat 32#usize none) 0#usize rfl rfl
  have read := view (Chunks.full 64#usize F) a i iv av (Shared0T.Insts.CoreMarkerCopy (Std.Array U8 64#usize))
  obtain ⟨buf,run,bv⟩ := law p (Chunks.full 64#usize F) cv (f ||| 4#u8) O few
    (by rw [blocks,pairs_length]; omega)
  have fLen : F.len.val = 32 * xs.length := fl
  obtain ⟨r,rem,rv⟩ := succeeds (UScalar.rem_spec (x := F.len) (y := 32#usize) (by rw [lit]; decide))
  have r0 : r = 0#usize := UScalar.eq_of_val_eq (by rw [rv,fLen,lit,lit]; omega)
  obtain ⟨q,div,qv⟩ := UScalar.div_spec (x := F.len) (y := 32#usize) (by rw [lit]; decide)
  have qn : q.val = xs.length := by rw [qv,fLen,lit]; omega
  obtain ⟨z,mulRun,zv⟩ := succeeds (UScalar.mul_spec (x := 2#usize) (y := platform.MAX_SIMD_DEGREE) (by
    rw [platform.MAX_SIMD_DEGREE,lit,lit,UScalar.max]; have := small (show 2*32 < 2^32 by omega); omega))
  have z64 : z = 64#usize := UScalar.eq_of_val_eq (by rw [zv,platform.MAX_SIMD_DEGREE,lit,lit,lit])
  subst z64
  have dbl : 2#usize * platform.MAX_SIMD_DEGREE = ok 64#usize ∧
      Usize.wrapping_mul 2#usize platform.MAX_SIMD_DEGREE = 64#usize := ⟨mulRun,by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_mul_val_eq,← zv,UScalar.size,Nat.mod_eq_of_lt (64#usize).hBounds]⟩
  have cut : core.slice.Slice.as_chunks 64#usize F = ok (Chunks.full 64#usize F,Chunks.tail 64#usize F) := by
    rw [core.slice.Slice.as_chunks,ite_eq_right (by rw [lit]; decide)]
  simp only [compress_parents_parallel,show OUT_LEN = 32#usize by rw [OUT_LEN],rem,r0,↓reduceIte,div,dbl,
    bind_ok,Std.lift,core.ops.range.RangeInclusive.new,inRange q (by omega) (by omega),massert,cut,
    show PARENT = ok 4#u8 by rw [PARENT]; rfl,stack_vec.StackVec.new,
    core.mem.maybe_uninit.MaybeUninit.uninit,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,loop,read,run,
    core.slice.Slice.is_empty,uncurry_apply_pair]
  have rows : (Chunks.full 64#usize F).len.val = xs.length / 2 := by
    change (Chunks.full 64#usize F).val.length = _; rw [blocks,pairs_length]
  have value := next cv f xs
  rw [← blocks,← tail] at value
  by_cases par : xs.length % 2 = 0
  · have empty : (Chunks.tail 64#usize F).length = 0 := by
      rw [Slice.length,tail,odd_length,par]
    have none : (Chunks.tail 64#usize F).val = [] := List.eq_nil_of_length_eq_zero empty
    rw [none,List.append_nil] at value
    simp only [empty,decide_true,↓reduceIte]
    refine ⟨_,_,rfl,by omega,?_⟩
    rw [bv,value,blocks,pairs_length,show 32 * (xs.length / 2) = 32 * ((xs.length+1)/2) by omega]
  · have t32 : (Chunks.tail 64#usize F).val.length = 32 := by rw [tail,odd_length]; omega
    have e32 : (32#usize).val = 32 := by rw [lit]
    have nonempty : ¬ (Chunks.tail 64#usize F).length = 0 := by rw [Slice.length,t32]; decide
    have front : (flat (List.map (above cv (f ||| 4#u8)) (Chunks.full 64#usize F).val)).length =
        32 * (xs.length / 2) := by
      rw [flat_length,List.length_map,blocks,pairs_length]; rfl
    have rest : (O.val.drop (32 * (Chunks.full 64#usize F).val.length)).length =
        O.val.length - 32 * (xs.length / 2) := by
      rw [List.length_drop,blocks,pairs_length]
    obtain ⟨z5,mul5,v5⟩ := succeeds (UScalar.mul_spec (x := (Chunks.full 64#usize F).len) (y := 32#usize) (by
      rw [rows,lit,UScalar.max]; have := small (show xs.length / 2 * 32 < 2^32 by omega); omega))
    have z5v : z5.val = 32 * (xs.length / 2) := by rw [v5,rows,lit]; omega
    have mul5 : (Chunks.full 64#usize F).len * 32#usize = ok z5 ∧
        Usize.wrapping_mul (Chunks.full 64#usize F).len 32#usize = z5 := ⟨mul5,by
      apply UScalar.eq_of_val_eq
      rw [Usize.wrapping_mul_val_eq,← v5,UScalar.size,Nat.mod_eq_of_lt z5.hBounds]⟩
    obtain ⟨⟨s1,back1⟩,get1,s1v,_,put1⟩ := succeeds
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨z5⟩ buf (by
        change z5.val ≤ buf.val.length
        rw [bv,List.length_append,front,rest,z5v]; omega))
    change s1.val = buf.val.drop z5.val at s1v
    change ∀ s', (back1 s').val = buf.val.setSlice! z5.val s'.val at put1
    have get1 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) buf ⟨z5⟩ =
        ok (s1,back1) := get1
    have s1r : s1.val = O.val.drop (32 * (Chunks.full 64#usize F).val.length) := by
      rw [s1v,bv,z5v,← front,List.drop_left]
    obtain ⟨⟨s2,back2⟩,get2,_,s2l,put2⟩ := succeeds
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨32#usize⟩ s1 (by
        change (32#usize).val ≤ s1.val.length
        rw [s1r,rest,e32]; omega))
    change s2.val.length = (32#usize).val at s2l
    have get2 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s1
        ⟨32#usize⟩ = ok (s2,back2) := get2
    have cp : core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 (Chunks.tail 64#usize F) =
        ok (Chunks.tail 64#usize F) := by
      have same : s2.len = (Chunks.tail 64#usize F).len := UScalar.eq_of_val_eq (by
        change s2.val.length = (Chunks.tail 64#usize F).val.length
        rw [t32,s2l,e32])
      simp only [core.slice.Slice.copy_from_slice,same,↓reduceIte]
    obtain ⟨n1,add1,n1v⟩ := plus (Chunks.full 64#usize F).len 1#usize (small (by rw [rows,lit]; omega))
    simp only [nonempty,decide_false,Bool.false_eq_true,↓reduceIte,mul5,bind_ok,get1,get2,cp,add1,
      uncurry_apply_pair]
    refine ⟨_,_,rfl,by rw [n1v,rows,lit]; omega,?_⟩
    rw [put1,put2,s1r,bv,z5v,← front,patch _ _ _ (by rw [rest,t32]; omega),value,List.drop_drop,t32,
      blocks,pairs_length,show 32 * (xs.length / 2) + 32 = 32 * ((xs.length+1)/2) by omega]

theorem parents (law : Blocks pending) (k : tree.PlatformKernels) (xs : List Words) (src out : Row)
    (sv : src.val = xs.map pack) (two : 2 ≤ xs.length) (most : xs.length ≤ 64)
    (cap : (xs.length+1)/2 ≤ out.val.length) (fit : Flat out) :
    ∃ n buf, tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.parents k src out = ok (n,buf) ∧
      n.val = (xs.length+1)/2 ∧ Filled out buf (layer ⟨words k.key,k.flags.val.toUInt32⟩ xs) := by
  have srcLen : (flat src.val).length = 32 * xs.length := by rw [flat_length,sv,List.length_map]; rfl
  have outLen : (flat out.val).length = 32 * out.val.length := by rw [flat_length]; rfl
  have srcFit : (src.val.flatMap Std.Array.val).length ≤ Usize.max := by
    change (flat src.val).length ≤ _; rw [srcLen]; scalar_tac
  have outFit : (out.val.flatMap Std.Array.val).length ≤ Usize.max := by
    change (flat out.val).length ≤ _; rw [outLen]; exact fit
  let d : Domain := ⟨words k.key,k.flags.val.toUInt32⟩
  have rowsOut := layer_size d xs
  obtain ⟨n,buf,run,nv,bufv⟩ := flatParents law k.key k.flags k.platform xs
    (.from (src.val.flatMap Std.Array.val) srcFit) (.from (out.val.flatMap Std.Array.val) outFit)
    (by rw [Slice.from_val,sv]; rfl) two most (by
      rw [Slice.from_val]; change _ ≤ (flat out.val).length; rw [outLen]; omega)
  rw [Slice.from_val] at bufv
  change buf.val = flat ((layer d xs).map pack) ++ (flat out.val).drop (32 * ((xs.length+1)/2)) at bufv
  rw [show 32 * ((xs.length+1)/2) = (32#usize).val * ((xs.length+1)/2) by rw [lit],flat_drop] at bufv
  have whole : buf.val = flat ((layer d xs).map pack ++ out.val.drop ((xs.length+1)/2)) ++ [] := by
    rw [bufv,List.append_nil]; simp [flat]
  have same : buf.val.length = (out.val.flatMap Std.Array.val).length := by
    change _ = (flat out.val).length
    rw [whole,List.append_nil,flat_length,outLen,List.length_append,List.length_map,rowsOut,
      List.length_drop,lit]; omega
  obtain ⟨cover,count⟩ := regroup (N := 32#usize) buf
  obtain ⟨rows,_⟩ := flat_inj _ _ _ _ (cover.trans whole) (by
    rw [count,same]; change (flat out.val).length / _ = _
    rw [outLen,lit,List.length_append,List.length_map,rowsOut,List.length_drop]; omega)
  refine ⟨n,Chunks.full 32#usize buf,?_,nv,?_,?_,?_⟩
  · simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.parents,
      core.slice.SliceArray.as_flattened_mut,core.slice.SliceArray.as_flattened,srcFit,outFit,↓reduceDIte,
      bind_ok,run,uncurry_apply_pair,Slice.from_val,same,show 0 < (32#usize).val by rw [lit]; decide,
      and_self,↓reduceIte]
  · rw [rows,List.length_append,List.length_map,rowsOut,List.length_drop]; omega
  · rw [rows,List.length_append,List.length_map,rowsOut,List.length_drop]; omega
  · rw [rows,← List.length_map (f := pack)]; exact List.take_left' rfl

end Rows
