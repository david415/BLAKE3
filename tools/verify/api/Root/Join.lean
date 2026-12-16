import Root.Last
import Root.Parent

/-! Stored values do not establish their own provenance. Here the values
    supplied to Cv::at and LastCv::at are precisely the two unrooted CVs
    of a specified message; the Rust calls, placement and root are checked. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked OneBlock Walk
namespace Top

/-- The view used for the last addition is a nonwrapping one. A valid
    LastCv with first_chunk = 2^level always has this much room. -/
theorem check (left : Cv) (right : LastCv) (len : U64) (l : U32) (i : U64)
    (height : l.val ≤ 53) (level : left.level = ok l) (index : left.index = ok i)
    (fit : right.first_chunk.val = 2^l.val → 1024 * 2^l.val + right.len.val < 2^64) :
    TreeHasher.root_children left right len =
      if i.val = 0 ∧ right.first_chunk.val = 2^l.val ∧ 1024 * 2^l.val + right.len.val = len.val
      then ok () else fail .panic := by
  have size := capacity l height
  obtain ⟨start,offset,sv⟩ := shl 1#u64 l (by omega) (by rw [lit]; omega)
  rw [lit,Nat.one_mul] at sv
  obtain ⟨n,shift,nv⟩ := shl 1024#u64 l (by omega) (by rw [lit]; omega)
  rw [lit] at nv
  simp only [TreeHasher.root_children,level,index,bind_ok,lifted offset,chunkSize,lifted shift,
    core.fmt.rt.Argument.new_debug,core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,
    core.fmt.rt.Argument,core.fmt.Arguments]
  by_cases zero : i = 0#u64
  · have z := (UScalar.eq_equiv ..).mp zero
    rw [lit] at z
    rw [ite_eq_left zero]
    by_cases adjacent : right.first_chunk = start
    · have e := (UScalar.eq_equiv ..).mp adjacent
      rw [sv] at e
      obtain ⟨total,run,tv⟩ := add n right.len (by rw [nv]; exact fit e)
      simp only [adjacent,↓reduceIte,lifted run,bind_ok,z,sv,true_and,
        UScalar.eq_equiv total len,tv,nv]
    · have bad := mt (UScalar.eq_equiv ..).mpr adjacent
      rw [sv] at bad
      simp only [adjacent,bad,↓reduceIte,false_and,and_false]
  · have bad := mt (UScalar.eq_equiv ..).mpr zero
    rw [lit] at bad
    simp only [zero,bad,↓reduceIte,false_and]

variable [host : Runtime]

/-- An unset value stops before any kernel or even detection. -/
theorem unset (s : TreeHasher) (right : LastCv) (n : U64) :
    ∃ left, Cv.unset = ok left ∧ s.root_hash left right n = fail .assertionFailure := by
  refine ⟨_,rfl,?_⟩
  simp [TreeHasher.root_hash,TreeHasher.root_children,Cv.level,Cv.set,massert]

/-- A public `root_hash` for any two labelled child values. Correct labels
    and length do not, by themselves, imply any message provenance. -/
theorem join (ready : Ready host) (native : C1u host) (s : TreeHasher)
    (l : U32) (first size : U64) (a b : Words) (height : l.val ≤ 53)
    (start : first.val = 2^l.val) (pos : 0 < size.val) (short : size.val ≤ 1024*first.val)
    (fits : 1024*first.val + size.val < 2^64) :
    ∃ left right, Cv.at l 0#u64 (pack a) = ok left ∧ LastCv.at first size (pack b) = ok right ∧
      ∀ len : U64, s.root_hash left right len = if 1024*first.val + size.val = len.val
        then ok (digest (Blake3.parentNode (domainOf s).key (domainOf s).mode a b)) else fail .panic := by
  have endByte : ((0#u64).val+1)*2^(l.val+10) < 2^64 := by
    rw [lit,Nat.zero_add,Nat.one_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]; omega
  obtain ⟨left,construct,lv,level,idx⟩ := place l 0#u64 (pack a) height endByte
  refine ⟨left,⟨pack b,first,size⟩,construct,?_,?_⟩
  · rw [last l _ _ _ height start,ite_eq_left ⟨pos,short,fits⟩]
  intro n
  have valid := check left ⟨pack b,first,size⟩ n l 0#u64 height level idx
    (fun _ => by rw [← start]; exact fits)
  simp only [TreeHasher.root_hash,valid,lit,← start,true_and,lv]
  split
  · rw [bind_ok,bare ready native]
  · rw [bind_fail]

/-- The left height from C2SP, computed in mathematical integers. -/
def heightOf (x : Input) : Nat := (count x - 1).log2

/-- For any message of more than one chunk, supply just the two reference
    child values. Both public constructors succeed; the hash and accessor
    give the reference digest. Every *other* declared byte length is refused. -/
theorem rebuild (ready : Ready host) (native : C1u host) (s : TreeHasher) (x : Input)
    (len : U64) (actual : len.val = x.val.length) (many : 1024 < x.val.length) :
    let d := domainOf s
    let a := chunks d x 0
    let p := Blake3.leftCount (count x)
    ∃ left right out, Cv.at (word (heightOf x)) 0#u64 (pack (node d a 0 p).cv) = ok left ∧
      LastCv.at (word p) (word (len.val-1024*p)) (pack (node d a p (count x-p)).cv) = ok right ∧
      s.root_hash left right len = ok out ∧ Hash.as_bytes out = ok out ∧
      out.val.map byte = (Blake3.blake3 d.key d.mode (bytes x.val) 32).data.toList ∧
      ∀ m : U64, m ≠ len → s.root_hash left right m = fail .panic := by
  intro d a p
  have count2 : 2 ≤ count x := by unfold count; omega
  have lt : p < count x := Blake3.leftCount_lt _ count2
  have big : count x - p ≤ p := Blake3.left_big _ count2
  have n : len.val < 2^64 := len.hBounds
  have lim : p < 2^54 := by unfold count at lt; omega
  have h : heightOf x ≤ 53 := by
    change 2^(heightOf x) < 2^54 at lim
    rw [Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at lim; omega
  have endLeft : 1024*p < len.val := by unfold count at lt; omega
  have short : len.val - 1024*p ≤ 1024*p := by unfold count at big; omega
  let l : U32 := word (heightOf x)
  let first : U64 := word p
  let size : U64 := word (len.val-1024*p)
  have hl : l.val = heightOf x := wval (by rw [UScalarTy.U32_numBits_eq]; omega)
  have hf : first.val = p := wval (by rw [UScalarTy.U64_numBits_eq]; omega)
  have hs : size.val = len.val-1024*p := wval (by rw [UScalarTy.U64_numBits_eq]; omega)
  obtain ⟨left,right,lc,rc,run⟩ := join ready native s l first size (node d a 0 p).cv
    (node d a p (count x-p)).cv (by omega) (by rw [hf,hl]; rfl) (by omega) (by omega) (by omega)
  have total : 1024*first.val + size.val = len.val := by omega
  let parent := Blake3.parentNode d.key d.mode (node d a 0 p).cv (node d a p (count x-p)).cv
  refine ⟨left,right,digest parent,lc,rc,?_,rfl,?_,?_⟩
  · rw [run,ite_eq_left total]
  · rw [digest_spec,at_root,forkNode _ _ _ _ count2,Nat.zero_add]
  · intro m ne
    rw [run,ite_eq_right (by rw [total]; exact fun eq => ne (UScalar.eq_of_val_eq eq.symm))]

variable [pending : Pending] [hot : RootCalls]

/-- The public sequence for a caller importing the correct child CVs.
    `DomainOf` records the observed context key for a raw context, not a
    claim about first-phase hashing. The other three modes need no service. -/
theorem configured (ready : Ready host) (native : C1u host) {m : Mode} {k : Words} {f : UInt32}
    (mode : DomainOf host m k f) (own : Bool) (x : Input) (len : U64)
    (actual : len.val = x.val.length) (many : 1024 < x.val.length) :
    let d : Walk.Domain := ⟨k,f⟩
    let a := chunks d x 0
    let p := Blake3.leftCount (count x)
    (do
      let s ← TreeHasher.new m
      let s ← if own then TreeHasher.impl.on_this_core s else ok s
      let left ← Cv.at (word (heightOf x)) 0#u64 (pack (node d a 0 p).cv)
      let right ← LastCv.at (word p) (word (len.val-1024*p)) (pack (node d a p (count x-p)).cv)
      let out ← s.root_hash left right len
      let result ← Hash.as_bytes out
      ok (result.val.map byte)) = ok (Blake3.blake3 k f (bytes x.val) 32).data.toList := by
  intro d a p
  obtain ⟨domain,init,key,flags⟩ := setup mode
  have useCore : (if own then TreeHasher.impl.on_this_core ⟨domain,false⟩ else ok ⟨domain,false⟩) =
      ok ⟨domain,own⟩ := by cases own <;> rfl
  have eq : domainOf ⟨domain,own⟩ = d := by simp only [domainOf,key,flags]; rfl
  have h := rebuild ready native ⟨domain,own⟩ x len actual many
  rw [eq] at h
  obtain ⟨left,right,out,lc,rc,run,get,post,_⟩ := h
  simp only [a,p,init,bind_ok,useCore,lc,rc,run,get]
  exact congrArg ok post
end Top
