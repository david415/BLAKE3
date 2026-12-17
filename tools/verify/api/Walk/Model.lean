import Walk.Hash

/-! Consistency check for the kernel interface. This instance computes
    individual chunks and one layer of parents. It can take both shortcuts
    or decline. No production kernel is justified by this witness. -/
open Aeneas Aeneas.Std Result actual_api
namespace Walk

def unpack (v : Digest) : Words := Blake3.wordsLE (bytes v.val) 0 8

private def assemble (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

private theorem assemble_word (w : UInt32) :
    assemble w.toUInt8 (w >>> 8).toUInt8 (w >>> 16).toUInt8 (w >>> 24).toUInt8 = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [assemble, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft']
  by_cases h : i < 8
  · simp (disch := omega) [decide_eq_true]
  by_cases h' : i < 16
  · simp (disch := omega) [decide_eq_true, decide_eq_false]
  by_cases h'' : i < 24 <;> simp (disch := omega) [decide_eq_true, decide_eq_false]

private theorem after {n : Nat} (v : Vector UInt32 n) (i : Nat) (h : i < n) :
    ((Blake3.bytesLE v.toList).data.toList.drop (4*i)) =
      octets v[i] ++ (v.toList.drop (i+1)).flatMap octets := by
  rw [Blake3.bytesLE,List.toList_toArray]
  have hv : i < v.toList.length := by simpa using h
  change (v.toList.flatMap octets).drop (4*i) = _
  conv => lhs; arg 2; arg 2; rw [← List.take_append_drop i v.toList]
  rw [List.flatMap_append,List.drop_left' (by rw [encodedLength,List.length_take_of_le hv.le]),
      List.drop_eq_getElem_cons hv,List.flatMap_cons,Vector.getElem_toList]

private theorem atByte (b : ByteArray) (i j : Nat) :
    b.get! (4*i+j) = ((b.data.toList.drop (4*i))[j]?).getD 0 := by
  rw [ByteArray.get!,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    List.getElem?_drop,Array.getElem?_toList]; rfl

theorem unbytes {n : Nat} (v : Vector UInt32 n) :
    Blake3.wordsLE (Blake3.bytesLE v.toList) 0 n = v := by
  apply Vector.ext; intro i hi
  simp only [Blake3.wordsLE,Vector.getElem_ofFn,Nat.zero_add,atByte,after v i hi,
    Nat.mul_zero,show (0:Nat).toUInt32 = 0 by rfl,UInt32.shiftLeft_zero]
  exact assemble_word v[i]

@[simp] theorem unpack_pack (v : Words) : unpack (pack v) = v := by
  have eq : bytes (pack v).val = Blake3.bytesLE v.toList := by
    apply ByteArray.ext; apply Array.toList_inj.mp; rw [bytes,List.toList_toArray,packed]
  rw [unpack,eq,unbytes]

private def store (out : Row) (vs : List Words) : Result (Usize × Row) :=
  ok (⟨BitVec.ofNat _ vs.length⟩,out.setSlice! 0 (vs.map pack))

private theorem stored (out : Row) (vs : List Words) (h : vs.length ≤ out.val.length) :
    ∃ n buf, store out vs = ok (n,buf) ∧ n.val = vs.length ∧ Filled out buf vs := by
  have size : vs.length < 2^UScalarTy.Usize.numBits := by
    have e : out.len.val = out.val.length := by simp
    have := out.len.hBounds; omega
  refine ⟨_,_,rfl,?_,by simp,by simpa,?_⟩
  · rw [UScalar.val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]
  · rw [Slice.setSlice!_val,List.setSlice!,List.take_zero,List.nil_append,Nat.sub_zero,
      List.length_map,Nat.min_eq_left h,
      List.take_of_length_le (by simp : (vs.map pack).length ≤ vs.length),List.take_left' (by simp)]

private def rootPair (d : Domain) (p : Pair) : Result Digest :=
  match p.val with
  | [x,y] => ok (digest (Blake3.parentNode d.key d.mode (unpack x) (unpack y)))
  | _ => fail .panic

private def maybeLayer (d : Domain) (w : Usize) (x : Input) (t : U64) (out : Row) :
    Result (Option Usize × Row) := do
  let vs := layer d (singles d x t.val)
  if 2 ≤ vs.length ∧ vs.length ≤ w.val ∧ (x.val.length.isPowerOfTwo → vs.length = w.val) then
    let (n,buf) ← store out vs
    ok (some n,buf)
  else ok (none,out)

private def asPair : List Words → Option Pair
  | [x,y] => some (pairBytes x y)
  | _ => none

def exampleOps (d : Domain) (w : Usize) : tree.Kernels Unit where
  degree _ := ok w
  chunks _ x t out := store out (singles d x t.val)
  parents _ xs out := store out (layer d (xs.val.map unpack))
  subtree _ x _ t out := maybeLayer d w x t out
  children _ x _ t := ok (asPair (singles d x t.val))
  chunk_root _ x := ok (digest (chunk d x 0 0))
  parent_root _ p := rootPair d p

/-- For each domain and each allowed width the seven laws hold together. -/
theorem realized (d : Domain) (w : Usize) (stop : Nat) (h : Degree w.val) :
    Laws (exampleOps d w) () w d stop := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,by intros; rfl⟩,rfl,h,?_⟩
  · intro x t out _ _ _ cap _
    simpa only [exampleOps,singles_size] using
      stored out (singles d x t.val) (by rw [singles_size]; exact cap)
  · intro xs src out sv _ _ cap _
    have eq : src.val.map unpack = xs := by simp [sv,Function.comp_def]
    simp only [exampleOps,eq]
    simpa only [layer_size] using stored out (layer d xs) (by rw [layer_size]; exact cap)
  · intro x ahead t out a i view _ _ cap
    simp only [exampleOps,maybeLayer]
    split
    · rename_i test
      obtain ⟨n,buf,run,len,fill⟩ := stored out _ (le_trans test.2.1 cap)
      right
      refine ⟨n,buf,_,?_,fill,view.leaves.reduce,len,len.symm ▸ test.1,len.symm ▸ test.2.1,?_⟩
      · rw [run,bind_ok]; rfl
      · intro whole; exact UScalar.eq_of_val_eq (len.trans (test.2.2 whole))
    · left; exact ⟨out,rfl,rfl⟩
  · intro x ahead t a i view _ _
    simp only [exampleOps]
    by_cases two : count x = 2
    · right
      rw [view.leaves.two ((singles_size ..).trans two)]; rfl
    · left
      have size := singles_size d x t.val
      match h : singles d x t.val with
      | [] | [_] | _::_::_::_ => rfl
      | [_,_] => rw [h] at size; exact False.elim (two size.symm)
  · intro x y
    simp only [exampleOps,pairBytes,rootPair,Std.Array.make_val,unpack_pack]

/-- At degree four the five-chunk case admits a three-slot shortcut;
    requiring four would exclude a correct reduction. -/
theorem five (d : Domain) (x : Input) (ahead : Usize) (t : U64) (out : Row)
    (counted : count x = 5) (cap : 4 ≤ out.val.length) :
    ∃ n buf, (exampleOps d 4#usize).subtree () x ahead t out = ok (some n,buf) ∧ n.val = 3 := by
  have partialLen : ¬ x.val.length.isPowerOfTwo := by
    rintro ⟨k,hk⟩
    unfold count at counted
    by_cases h : k ≤ 12
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ k by omega); omega
  have len : (layer d (singles d x t.val)).length = 3 := by rw [layer_size,singles_size,counted]
  obtain ⟨n,buf,run,v,_⟩ := stored out (layer d (singles d x t.val)) (by omega)
  refine ⟨n,buf,?_,v.trans len⟩
  simp [exampleOps,maybeLayer,partialLen,run,len]
end Walk
