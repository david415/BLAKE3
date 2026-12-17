import Hot
import Walk.Steps

/-! The two AArch64 chunk callers. Account for the prefix read in place
    and the separately borrowed or padded final block. These proofs apply
    even if the scalar kernel fails. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock
namespace ChunkInput

def length (x : S U8) := Blake3.blockCount x.val.length

def whole (x : S U8) := 64 * (length x - 1)

def suffix (x : S U8) : S U8 := .from (x.val.drop (whole x)) (by
  rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) x.property)

theorem suffix_val (x : S U8) : (suffix x).val = x.val.drop (whole x) := Slice.from_val ..

/-- Precisely the last block, not a zero-length remainder on multiples
    of 64. In particular count one never needs prefix bytes. -/
theorem cover (x : S U8) :
    whole x + (suffix x).val.length = x.val.length ∧ (suffix x).val.length ≤ 64 ∧
    ((suffix x).val.length = 0 ↔ x.val.length = 0) ∧
    ((suffix x).val.length = 64 ↔ 0 < x.val.length ∧ x.val.length % 64 = 0) := by
  rw [suffix_val,List.length_drop]; unfold whole length Blake3.blockCount; omega

theorem range (x : S U8) (short : x.val.length ≤ 1024) :
    1 ≤ length x ∧ length x ≤ 16 ∧ (word (length x) : Usize).val = length x := by
  have lo : 1 ≤ length x := Nat.le_max_left _ _
  have hi : length x ≤ 16 := by unfold length Blake3.blockCount; omega
  exact ⟨lo,hi,wval (Walk.small (by omega))⟩

def last (x : S U8) : Block := Hot.padded (suffix x) (cover x).2.1

def used (x : S U8) : U8 := word (suffix x).len.val

theorem used_val (x : S U8) : (used x).val = (suffix x).val.length := by
  change (word (suffix x).val.length : U8).val = _
  exact wval (by have := (cover x).2.1; rw [UScalarTy.U8_numBits_eq]; omega)

private theorem layout (x : S U8) (short : x.val.length ≤ 1024) :
    ∃ q i k, core.num.Usize.div_ceil x.len BLOCK_LEN = ok q ∧
      core.cmp.max core.cmp.OrdUsize 1#usize q = ok (word (length x)) ∧
      ((word (length x) : Usize) - 1#usize = ok i ∧ Usize.wrapping_sub (word (length x)) 1#usize = i) ∧
      (i * BLOCK_LEN = ok k ∧ Usize.wrapping_mul i BLOCK_LEN = k) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x ⟨k⟩ = ok (suffix x) := by
  obtain ⟨q,divide,lo,hi⟩ := succeeds (core.num.Usize.div_ceil.spec_bounds x.len BLOCK_LEN
    (by rw [BLOCK_LEN,lit]; decide))
  have len : x.len.val = x.val.length := rfl
  rw [len,BLOCK_LEN,lit] at lo hi
  obtain ⟨pos,max,count⟩ := range x short
  let b : Usize := word (length x)
  have choose : core.cmp.impls.OrdUsize.max 1#usize q = b := by
    apply UScalar.eq_of_val_eq; rw [core.cmp.impls.OrdUsize.max_val,lit]
    unfold b; rw [count]; unfold length Blake3.blockCount; omega
  have fit : (1#usize).val ≤ b.val := by unfold b; rw [lit,count]; exact pos
  obtain ⟨i,sub,idx,_⟩ := succeeds (UScalar.sub_spec (x := b) (y := 1#usize) fit)
  have offset : i.val * BLOCK_LEN.val = whole x := by
    unfold b at idx
    rw [idx,count,lit,BLOCK_LEN,lit,whole,Nat.mul_comm]
  have bound : whole x ≤ x.val.length := by have := (cover x).1; omega
  obtain ⟨k,mul,start⟩ := succeeds (UScalar.mul_spec (x := i) (y := BLOCK_LEN) (by
    rw [offset,UScalar.max]; have := Walk.small (show whole x < 2^32 by omega); omega))
  have within : k.val ≤ x.val.length := by rwa [start,offset]
  obtain ⟨s,view,drop,_⟩ := succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨k⟩ x within)
  have same : s = suffix x := by apply Slice.ext; rw [drop,suffix_val,start,offset]
  refine ⟨q,i,k,divide,?_,⟨sub,Checked.wrapSub _ _ _ fit idx⟩,⟨mul,?_⟩,?_⟩
  · exact congrArg ok choose
  · apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_mul_val_eq,← start,UScalar.size,Nat.mod_eq_of_lt k.hBounds]
  · rw [Slice.index_SliceIndexRangeFromUsizeSliceInst,view,same]

variable [hot : RootCalls]

/-- The one reader behind both wrappers: the count, input, padding and
    length, for either kernel and any counter and final flags. -/
private theorem slice (u : Bool) (x : S U8) (cv : CV) (t : U64) (f finish : U8) (out : Key)
    (short : x.val.length ≤ 1024) :
    neon_hybrid.hash_chunk_slice u x cv t f finish out = hot.chunk u ⟨x⟩ (word (length x)) (last x) (used x)
      cv t f 1#u8 finish out := by
  have hx : x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,short]
  obtain ⟨q,i,k,divide,choose,sub,mul,view⟩ := layout x short
  have okLast := (cover x).2.1
  have n := narrow (suffix x).len (by simpa using okLast)
  -- Dev checks the subtraction and the multiplication; release lifts the wrapping ones.
  have sub : (word (length x) : Usize) - 1#usize = ok i ∧
      Std.lift (Usize.wrapping_sub (word (length x)) 1#usize) = ok i := ⟨sub.1,by rw [sub.2]; rfl⟩
  have mul : i * BLOCK_LEN = ok k ∧ Std.lift (Usize.wrapping_mul i BLOCK_LEN) = ok k :=
    ⟨mul.1,by rw [mul.2]; rfl⟩
  simp only [neon_hybrid.hash_chunk_slice,neon_hybrid.hash_chunk_tail,hx,massert,↓reduceIte,
    bind_ok,divide,choose,sub,mul,view,core.slice.Slice.as_ptr,n,core.result.Result.expect,
    show CHUNK_START = ok 1#u8 by rw [CHUNK_START]; rfl,neon_hybrid.hash_chunk_with,used]
  by_cases eq : (suffix x).len = 64#usize
  · simp only [Hot.full _ okLast eq,bind_ok,last]
  · obtain ⟨s,back,borrow,cp,pad⟩ := buffer (suffix x) okLast
    have saved : back (suffix x) = last x := by
      apply Std.Array.ext; rw [last,Hot.padded,Std.Array.from_val,pad]
    unfold emptyBlock at borrow
    simp only [core.array.TryFromSharedArraySlice.try_from,eq,↓reduceDIte,borrow,bind_ok,
      uncurry_apply_pair,cp,saved]

/-- Both wrappers must agree on the count, input, padding and length.
    The ordinary root chooses counter zero, CHUNK_END | ROOT and a new
    output; the unrolled path forwards its caller's parameters. -/
theorem arguments (x : S U8) (cv : CV) (t : U64) (f finish : U8) (out : Key)
    (short : x.val.length ≤ 1024) :
    hash_one_chunk_root x cv f = hot.chunk false ⟨x⟩ (word (length x)) (last x) (used x)
      cv 0#u64 f 1#u8 10#u8 (Std.Array.repeat 32#usize 0#u8) ∧
    neon_hybrid.hash_chunk_slice_unrolled x cv t f finish out = hot.chunk true ⟨x⟩ (word (length x))
      (last x) (used x) cv t f 1#u8 finish out := by
  constructor
  · simp only [hash_one_chunk_root,bind_ok,Std.lift,slice _ _ _ _ _ _ _ short,Std.bind_pure,
      show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl,
      show ROOT = ok 8#u8 by rw [ROOT]; rfl,show 2#u8 ||| 8#u8 = 10#u8 by decide]
  · simp only [neon_hybrid.hash_chunk_slice_unrolled,slice _ _ _ _ _ _ _ short]

private theorem oversized (u : Bool) (x : S U8) (cv : CV) (t : U64) (f finish : U8) (out : Key)
    (oversize : 1024 < x.val.length) :
    neon_hybrid.hash_chunk_slice u x cv t f finish out = fail .assertionFailure := by
  have no : ¬ x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,oversize]
  simp only [neon_hybrid.hash_chunk_slice,massert,no,↓reduceIte,bind_fail]

/-- Both helpers refuse oversized inputs without requiring a kernel. -/
theorem refused (x : S U8) (cv : CV) (t : U64) (f finish : U8) (out : Key)
    (oversize : 1024 < x.val.length) :
    hash_one_chunk_root x cv f = fail .assertionFailure ∧
    neon_hybrid.hash_chunk_slice_unrolled x cv t f finish out = fail .assertionFailure := by
  simp only [hash_one_chunk_root,neon_hybrid.hash_chunk_slice_unrolled,oversized _ _ _ _ _ _ _ oversize,
    bind_fail,bind_ok,Std.lift,and_self,
    show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl,show ROOT = ok 8#u8 by rw [ROOT]; rfl]

end ChunkInput
