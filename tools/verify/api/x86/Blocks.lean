import Packed
import Root.Parent

/-! The x86 single-chunk caller. Keep both padding and kernel replies
    arbitrary, including failure. Splitting into 64-byte arrays and
    selecting the right final block are obligations of the caller. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock
namespace X86Chunk

abbrev blocks (x : S U8) := Chunks.full 64#usize x
abbrev rem (x : S U8) := Chunks.tail 64#usize x
def flat (s : S Block) := s.val.flatMap Std.Array.val

theorem size (s : S Block) : (flat s).length = 64 * s.val.length := by
  unfold flat
  induction s.val with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.length_append,b.property,lit,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem collect (x : S U8) (n : Nat) (f : Fin n → Block)
    (each : ∀ i, (f i).val = (x.val.drop (i.val * 64)).take 64) :
    (List.ofFn f).flatMap Std.Array.val = x.val.take (n * 64) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      ih _ (fun i => each i.castSucc),each,Nat.succ_mul,List.take_add]
    rfl

theorem split (x : S U8) :
    (blocks x).val.length = x.val.length / 64 ∧ (rem x).val.length = x.val.length % 64 ∧
    flat (blocks x) ++ (rem x).val = x.val := by
  simp only [flat,blocks,rem,Chunks.full,Chunks.tail,Slice.from_val,List.length_ofFn,List.length_drop]
  refine ⟨by rw [lit],by rw [lit]; omega,?_⟩
  rw [collect x _ _ (fun i => by
    rw [Chunks.item,Std.Array.from_val]
    generalize i.val = k
    rw [lit]),lit,List.take_append_drop]

private theorem pieces (x : S U8) :
    core.slice.Slice.as_chunks 64#usize x = ok (blocks x, rem x) := by
  rw [core.slice.Slice.as_chunks,ite_eq_right (by rw [lit]; decide)]

private theorem present (s : S Block) (h : s.val ≠ []) :
    ∃ b pre, core.slice.Slice.split_last s = ok (some (b, pre)) ∧ pre.val ++ [b] = s.val := by
  rw [core.slice.Slice.split_last,dite_eq_right h]
  exact ⟨_,_,rfl,by rw [Slice.from_val,List.dropLast_concat_getLast h]⟩

open chunk_root.chunk_root.closure.Insts in
private theorem select (s : S U8) (b : Block) (pre : S Block) :
    core.option.Option.filter
      CoreOpsFunctionFnOnceTupleShared5PairShared2ArrayU864Shared3SliceArrayU864Bool
      (some (b, pre)) s = ok (if s.val.length = 0 then some (b, pre) else none) := by
  simp only [core.option.Option.filter,
    CoreOpsFunctionFnOnceTupleShared5PairShared2ArrayU864Shared3SliceArrayU864Bool.call_once,
    core.slice.Slice.is_empty,bind_ok,decide_eq_true_eq,Slice.length]

/-- Only positive multiples of 64 borrow the last block in place. -/
def Whole (n : Nat) := 0 < n ∧ n % 64 = 0

/-- Repetition in Aeneas is `Array.repeat`. The generated dictionary for
    the underlying Copy type likewise preserves both empty and filled slots. -/
theorem copied (x : Option U8) :
    (core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone core.marker.CopyU8).clone x = ok x := rfl

abbrev fresh := Std.Array.repeat 64#usize (none : Option U8)

variable [hot : RootCalls]

theorem refused (p : platform.Platform) (x : S U8) (key : CV) (f : U8) (h : 1024 < x.val.length) :
    chunk_root.chunk_root p x key f = fail .assertionFailure := by
  have hx : ¬ x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,h]
  simp only [chunk_root.chunk_root,hx,massert,↓reduceIte,bind_fail]

/-- No padding assumption here, even at 1024 bytes. The last block is
    passed separately with length 64; at most fifteen precede it. -/
theorem direct (p : platform.Platform) (x : S U8) (key : CV) (f : U8)
    (short : x.val.length ≤ 1024) (whole : Whole x.val.length) :
    ∃ (pre : S Block) (b : Block), pre.val.length < 16 ∧ flat pre ++ b.val = x.val ∧
      chunk_root.chunk_root p x key f = hot.kernel p pre key b 64#u8 f := by
  have hx : x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,short]
  obtain ⟨count,left,cover⟩ := split x
  obtain ⟨pos,dvd⟩ := whole
  have zero := left.trans dvd
  obtain ⟨b,pre,run,eq⟩ := present (blocks x) (by
    intro e; rw [e,List.length_nil] at count; omega)
  rw [List.length_eq_zero_iff.mp zero,List.append_nil,flat,← eq,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil] at cover
  rw [← eq,List.length_append,List.length_singleton] at count
  refine ⟨pre,b,by omega,cover,?_⟩
  simp only [chunk_root.chunk_root,hx,massert,↓reduceIte,bind_ok,pieces,uncurry_apply_pair,
    run,select,zero,Top.length,core.result.Result.unwrap,chunk_root.call]

/-- Empty input needs the partial path as well. Here the length byte
    describes the remainder, not the initialized block's capacity. -/
theorem padded (p : platform.Platform) (x : S U8) (key : CV) (f : U8)
    (short : x.val.length ≤ 1024) (other : ¬ Whole x.val.length) :
    chunk_root.chunk_root p x key f = (do
      let (b, _) ← hot.pad fresh (rem x)
      hot.kernel p (blocks x) key b (word (rem x).val.length) f) := by
  have hx : x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,short]
  obtain ⟨count,left,_⟩ := split x
  have call : chunk_root.chunk_root p x key f = chunk_root.chunk_root_partial p x key f := by
    simp only [chunk_root.chunk_root,hx,massert,↓reduceIte,bind_ok,pieces,uncurry_apply_pair]
    by_cases empty : (blocks x).val = []
    · simp only [core.slice.Slice.split_last,empty,↓reduceDIte,core.option.Option.filter,bind_ok]
    · obtain ⟨b,pre,run,_⟩ := present (blocks x) empty
      have nonzero : (rem x).val.length ≠ 0 := by
        rw [← List.length_eq_zero_iff] at empty
        unfold Whole at other; omega
      simp only [run,bind_ok,select,nonzero,↓reduceIte]
  have fits : (rem x).len.val ≤ 64 := by change (rem x).val.length ≤ 64; omega
  rw [call]
  simp only [chunk_root.chunk_root_partial,pieces,bind_ok,uncurry_apply_pair,
    core.mem.maybe_uninit.MaybeUninit.uninit,chunk_root.pad_block,narrow _ fits,
    core.result.Result.expect,chunk_root.call,Slice.len_val,Slice.length,fresh]

end X86Chunk
