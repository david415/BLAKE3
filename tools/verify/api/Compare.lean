import Api.Funs

/-! Executable cross-check, separate from the proof. Run the actual two
    translated loop *bodies* on arbitrary-sized slices. Limit the number of
    iterations in this test, including one final call for end of input. -/
open Aeneas Aeneas.Std Result actual_api
namespace Compare

def steps {T : Type} (body : T → (T → T) → Result (ControlFlow (T × (T → T)) T)) :
    Nat → T → (T → T) → Result T
  | 0, _, _ => fail .panic
  | n+1, s, back => do
    let item ← body s back
    match item with
    | .done z => ok z
    | .cont (z,g) => steps body n z g

def slice {T : Type} (xs : List T) : Result (Slice T) :=
  if h : xs.length ≤ Usize.max then ok (.from xs h) else fail .panic

def encode (out : Slice U8) (words : Slice U32) : Result (Slice U8) := do
  let (chunks,restore) ← core.slice.Slice.chunks_exact_mut out 4#usize
  let src ← core.slice.Slice.iter words
  let (z,loan) ← actual_api.core.iter.traits.iterator.Iterator.zip.trait_default
    (core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice U8)
    (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorSliceIter U32))
    chunks src
  let final ← steps ffi_packed.cv_prefix_loop.body (words.val.length+1) z id
  ok (restore (loan final))

def decode (out : Slice U32) (src : Slice U8) : Result (Slice U32 × Slice U8) := do
  let (dest,restore) ← core.slice.Slice.iter_mut out
  let (chunks,tail) ← core.slice.Slice.as_chunks 4#usize src
  let (z,loan) ← actual_api.core.iter.traits.iterator.Iterator.zip.trait_default
    (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT U32)
    (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (Std.Array U8 4#usize)) dest chunks
  let final ← steps platform.words_from_le_bytes_32_loop.body (out.val.length+1) z id
  ok (restore (loan final),tail)

def row (n m : Nat) : Result String := do
  let src ← slice ((List.range n).map fun i => (⟨.ofNat _ (7*i+21)⟩ : U8))
  let buf ← slice ((List.range m).map fun i => (⟨.ofNat _ (0xc0ffee00+11*i)⟩ : U32))
  let words ← slice ((List.range m).map fun i => (⟨.ofNat _ (0x80604020+i*0x01010101)⟩ : U32))
  let (loaded,tail) ← decode buf src
  let output ← encode src words
  let i := 10*n+m
  let first : U64 := ⟨.ofNat _ (if i = 0 then 0 else (2*i+1) <<< (i%64))⟩
  let zeros ← core.num.U64.trailing_zeros first
  let pair := Std.Array.make 2#usize [Std.Array.repeat 32#usize (⟨.ofNat _ n⟩ : U8),
    Std.Array.repeat 32#usize (⟨.ofNat _ (m+100)⟩ : U8)]
  let flat ← core.slice.SliceArray.as_flattened pair.to_slice
  ok s!"{n} {m}: {loaded.val.map UScalar.val} {tail.val.map UScalar.val} {output.val.map UScalar.val} {zeros.val} {flat.val.map UScalar.val}"
end Compare

def main : IO Unit := do
  for n in [:38] do
    for m in [:10] do
      match Result.match (Compare.row n m) with
      | .ok s => IO.println s
      | _ => throw (IO.userError s!"iteration failed at {n}, {m}")
