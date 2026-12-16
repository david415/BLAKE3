import Public
import Walk.Model

/-! A second use of the same native boundary, not a second compressor.
    TreeHasher::root_hash selects the *unrolled* kernel at length 64 and
    counter zero. compress_at still requires only the ordinary C1. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked OneBlock Walk
namespace Top

/-- Exact C1u value premise; no assumption about the flag computation,
    arranging the two children, serialization, or any tree method. -/
def C1u (host : Runtime) : Prop :=
  ∀ (cv : CV) (b : Block) (f : U8), host.kernel true cv b 0#u64 (abi 64#u8 f) =
    ok (compressed cv b 0#u64 64 f.val)

theorem compatible (p : platform.Platform) : ∃ r, @platform.Platform.detect r = ok p ∧ C1 r ∧ C1u r := by
  obtain ⟨h,found⟩ := consistent p
  refine ⟨{exampleHost p with kernel := fun _ => (exampleHost p).kernel false},found,h,?_⟩
  exact fun cv b f => h cv b 0#u64 64#u8 f (by decide)

def joined (l r : Digest) : Block := .from (l.val ++ r.val)
  (by rw [List.length_append,l.property,r.property]; rfl)

theorem flatten (l r : Digest) :
    core.slice.SliceArray.as_flattened (Std.Array.make 2#usize [l,r]).to_slice = ok (joined l r).to_slice := by
  have fit : (l.val ++ r.val).length ≤ Usize.max := by
    rw [List.length_append,l.property,r.property,lit]; scalar_tac
  simp only [core.slice.SliceArray.as_flattened,Std.Array.val_to_slice,Std.Array.make_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,fit,↓reduceDIte]
  apply congrArg ok; apply Slice.ext; rw [Slice.from_val,Std.Array.val_to_slice,joined,Std.Array.from_val]

theorem view (b : Block) :
    core.array.TryFromSharedArraySlice.try_from 64#usize b.to_slice = ok (.Ok b) := by
  have l : b.to_slice.len = 64#usize := UScalar.eq_of_val_eq (by simp)
  simp only [core.array.TryFromSharedArraySlice.try_from,l,↓reduceDIte]
  apply congrArg ok; apply congrArg core.result.Result.Ok; apply Std.Array.ext
  rw [Std.Array.from_val,Std.Array.val_to_slice]

theorem length :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN = ok (.Ok 64#u8) := by
  simp only [BLOCK_LEN,U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,core.num.tryFromUScalar,lit]
  rw [ite_eq_left (by rw [UScalar.max,UScalarTy.U8_numBits_eq]; decide)]
  congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq,lit,lit]; rfl

theorem blockWords (l r : Words) :
    Blake3.wordsLE (bytes (joined (pack l) (pack r)).val) 0 16 = l ++ r := by
  have pair : bytes (joined (pack l) (pack r)).val = Blake3.bytesLE (l ++ r).toList := by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [bytes,List.toList_toArray,joined,Std.Array.from_val,List.map_append,Walk.packed,Walk.packed,
      Vector.toList_append]
    simp only [Blake3.bytesLE,List.toList_toArray,List.flatMap_append]
  rw [pair]; exact unbytes (l ++ r)

/-- The other Rust serializer uses `.zip(words)` rather than `.zip(cv.iter())`.
    After the two IntoIterator conversions the loops are definitionally equal. -/
private theorem same (cv : CV) : hasher.le_bytes cv = ffi_packed.cv_prefix 32#usize cv := by
  simp only [hasher.le_bytes,ffi_packed.cv_prefix,massert,decide_true,Bool.or_true,↓reduceIte,Std.lift,bind_ok,
    core.slice.Slice.iter,actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  rfl

theorem encode (cv : CV) : hasher.le_bytes cv = ok (pack (words cv)) := by
  obtain ⟨out,run,post⟩ := Encode.output cv 32#usize (.inr rfl)
  have size : (Blake3.bytesLE (words cv).toList).data.toList.length = 32 := by
    rw [← Walk.packed,List.length_map,Std.Array.property,lit]
  rw [List.take_of_length_le (by rw [size,lit])] at post
  rw [same,run]
  apply congrArg ok; apply Std.Array.ext
  apply (List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
  rw [post,Walk.packed]

theorem flags (f : U8) : (f ||| 4#u8 ||| 8#u8).val.toUInt32 =
    (f.val.toUInt32 ||| Blake3.PARENT ||| Blake3.ROOT) := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [h,UScalar.val_or,UScalar.val_or,UInt32.toNat_or,UInt32.toNat_or,h]; rfl

variable [host : Runtime]

/-- Check the ordered arguments before using any property of compression.
    A reversed pair then fails on two abstract buffers, not by reducing BLAKE3. -/
private theorem inputs (k : CV) (f : U8) (l r : Digest) :
    aarch64_parent_compress k f l r = (do
      let cv ← neon_hybrid.compress_in_place_unrolled k (joined l r) 64#u8 0#u64 f
      hasher.le_bytes cv) := by
  simp only [aarch64_parent_compress,Std.lift,bind_ok,flatten,view,core.result.Result.unwrap,length]

theorem parent (native : C1u host) (k : CV) (f : U8) (l r : Words) :
    aarch64_parent_compress k (f ||| 4#u8 ||| 8#u8) (pack l) (pack r) =
      ok (digest (Blake3.parentNode (words k) f.val.toUInt32 l r)) := by
  rw [inputs,neon_hybrid.compress_in_place_unrolled,OneBlock.packed,native,bind_ok,encode,
      compressed,words_rust,blockWords,flags]
  rfl

def domainOf (s : TreeHasher) : Walk.Domain := ⟨words s.domain.key,s.domain.flags.val.toUInt32⟩

theorem bare (startup : Ready host) (native : C1u host) (s : TreeHasher) (l r : Words) :
    s.bare_root_hash (pack l) (pack r) =
      ok (digest (Blake3.parentNode (domainOf s).key (domainOf s).mode l r)) := by
  obtain ⟨p,hp⟩ := startup
  simp only [TreeHasher.bare_root_hash,selected s p hp,domain.Domain.impl.key,domain.Domain.impl.flags,
    show PARENT = ok 4#u8 by rw [PARENT]; rfl,show ROOT = ok 8#u8 by rw [ROOT]; rfl,
    Std.lift,bind_ok,parent native,domainOf]
end Top
