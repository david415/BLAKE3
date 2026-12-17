import Public
import Walk.Model

/-! x86-64 stored-root reconstruction: proves `hasher::parent_output`,
    `hasher::Output::root_bytes`, `hasher::Output::root_hash` (both `dev` with
    `debug_assert_eq!(counter, 0)` and `release` without), and
    `TreeHasher::bare_root_hash` directly against C2SP. Reuses shared `Root/Join.lean`. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked OneBlock Walk
namespace Top

abbrev C1u (host : Runtime) : Prop := C1 host

theorem compatible (p : platform.Platform) : ∃ r, @platform.Platform.detect r = ok p ∧ C1 r ∧ C1u r := by
  have h := (consistent p).1
  exact ⟨exampleHost p, (consistent p).2, h, h⟩

def joined (l r : Digest) : Block := .from (l.val ++ r.val)
  (by rw [List.length_append, l.property, r.property]; rfl)

theorem flatten (l r : Digest) :
    core.slice.SliceArray.as_flattened (Std.Array.make 2#usize [l, r]).to_slice = ok (joined l r).to_slice := by
  have fit : (l.val ++ r.val).length ≤ Usize.max := by
    rw [List.length_append, l.property, r.property, lit]; scalar_tac
  simp only [core.slice.SliceArray.as_flattened, Std.Array.val_to_slice, Std.Array.make_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, fit, ↓reduceDIte]
  apply congrArg ok; apply Slice.ext; rw [Slice.from_val, Std.Array.val_to_slice, joined, Std.Array.from_val]

theorem view (b : Block) :
    core.array.TryFromSharedArraySlice.try_from 64#usize b.to_slice = ok (.Ok b) := by
  have l : b.to_slice.len = 64#usize := UScalar.eq_of_val_eq (by simp)
  simp only [core.array.TryFromSharedArraySlice.try_from, l, ↓reduceDIte]
  apply congrArg ok; apply congrArg core.result.Result.Ok; apply Std.Array.ext
  rw [Std.Array.from_val, Std.Array.val_to_slice]

theorem length :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN = ok (.Ok 64#u8) := by
  simp only [BLOCK_LEN, U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar, lit]
  rw [ite_eq_left (by rw [UScalar.max, UScalarTy.U8_numBits_eq]; decide)]
  congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, lit, lit]; rfl

theorem blockWords (l r : Words) :
    Blake3.wordsLE (bytes (joined (pack l) (pack r)).val) 0 16 = l ++ r := by
  have pair : bytes (joined (pack l) (pack r)).val = Blake3.bytesLE (l ++ r).toList := by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [bytes, List.toList_toArray, joined, Std.Array.from_val, List.map_append,
      Walk.packed, Walk.packed, Vector.toList_append]
    simp only [Blake3.bytesLE, List.toList_toArray, List.flatMap_append]
  rw [pair]; exact unbytes (l ++ r)

private theorem same (cv : CV) : hasher.le_bytes cv = ffi_packed.cv_prefix 32#usize cv := by
  simp only [hasher.le_bytes, ffi_packed.cv_prefix, massert, decide_true, Bool.or_true, ↓reduceIte,
    Std.lift, bind_ok, core.slice.Slice.iter, actual_api.core.iter.traits.iterator.Iterator.zip.trait_default,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  rfl

theorem encode (cv : CV) : hasher.le_bytes cv = ok (pack (words cv)) := by
  obtain ⟨out, run, post⟩ := Encode.output cv 32#usize (.inr rfl)
  have size : (Blake3.bytesLE (words cv).toList).data.toList.length = 32 := by
    rw [← Walk.packed, List.length_map, Std.Array.property, lit]
  rw [List.take_of_length_le (by rw [size, lit])] at post
  rw [same, run]
  apply congrArg ok; apply Std.Array.ext
  apply (List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
  rw [post, Walk.packed]

theorem flags (f : U8) : (f ||| 4#u8 ||| 8#u8).val.toUInt32 =
    (f.val.toUInt32 ||| Blake3.PARENT ||| Blake3.ROOT) := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h, UScalar.val_or, UScalar.val_or, UInt32.toNat_or, UInt32.toNat_or, h]; rfl

private theorem parent_block (l r : Digest) (k : CV) (f : U8) (p : platform.Platform) :
    hasher.parent_output l r k f p = ok {
      block := joined l r,
      input_chaining_value := k,
      block_len := 64#u8,
      counter := 0#u64,
      flags := f ||| 4#u8,
      platform := p
    } := by
  let empty := Std.Array.repeat 64#usize 0#u8
  obtain ⟨⟨s, back1⟩, view1, _, hs1, hb1⟩ := succeeds
    (Std.Array.index_mut_SliceIndexRangeToUsizeSlice empty ⟨32#usize⟩ (by decide))
  have hl : s.val.length = l.to_slice.val.length := by
    have : s.val.length = 32 := by simpa [Slice.length, lit] using hs1
    rw [this, Std.Array.val_to_slice, l.property, lit]
  have cp1 := copy s l.to_slice hl
  let b1 := back1 l.to_slice
  have hb1v : b1.val = l.val ++ List.replicate 32 0#u8 := by
    simp only [b1, hb1, empty, Std.Array.repeat, Std.Array.from_val, Std.Array.val_to_slice,
      List.setSlice!, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero,
      List.drop_replicate, l.property, lit]
    rw [List.take_of_length_le (by rw [l.property, lit]; decide)]; rfl
  obtain ⟨⟨s2, back2⟩, view2, _, hs2, hb2⟩ := succeeds
    (Std.Array.index_mut_SliceIndexRangeFromUsizeSlice b1 ⟨32#usize⟩ (by decide))
  have hr : s2.val.length = r.to_slice.val.length := by
    have : s2.val.length = 32 := by simpa [Slice.length, lit] using hs2
    rw [this, Std.Array.val_to_slice, r.property, lit]
  have cp2 := copy s2 r.to_slice hr
  have hb2v : back2 r.to_slice = joined l r := by
    apply Std.Array.ext
    simp only [hb2, hb1v, joined, Std.Array.from_val, Std.Array.val_to_slice, List.setSlice!,
      List.length_append, l.property, List.length_replicate, r.property, lit]
    rw [List.drop_of_length_le (by simp [l.property]), List.append_nil,
        List.take_append_of_le_length (by rw [l.property, lit]),
        List.take_of_length_le (by rw [l.property, lit]),
        List.take_of_length_le (by rw [r.property, lit]; decide)]
  unfold empty at view1
  unfold b1 at view2
  simp only [hasher.parent_output, view1, Std.lift, bind_ok, uncurry_apply_pair, cp1, view2, cp2,
    hb2v, length, core.result.Result.unwrap, show PARENT = ok 4#u8 by rw [PARENT]; rfl]

variable [host : Runtime]

private theorem rootHash0 (b : Block) (k : CV) (bl fl : U8) (p : platform.Platform) (res : Digest)
    (hb : hasher.Output.root_bytes ⟨b, k, bl, 0#u64, fl, p⟩ = ok res) :
    hasher.Output.root_hash ⟨b, k, bl, 0#u64, fl, p⟩ = ok res := by
  have h0 : (do massert True; ok res) = ok res := by simp [massert]
  have h1 : (do let a ← ok res; ok a) = ok res := bind_ok _ _
  simp only [hasher.Output.root_hash, hb, And.intro h0 h1]

theorem parent (native : C1u host) (k : CV) (f : U8) (p : platform.Platform) (l r : Words) :
    (do let o ← hasher.parent_output (pack l) (pack r) k f p; hasher.Output.root_hash o) =
      ok (digest (Blake3.parentNode (words k) f.val.toUInt32 l r)) := by
  have call : p.compress_in_place k (joined (pack l) (pack r)) 64#u8 0#u64 (f ||| 4#u8 ||| 8#u8) =
      ok (compressed k (joined (pack l) (pack r)) 0#u64 64 (f ||| 4#u8 ||| 8#u8).val) :=
    compress_ok native p k _ 64#u8 0#u64 (f ||| 4#u8 ||| 8#u8) (by decide) (fun h => absurd h (by decide))
  rw [parent_block, bind_ok]
  apply rootHash0
  simp only [hasher.Output.root_bytes, show ROOT = ok 8#u8 by rw [ROOT]; rfl, Std.lift, bind_ok,
    call, encode, compressed, words_rust, blockWords, flags]
  rfl

def domainOf (s : TreeHasher) : Walk.Domain := ⟨words s.domain.key, s.domain.flags.val.toUInt32⟩

theorem bare (startup : Ready host) (native : C1u host) (s : TreeHasher) (l r : Words) :
    s.bare_root_hash (pack l) (pack r) =
      ok (digest (Blake3.parentNode (domainOf s).key (domainOf s).mode l r)) := by
  obtain ⟨p, hp⟩ := startup
  have hp' := parent native s.domain.key s.domain.flags p l r
  simp only [TreeHasher.bare_root_hash, domain.Domain.impl.key, domain.Domain.impl.flags,
    selected s p hp, bind_ok]
  exact hp'
end Top
