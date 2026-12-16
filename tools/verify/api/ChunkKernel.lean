import ChunkInput
import ChunkSteps

/-! Value contract of `hash_chunk_with` for the shapes needed here.
    No whole-message hypothesis. `blocks-1` blocks come from the prefix;
    all 64 bytes of the last block come from a separate argument. Nothing
    here assumes that the Rust caller chose the right count, last length,
    padding, counter, flags or variant. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Checked
namespace ChunkKernel
open Stream.Chunk ChunkInput

/-- The first full blocks are chained with CHUNK_START on block zero.
    With no prefix, the start flag is instead applied to `lastBlock`.
    Only `64 * pre` bytes of the backing slice enter this expression. -/
def compress (ptr : PrefixPtr U8) (blocks : Usize) (lastBlock : Block) (n : U8)
    (cv : CV) (t : U64) (f first finish : U8) : Key :=
  let pre := blocks.val - 1
  let acc := ptr.source.val.take (64 * pre)
  let initial := chainBlocks (words cv) f.val.toUInt32 acc t.val 0 pre
  let bits := f.val.toUInt32 ||| (if pre = 0 then first.val.toUInt32 else 0) ||| finish.val.toUInt32
  Walk.pack (Blake3.first8 (Blake3.BLAKE3_COMPRESS initial
    (Blake3.wordsLE (bytes lastBlock.val) 0 16) t.val.toUInt64 n.val.toUInt32 bits))

private theorem flags (a b : U8) : (a ||| b).val.toUInt32 = a.val.toUInt32 ||| b.val.toUInt32 := by
  have small (x : U8) : x.val.toUInt32.toNat = x.val := by
    have : x.val < 256 := x.hBounds
    rw [Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  apply UInt32.toNat_inj.mp
  rw [small,UScalar.val_or,UInt32.toNat_or,small,small]

/-- The native prover compares eight output words against the compression
    program for this block count. Its key buffer is little-endian. -/
def target (ptr : PrefixPtr U8) (blocks : Usize) (lastBlock : Block) (n : U8)
    (cv : CV) (t : U64) (f first finish : U8) (hi : blocks.val ≤ 16) : Walk.Words :=
  ChunkProgram.run (ChunkProgram.programs[blocks.val-1]'(by omega))
    (ptr.source.val.take (64 * (blocks.val-1))) lastBlock n (Walk.pack (words cv)) t f first finish

/-- Check the actual schedule, then chain the whole blocks. The one-block
    case may use any start byte, including zero. -/
theorem agreement (ptr : PrefixPtr U8) (blocks : Usize) (b : Block) (n : U8)
    (cv : CV) (t : U64) (f first finish : U8) (hi : blocks.val ≤ 16)
    (tag : blocks.val = 1 ∨ first = 1#u8) :
    target ptr blocks b n cv t f first finish hi = Walk.unpack (compress ptr blocks b n cv t f first finish) := by
  have h : blocks.val-1 = 0 ∨ first = 1#u8 := tag.imp_left (by omega)
  simp only [target,ChunkProgram.checked,Vector.getElem_ofFn,ChunkProgram.run,
    ChunkProgram.standard,List.foldl_append,List.foldl_cons,List.foldl_nil,compress,Walk.unpack_pack]
  rw [ChunkProgram.leading _ _ _ _ _ _ _ _ _ _ h]
  by_cases zero : blocks.val-1 = 0 <;>
    simp only [ChunkProgram.step,Option.getD,zero,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,flags]
  rfl

/-- C1 (`false`) or C1u (`true`) with a separate 32-byte output. Only
    assume success and the word comparison, on exactly the shapes needed. -/
def Calls (r : RootCalls) (unrolled : Bool) : Prop :=
  ∀ (ptr : PrefixPtr U8) (blocks : Usize) (b : Block) (n : U8) (cv : CV)
    (t : U64) (f first finish : U8) (out : Key),
    1 ≤ blocks.val → ∀ hi : blocks.val ≤ 16, n.val ≤ 64 →
    64 * (blocks.val-1) ≤ ptr.source.val.length → (blocks.val = 1 ∨ first = 1#u8) →
    ∃ result, r.chunk unrolled ptr blocks b n cv t f first finish out = ok result ∧
      Walk.unpack result = target ptr blocks b n cv t f first finish hi

/-- This is equivalent to returning the precise bytes used by all callers. -/
theorem calls_iff {r : RootCalls} {u : Bool} : Calls r u ↔
    ∀ (ptr : PrefixPtr U8) (blocks : Usize) (b : Block) (n : U8) (cv : CV)
      (t : U64) (f first finish : U8) (out : Key),
      1 ≤ blocks.val → blocks.val ≤ 16 → n.val ≤ 64 →
      64 * (blocks.val-1) ≤ ptr.source.val.length → (blocks.val = 1 ∨ first = 1#u8) →
      r.chunk u ptr blocks b n cv t f first finish out = ok (compress ptr blocks b n cv t f first finish) := by
  constructor <;> intro law ptr k b n cv t f first finish out lo hi size room tag
  · obtain ⟨v,call,value⟩ := law ptr k b n cv t f first finish out lo hi size room tag
    rw [call,ChunkProgram.unique (value.trans (agreement _ _ _ _ _ _ _ _ _ hi tag))]
  · exact ⟨_,law ptr k b n cv t f first finish out lo hi size room tag,(agreement _ _ _ _ _ _ _ _ _ hi tag).symm⟩

/-- The new unrolled law implies the original separate-output count-one
    contract, including independence from the input pointer token. -/
theorem one {r : RootCalls} (native : Calls r true) : Hot.C1out r := by
  intro ptr b n cv t f start finish out hn
  rw [calls_iff.mp native _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) hn (Nat.zero_le _) (.inl rfl)]
  rw [compressed,words_rust,flags,flags]; rfl

private theorem pre (x : S U8) (key : Walk.Words) (mode : UInt32) (t : Nat) :
    chainBlocks key mode (x.val.take (whole x)) t 0 (length x - 1) =
      chainBlocks key mode x.val t 0 (length x - 1) := by
  have bound : whole x ≤ x.val.length := by have := (cover x).1; omega
  have h := chainBlocks_append_right key mode (x.val.take (whole x)) (x.val.drop (whole x))
    t 0 (length x - 1) (by rw [List.length_take,Nat.min_eq_left bound,Nat.zero_add]; exact le_refl _)
  rw [List.take_append_drop] at h; exact h.symm

/-- A root uses `extra = ROOT` and counter zero. Below the root `extra`
    is zero and the last compression keeps the chunk counter. -/
def finish (node : Blake3.Node) (extra : UInt32) : Key :=
  Walk.pack (Blake3.first8 (Blake3.BLAKE3_COMPRESS node.h node.m node.t node.len (node.flags ||| extra)))

/-- The compression inputs constructed by both callers are exactly those
    of C2SP section 4.2. End byte 10 adds ROOT; byte 2 adds only CHUNK_END. -/
theorem value (x : S U8) (cv : CV) (t : U64) (f : U8) (rooted : Bool)
    (short : x.val.length ≤ 1024) :
    compress ⟨x⟩ (word (length x)) (last x) (used x) cv t f 1#u8 (if rooted then 10#u8 else 2#u8) =
      finish (Blake3.chunkNode (words cv) f.val.toUInt32 (bytes x.val) t.val)
        (if rooted then Blake3.ROOT else 0) := by
  have h : (used x).val = x.val.length - whole x := by
    rw [used_val,suffix_val,List.length_drop]
  have endBits : (if rooted then 10#u8 else 2#u8).val.toUInt32 =
      Blake3.CHUNK_END ||| (if rooted then Blake3.ROOT else 0) := by cases rooted <;> rfl
  rw [compress,(range x short).2.2]
  change Walk.pack (Blake3.first8 (Blake3.BLAKE3_COMPRESS
    (chainBlocks (words cv) f.val.toUInt32 (x.val.take (whole x)) t.val 0 (length x - 1)) _ _ _ _)) = _
  rw [pre,last,Hot.padded,Std.Array.from_val,zeroPad,suffix_val,h,endBits,
    ← UInt32.or_assoc,finish,chunkNode_eq_chain]
  rfl

variable [hot : RootCalls]

private theorem apply_kernel (x : S U8) (cv : CV) (t : U64) (f : U8) (rooted : Bool) (out : Key)
    (short : x.val.length ≤ 1024) {u : Bool} (native : Calls hot u) :
    hot.chunk u ⟨x⟩ (word (length x)) (last x) (used x) cv t f 1#u8 (if rooted then 10#u8 else 2#u8) out =
      ok (finish (Blake3.chunkNode (words cv) f.val.toUInt32 (bytes x.val) t.val)
        (if rooted then Blake3.ROOT else 0)) := by
  obtain ⟨lo,hi,count⟩ := range x short
  have lastFits : (used x).val ≤ 64 := by rw [used_val]; exact (cover x).2.1
  have room : whole x ≤ x.val.length := by have := (cover x).1; omega
  rw [calls_iff.mp native _ _ _ _ _ _ _ _ _ _ (by rwa [count]) (by rwa [count]) lastFits
       (by rw [count]; exact room) (.inr rfl),value _ _ _ _ _ short]

/-- Unrolled child-CV call, any supplied counter including `u64::MAX`.
    There is no extra block at 64, 128, …, 1024 bytes. -/
theorem child (native : Calls hot true) (x : S U8) (cv : CV) (t : U64) (f : U8) (out : Key)
    (short : x.val.length ≤ 1024) :
    neon_hybrid.hash_chunk_slice_unrolled x cv t f 2#u8 out =
      ok (Walk.pack (Blake3.chunkNode (words cv) f.val.toUInt32 (bytes x.val) t.val).cv) := by
  rw [(arguments x cv t f 2#u8 out short).2]
  have run := apply_kernel x cv t f false out short native
  simpa only [Bool.false_eq_true,↓reduceIte,finish,UInt32.or_zero,Blake3.Node.cv] using run

omit hot in
theorem first_chunk (d : Walk.Domain) (x : S U8) (short : x.val.length ≤ 1024) :
    Walk.chunk d x 0 0 = Blake3.chunkNode d.key d.mode (bytes x.val) 0 := by
  unfold Walk.chunk
  have all : (bytes x.val).extract 0 1024 = bytes x.val := by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,Nat.sub_zero,List.drop_zero,
      List.take_of_length_le (by simpa using short)]
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,all]

theorem ordinary (native : Calls hot false) (x : S U8) (cv : CV) (f : U8)
    (short : x.val.length ≤ 1024) :
    hash_one_chunk_root x cv f = ok (Walk.digest (Walk.chunk ⟨words cv,f.val.toUInt32⟩ x 0 0)) := by
  let out := Std.Array.repeat 32#usize 0#u8
  rw [(arguments x cv 0#u64 f 10#u8 out short).1,first_chunk _ _ short]
  exact apply_kernel x cv 0#u64 f true out short native

theorem unrolled (native : Calls hot true) (x : S U8) (cv : CV) (f : U8) (out : Key)
    (short : x.val.length ≤ 1024) :
    neon_hybrid.hash_chunk_slice_unrolled x cv 0#u64 f 10#u8 out =
      ok (Walk.digest (Walk.chunk ⟨words cv,f.val.toUInt32⟩ x 0 0)) := by
  rw [(arguments x cv 0#u64 f 10#u8 out short).2,first_chunk _ _ short]
  exact apply_kernel x cv 0#u64 f true out short native

end ChunkKernel
