import Blocks
import ChunkSteps

/-! The x86-64 worker takes a slice of whole blocks and a separate final
    block. Its specification uses neither a message slice nor `blockCount`:
    a misplaced, skipped or repeated byte must be caught in the caller. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock Stream.Chunk
namespace X86Chunk

def extend (x : S U8) (h : x.val.length < 64) : Block :=
  .from (x.val ++ List.replicate (64 - x.val.length) 0#u8) (by
    rw [List.length_append,List.length_replicate,lit]; omega)

def stored (b : Block) : Std.Array (Option U8) 64#usize :=
  .from (b.val.map some) (by rw [List.length_map,b.property])

/-- Only requests on freshly uninitialized storage with <64 bytes of input.
    The shared view and mutable loan's writeback contain the same initialized bytes. -/
def Padding (r : RootCalls) : Prop :=
  ∀ (x : S U8) (h : x.val.length < 64),
    r.pad fresh x = ok (extend x h, stored (extend x h))

/-- Counter zero. Chain only the supplied blocks, never the last one.
    ROOT is applied by `digest`, using all 64 supplied final bytes even
    when the *length parameter* of that compression is smaller. -/
def compress (pre : S Block) (cv : CV) (b : Block) (n f : U8) : Key :=
  let count := pre.val.length
  let mode := f.val.toUInt32
  Walk.digest {
    h := chainBlocks (words cv) mode (flat pre) 0 0 count
    m := Blake3.wordsLE (bytes b.val) 0 16
    t := 0
    len := n.val.toUInt32
    flags := mode ||| (if count = 0 then Blake3.CHUNK_START else 0) ||| Blake3.CHUNK_END }

/-- The kernel prover selects by the number of *preceding* blocks, not
    by the total. Counter zero, start byte 1, finish byte CHUNK_END | ROOT. -/
def target (pre : S Block) (cv : CV) (b : Block) (n f : U8) (hi : pre.val.length < 16) : Walk.Words :=
  ChunkProgram.run (ChunkProgram.programs[pre.val.length]'hi) (flat pre) b n (Walk.pack (words cv))
    0#u64 f 1#u8 10#u8

theorem agreement (pre : S Block) (cv : CV) (b : Block) (n f : U8) (hi : pre.val.length < 16) :
    target pre cv b n f hi = Walk.unpack (compress pre cv b n f) := by
  rw [target,ChunkProgram.checked,Vector.getElem_ofFn,compress,Walk.digest,Walk.unpack_pack,
    ChunkProgram.run_standard _ _ _ _ _ _ _ _ _ (.inr rfl),
    UInt32.or_assoc _ Blake3.CHUNK_END Blake3.ROOT]
  rfl

def Kernel (r : RootCalls) (p : platform.Platform) : Prop :=
  ∀ (pre : S Block) (cv : CV) (b : Block) (n f : U8) (hi : pre.val.length < 16), n.val ≤ 64 →
    ∃ result, r.kernel p pre cv b n f = ok result ∧ Walk.unpack result = target pre cv b n f hi

theorem kernel_iff {r : RootCalls} {p : platform.Platform} : Kernel r p ↔
    ∀ (pre : S Block) (cv : CV) (b : Block) (n f : U8), pre.val.length < 16 → n.val ≤ 64 →
      r.kernel p pre cv b n f = ok (compress pre cv b n f) := by
  constructor <;> intro law pre cv b n f hi size
  · obtain ⟨v,call,value⟩ := law pre cv b n f hi size
    rw [call,ChunkProgram.unique (value.trans (agreement _ _ _ _ _ hi))]
  · exact ⟨_,law pre cv b n f hi size,(agreement _ _ _ _ _ hi).symm⟩

/-- At 64, 128, …, 1024 bytes no padding assumption is needed. -/
structure Laws (r : RootCalls) (p : platform.Platform) (len : Nat) : Prop where
  kernel : Kernel r p
  pad : ¬ Whole len → Padding r

/-- Joining the prefix and the unpadded final bytes must give the entire
    message. A zero-length final block is legal only for the empty message. -/
theorem value (pre : S Block) (cv : CV) (b : Block) (n f : U8) (tail : List U8)
    (used : n.val = tail.length) (positive : tail.length = 0 → pre.val.length = 0)
    (last : b.val = tail ++ List.replicate (64 - tail.length) 0#u8) :
    compress pre cv b n f = Walk.digest
      (Blake3.chunkNode (words cv) f.val.toUInt32 (bytes (flat pre ++ tail)) 0) := by
  have fit : tail.length ≤ 64 := by
    have h := b.property
    rw [last,List.length_append,List.length_replicate,lit] at h; omega
  have count : Blake3.blockCount (flat pre ++ tail).length - 1 = pre.val.length := by
    rw [List.length_append,size,Blake3.blockCount]; omega
  have len : (flat pre ++ tail).length - 64 * pre.val.length = tail.length := by
    rw [List.length_append,size,Nat.add_sub_cancel_left]
  rw [compress,chunkNode_eq_chain,count,len,List.drop_left' (size pre),
    chainBlocks_append_right _ _ _ _ _ _ _ (by rw [Nat.zero_add,size]),last,zeroPad,used]
  rfl

variable [hot : RootCalls]

theorem root (p : platform.Platform) (x : S U8) (cv : CV) (f : U8)
    (short : x.val.length ≤ 1024) (laws : Laws hot p x.val.length) :
    chunk_root.chunk_root p x cv f = ok (Walk.digest (Walk.chunk ⟨words cv, f.val.toUInt32⟩ x 0 0)) := by
  rw [Walk.first_chunk _ _ short]
  by_cases whole : Whole x.val.length
  · obtain ⟨pre,b,count,join,run⟩ := direct p x cv f short whole
    have fixed : b.val.length = 64 := by rw [b.property,lit]
    have v := value pre cv b 64#u8 f b.val (by rw [lit,fixed])
      (by intro h; omega) (by simp [fixed])
    rw [run,kernel_iff.mp laws.kernel _ _ _ _ _ count (by decide),v,join]
  · obtain ⟨count,left,join⟩ := split x
    have small : (rem x).val.length < 64 := by omega
    unfold Whole at whole
    have few : (blocks x).val.length < 16 := by omega
    have used : (word (rem x).val.length : U8).val = (rem x).val.length :=
      wval (by rw [UScalarTy.U8_numBits_eq]; omega)
    have v := value (blocks x) cv (extend (rem x) small) _ f (rem x).val used
      (by intro h; omega) (Std.Array.from_val ..)
    rw [padded p x cv f short whole,laws.pad whole _ small,bind_ok]
    simp only [uncurry_apply_pair,kernel_iff.mp laws.kernel _ _ _ _ _ few (by rw [used]; omega),v,join]

/-- Joint witness, not an implementation or a premise of `root`. -/
abbrev exampleCalls : RootCalls where
  pad _ x := if h : x.val.length < 64 then ok (extend x h,stored (extend x h)) else fail .panic
  kernel _ pre cv b n f := ok (compress pre cv b n f)

omit hot in
theorem realized (p : platform.Platform) (n : Nat) : Laws exampleCalls p n := by
  refine ⟨kernel_iff.mpr fun _ _ _ _ _ _ _ => rfl,?_⟩
  intro _ x h
  exact dite_eq_left h

end X86Chunk
