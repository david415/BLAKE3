import Chaining
import Walk.Model

/-! Denotation of the compression steps in `prove_hybrid.c1_value`.
    The generated ChunkSteps module checks its actual rows against `standard`.
    The prefix and last block are separate byte arrays. Addresses, access
    safety and the instruction model are outside this value proof. -/
open Aeneas Aeneas.Std actual_api OneBlock Walk Stream.Chunk
namespace ChunkProgram

structure Step where
  offset : Option Nat  -- none: use the last block
  length : Option Nat  -- none: use the supplied last length
  start : Bool
  finish : Bool

def full (i : Nat) : Step := ⟨some (64*i),some 64,decide (i = 0),false⟩

def standard (pre : Nat) : List Step :=
  (List.range' 0 pre).map full ++ [⟨none,none,decide (pre = 0),true⟩]

def step (input : List U8) (last : Block) (n : U8) (t : U64) (f first finish : U8)
    (cv : Words) (s : Step) : Words :=
  let block := match s.offset with
    | some off => (input.drop off).take 64
    | none => last.val
  let bits := f ||| (if s.start then first else 0#u8) ||| (if s.finish then finish else 0#u8)
  Blake3.first8 (Blake3.BLAKE3_COMPRESS cv (Blake3.wordsLE (bytes block) 0 16) t.val.toUInt64
    (s.length.getD n.val).toUInt32 bits.val.toUInt32)

def run (steps : List Step) (input : List U8) (last : Block) (n : U8) (key : Key)
    (t : U64) (f first finish : U8) : Words :=
  steps.foldl (step input last n t f first finish) (unpack key)

-- The native comparison reads eight little-endian words. Equality of those
-- words determines every byte of the destination, including its last byte.
theorem unique {a b : Key} (eq : unpack a = unpack b) : a = b := by
  apply Std.Array.ext
  apply List.map_injective_iff.mpr (show Function.Injective byte from
    fun x y h => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) h)
  apply List.ext_getElem (by simp)
  intro i ha hb
  have h : i < 32 := by simpa using ha
  let j : Fin 8 := ⟨i/4,by omega⟩
  have four := congrArg (fun v : Words => octets v[j.val]) eq
  simp only [unpack,fourBytes] at four
  have one := congrArg (fun xs => xs[i%4]?) four
  simp only [List.getElem?_take_of_lt (show i%4 < 4 by omega),List.getElem?_drop,j,
    show i/4 * 4 + i%4 = i by omega,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb] at one
  exact Option.some.inj one

theorem leading (input : List U8) (last : Block) (n : U8) (t : U64) (f first finish : U8)
    (cv : Words) (start count : Nat) (tag : count = 0 ∨ first = 1#u8) :
    ((List.range' start count).map full).foldl (step input last n t f first finish) cv =
      chainBlocks cv f.val.toUInt32 input t.val start count := by
  induction count generalizing start cv with
  | zero => rfl
  | succ count ih =>
    have one := tag.resolve_left (Nat.succ_ne_zero _)
    rw [List.range'_succ,List.map_cons,List.foldl_cons,chainBlocks,ih _ _ (.inr one)]
    apply congrArg (fun key => chainBlocks key f.val.toUInt32 input t.val (start+1) count)
    cases start <;> simp [step,full,one,Blake3.CHUNK_START]

theorem flags (a b : U8) : (a ||| b).val.toUInt32 = a.val.toUInt32 ||| b.val.toUInt32 := by
  have small (x : U8) : x.val.toUInt32.toNat = x.val := by
    have : x.val < 256 := x.hBounds
    rw [Nat.toUInt32_eq,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  apply UInt32.toNat_inj.mp
  rw [small,UScalar.val_or,UInt32.toNat_or,small,small]

/-- Both the Arm scalar calls and the x86 chunk-root calls use the same
    schedule. A single-block call may supply any start byte. -/
theorem run_standard (pre : Nat) (input : List U8) (b : Block) (n : U8) (cv : CV)
    (t : U64) (f first finish : U8) (tag : pre = 0 ∨ first = 1#u8) :
    run (standard pre) input b n (pack (words cv)) t f first finish =
      Blake3.first8 (Blake3.BLAKE3_COMPRESS
        (chainBlocks (words cv) f.val.toUInt32 input t.val 0 pre)
        (Blake3.wordsLE (bytes b.val) 0 16) t.val.toUInt64 n.val.toUInt32
        (f.val.toUInt32 ||| (if pre = 0 then first.val.toUInt32 else 0) ||| finish.val.toUInt32)) := by
  simp only [run,standard,List.foldl_append,List.foldl_cons,List.foldl_nil,unpack_pack]
  rw [leading _ _ _ _ _ _ _ _ _ _ tag]
  by_cases zero : pre = 0 <;>
    simp only [step,Option.getD,zero,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,flags]
  rfl

end ChunkProgram
