import Api.Funs
import Window

/-! The two type systems agree on bytes, words, CVs and little-endian order. -/
open Aeneas Aeneas.Std Result actual_api
namespace OneBlock
abbrev A := Aeneas.Std.Array
abbrev S := Aeneas.Std.Slice
abbrev Four := A U8 4#usize

def as32 (x : U32) : UInt32 := .ofBitVec x.bv

def word {t : UScalarTy} (n : Nat) : UScalar t := ⟨.ofNat _ n⟩

theorem wval {t : UScalarTy} {n : Nat} (h : n < 2^t.numBits) :
    (word n : UScalar t).val = n := Nat.mod_eq_of_lt h

theorem copy (s r : S U8) (h : s.val.length = r.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s r = ok r := by
  have e : s.len = r.len := UScalar.eq_of_val_eq (by simp [h])
  simp only [core.slice.Slice.copy_from_slice,e, ↓reduceIte]

@[simp] theorem data (xs : List U8) : (bytes xs).data.toList = xs.map byte := by simp [bytes]

def elt {T : Type} {n} (a : A T n) (i : Fin n.val) :=
  a.val[i.val]'(by rw [a.property]; exact i.isLt)

def words (x : CV) : KeyWords := Vector.ofFn fun i => as32 (elt x i)
def rust (v : KeyWords) : CV :=
  .from (v.toList.map fun x => ⟨x.toBitVec⟩) (by rw [List.length_map,Vector.length_toList]; rfl)

theorem words_list (x : CV) : (words x).toList = x.val.map as32 := by
  rw [words, Vector.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi _; rw [List.getElem_ofFn, List.getElem_map]; rfl

@[simp] theorem words_rust (v : KeyWords) : words (rust v) = v := by
  apply Vector.toList_inj.mp
  rw [words_list]; simp [rust,Function.comp_def,as32]

theorem get (xs : List U8) (i : Nat) : (bytes xs).get! i = ((xs.map byte)[i]?).getD 0 := by
  rw [bytes,ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rfl

/-- The specification's out-of-range get! means zero *in the logic*.
    The caller actually passes a full, initialized block (see Packed.lean). -/
theorem zeroPad (xs : List U8) (n : Nat) :
    Blake3.wordsLE (bytes (xs ++ List.replicate n 0#u8)) 0 16 = Blake3.wordsLE (bytes xs) 0 16 := by
  have same (i : Nat) : (bytes (xs ++ List.replicate n 0#u8)).get! i = (bytes xs).get! i := by
    rw [get, get, List.map_append, List.map_replicate]
    by_cases h : i < (xs.map byte).length
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : (xs.map byte).length ≤ i),
          List.getElem?_replicate]
      split <;> rfl
  simp only [Blake3.wordsLE, same]

private theorem four (w : BitVec 32) :
    w.toLEBytes.map UInt8.ofBitVec = octets (.ofBitVec w) := by
  rw [BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
    BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
    BitVec.toLEBytes.eq_1, ite_eq_right (by decide)]
  simp only [List.map_cons,List.map_nil,octets,List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [← Nat.add_assoc]

theorem encode (x : U32) : (core.num.U32.to_le_bytes x).val.map byte = octets (as32 x) := by
  rw [core.num.U32.to_le_bytes, Std.Array.from_val,List.map_map]
  exact four x.bv

private theorem roundtrip (x : U32) : core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes UScalar.val
  rw [BitVec.toNat_cast]
  have e : (core.num.U32.to_le_bytes x).val.map U8.bv = x.bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes,Function.comp_def]
  rw [e,BitVec.fromLEBytes_toLEBytes (by decide),BitVec.toNat_cast]

private def assemble (a b c d : UInt8) :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

private theorem unpack (a b c d : UInt8) : octets (assemble a b c d) = [a,b,c,d] := by
  simp only [octets,List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [assemble, decide_eq_true, decide_eq_false]

/-- The four bytes of a decoded word, also used to recover all 32 output bytes. -/
theorem fourBytes (k : Key) (i : Fin 8) :
    octets (Blake3.wordsLE (bytes k.val) 0 8)[i.val] = ((k.val.map byte).drop (i.val * 4)).take 4 := by
  have val : (Blake3.wordsLE (bytes k.val) 0 8)[i.val] =
      assemble ((bytes k.val).get! (i.val * 4)) ((bytes k.val).get! (i.val * 4+1))
        ((bytes k.val).get! (i.val * 4+2)) ((bytes k.val).get! (i.val * 4+3)) := by
    simp only [Blake3.wordsLE,Vector.getElem_ofFn,Nat.zero_add,Nat.add_zero,
      Nat.mul_zero, Nat.mul_comm 4, show (0 : Nat).toUInt32 = 0 by rfl, UInt32.shiftLeft_zero]
    rfl
  rw [val,unpack]
  symm
  have atByte (l : Nat) (hl : l < 4) : (bytes k.val).get! (i.val * 4 + l) =
      (k.val.map byte)[i.val * 4+l]'(by rw [List.length_map, k.property]; change _ < 32; omega) := by
    rw [get, List.getElem?_eq_getElem (by rw [List.length_map, k.property]; change _ < 32; omega)]
    rfl
  have h := atByte 0 (by decide)
  simp only [Nat.add_zero] at h
  rw [h, atByte 1 (by decide), atByte 2 (by decide), atByte 3 (by decide)]
  apply List.ext_getElem (by simp; omega)
  intro j _ hj
  rw [List.getElem_take,List.getElem_drop]
  change j < 4 at hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> rfl

/-- The shared iterator at word i supplies exactly the four indicated bytes. -/
theorem decode (x : Four) (k : Key) (i : Fin 8)
    (view : x.val = (k.val.drop (i.val * 4)).take 4) :
    as32 (core.num.U32.from_le_bytes x) = (Blake3.wordsLE (bytes k.val) 0 8)[i.val] := by
  let w := (Blake3.wordsLE (bytes k.val) 0 8)[i.val]
  let y : U32 := ⟨w.toBitVec⟩
  have eq : x = core.num.U32.to_le_bytes y := by
    apply Std.Array.ext
    apply (List.map_injective_iff.mpr (show Function.Injective byte from
      fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
    rw [encode, view, List.map_take, List.map_drop]
    exact (fourBytes k i).symm
  rw [eq,roundtrip]; rfl
end OneBlock
