import Walk.Chunks

/-! The byte convention at the `Kernels` interface. A CV is a little-endian
    serialization of eight words. A root digest is the first 32 bytes of
    output, not the CV of that same node. -/
open Aeneas Aeneas.Std Result
namespace Walk

def octets (w : UInt32) := [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

theorem encodedLength (ws : List UInt32) : (ws.flatMap octets).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

def pack (v : Words) : Digest :=
  .from ((Blake3.bytesLE v.toList).data.toList.map fun b => ⟨b.toBitVec⟩) (by
    rw [List.length_map,Blake3.bytesLE,List.toList_toArray]
    exact (encodedLength _).trans (by rw [Vector.length_toList]; rfl))

@[simp] theorem packed (v : Words) :
    (pack v).val.map byte = (Blake3.bytesLE v.toList).data.toList := by
  simp [pack,byte,Function.comp_def]

def digest (r : Blake3.Node) : Digest := pack (Blake3.first8 (Blake3.BLAKE3_COMPRESS
    r.h r.m 0 r.len (r.flags ||| Blake3.ROOT)))

theorem digest_spec (r : Blake3.Node) : (digest r).val.map byte = (Blake3.output r 32).data.toList := by
  let v := Blake3.BLAKE3_COMPRESS r.h r.m 0 r.len (r.flags ||| Blake3.ROOT)
  have h : Blake3.first8 v = v.take 8 := by
    apply Vector.ext; intro i hi; rw [Blake3.first8, Vector.getElem_ofFn, Vector.getElem_take]; rfl
  rw [digest, packed, Blake3.output,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop]
  simp only [Blake3.bytesLE,List.toList_toArray,List.drop_zero,Nat.sub_zero,
    show List.range ((32+63)/64) = [0] by rfl,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,show (0 : Nat).toUInt64 = 0 by rfl]
  change (Blake3.first8 v).toList.flatMap octets = (v.toList.flatMap octets).take 32
  rw [h,Vector.toList_take]
  conv => rhs; arg 2; arg 2; rw [← List.take_append_drop 8 v.toList]
  rw [List.flatMap_append,List.take_left' (by rw [encodedLength]; simp)]

/-- A write through a fixed-size loan must return the whole buffer and
    the indicated prefix. No property of unused entries is assumed. -/
structure Filled (old buf : Row) (vs : List Words) : Prop where
  extent : buf.val.length = old.val.length
  fits : vs.length ≤ buf.val.length
  values : buf.val.take vs.length = vs.map pack

/-- The row's bytes fit in the address space. True of every Rust slice of
    32-byte values; the translated slice type bounds only the row count.
    The batch methods view their output row as bytes, which needs it. -/
def Flat (r : Row) : Prop := 32 * r.val.length ≤ Usize.max

theorem Flat.small {r : Row} (h : r.val.length ≤ 256) : Flat r := by
  unfold Flat; scalar_tac

theorem Flat.same {r s : Row} (h : Flat r) (e : s.val.length = r.val.length) : Flat s := by
  unfold Flat at *; rw [e]; exact h

def pairBytes (x y : Words) : Pair := .make 2#usize [pack x,pack y]

def answer (d : Domain) (a : Forest) (i n : Nat) :=
  pairBytes (node d a i (Blake3.leftCount n)).cv
    (node d a (i+Blake3.leftCount n) (n-Blake3.leftCount n)).cv
end Walk
