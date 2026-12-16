import Walk.Cut
import Split

/-! Match a sub-slice, with its counter, to an interval of chunk nodes.
    The ambient forest is fixed across the induction. In particular the
    final partial chunk is not moved to the beginning of a right subtree. -/
open Aeneas Aeneas.Std Result
namespace Walk
abbrev Input := Slice U8
abbrev Digest := Std.Array U8 32#usize
abbrev Row := Slice Digest
abbrev Pair := Std.Array Digest 2#usize

def byte (x : U8) := UInt8.ofBitVec x.bv
def bytes (xs : List U8) : ByteArray := ⟨(xs.map byte).toArray⟩
@[simp] theorem size (xs : List U8) : (bytes xs).size = xs.length := by simp [bytes,ByteArray.size]

def count (x : Input) := max 1 ((x.val.length+1023) / 1024)

theorem count_pos (x : Input) : 0 < count x := by unfold count; omega

def chunk (d : Domain) (x : Input) (t j : Nat) :=
  Blake3.chunkNode d.key d.mode ((bytes x.val).extract (1024*j) (1024*(j+1))) (t+j)

def chunks (d : Domain) (x : Input) (t : Nat) : Forest :=
  (_root_.Array.range (count x)).map (chunk d x t)

@[simp] theorem chunk_count (d : Domain) (x : Input) (t : Nat) :
    (chunks d x t).size = count x := by simp [chunks]

/-- What the chunks kernel should write, one value per chunk. -/
def singles (d : Domain) (x : Input) (t : Nat) : List Words :=
  (List.range (count x)).map fun j => (chunk d x t j).cv

@[simp] theorem singles_size (d : Domain) (x : Input) (t : Nat) :
    (singles d x t).length = count x := by simp [singles]

structure View (d : Domain) (a : Forest) (i : Nat) (x : Input) (t : U64) : Prop where
  fits : i+count x ≤ a.size
  same : ∀ j, j < count x → a[i+j]! = chunk d x t.val j

variable {d : Domain} {a : Forest} {i : Nat} {x : Input} {t : U64}

theorem full (d : Domain) (x : Input) (t : U64) : View d (chunks d x t.val) 0 x t := by
  refine ⟨by simp, ?_⟩
  intro j hj
  have idx : j < (chunks d x t.val).size := by rw [chunk_count]; exact hj
  rw [Nat.zero_add, getElem!_pos _ j idx]
  simp only [chunks,Array.getElem_map,Array.getElem_range]

theorem View.leaves (v : View d a i x t) : Cut d a i (count x) (singles d x t.val) := by
  have eq : singles d x t.val = Walk.leaves a i (count x) := by
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [singles_size] at hj
    simp only [singles,Walk.leaves,List.getElem_map,List.getElem_range,List.getElem_range',
      Nat.one_mul,v.same j hj]
  rw [eq]; exact leaves_cut d a i _ (count_pos x) v.fits

private theorem piece (l : List U8) (j : Nat) :
    ((bytes l).extract (1024*j) (1024*(j+1))).data.toList =
      (((l.drop (1024*j)).take 1024).map byte) := by
  rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,Nat.mul_succ,
      Nat.add_sub_cancel_left,bytes,List.toList_toArray,List.map_take,List.map_drop]

/-- At most one chunk: C2SP takes the entire input, including when empty. -/
theorem first_chunk (d : Domain) (x : Input) (short : x.val.length ≤ 1024) :
    chunk d x 0 0 = Blake3.chunkNode d.key d.mode (bytes x.val) 0 := by
  unfold chunk
  congr 1
  apply ByteArray.ext; apply Array.toList_inj.mp
  rw [piece,List.drop_zero,List.take_of_length_le short,bytes,List.toList_toArray]

theorem View.split (v : View d a i x t) (lo hi : Input) (right : U64)
    (h : 2 ≤ count x) (cut : Nat) (hc : cut = Blake3.leftCount (count x))
    (l : lo.val = x.val.take (1024*cut)) (r : hi.val = x.val.drop (1024*cut))
    (add : right.val = t.val + cut) :
    count lo = cut ∧ count hi = count x - cut ∧
    View d a i lo t ∧ View d a (i+cut) hi right := by
  have lt : cut < count x := hc ▸ Blake3.leftCount_lt _ h
  have cp : 0 < cut := hc ▸ Blake3.leftCount_pos _
  have fit := v.fits
  have ll : count lo = cut := by unfold count at *; rw [l,List.length_take]; omega
  have rr : count hi = count x - cut := by unfold count at *; rw [r,List.length_drop]; omega
  refine ⟨ll,rr,⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro j hj
    rw [v.same j (by omega)]
    unfold chunk
    congr 1
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [piece,piece,l,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  · intro j hj
    rw [Nat.add_assoc,v.same (cut+j) (by omega)]
    unfold chunk
    rw [add,Nat.add_assoc t.val cut j]
    congr 1
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [piece,piece,r,List.drop_drop,Nat.mul_add]

/-- The actual C2SP chunk array starting at zero, including the empty message. -/
theorem at_root (d : Domain) (x : Input) :
    Blake3.blake3 d.key d.mode (bytes x.val) 32 =
      Blake3.output (node d (chunks d x 0) 0 (count x)) 32 := by
  have eq : chunk d x 0 = fun i => Blake3.chunkNode d.key d.mode
      ((bytes x.val).extract (1024*i) (1024*(i+1))) i := by funext i; rw [chunk,Nat.zero_add]
  simp only [Blake3.blake3,Blake3.tree,Array.size_map,Array.size_range,size,chunks,node,eq,count]
end Walk
