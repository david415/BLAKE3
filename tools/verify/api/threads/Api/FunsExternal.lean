module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace threads_api

/-- Abstract boundary for the three `blake3_servil_core::throughput::TreeHasher`
    reductions invoked by `blake3-servil`'s multi-threaded pipeline (each proved
    against C2SP `Blake3.lean` in `check.py`, `x86_check.py`, and `extra_check.py`). -/
class ThreadsRuntime where
  parent_cv :
    blake3_servil_core.throughput.TreeHasher →
    blake3_servil_core.throughput.Cv →
    blake3_servil_core.throughput.Cv →
    Result blake3_servil_core.throughput.Cv
  last_parent_cv :
    blake3_servil_core.throughput.TreeHasher →
    blake3_servil_core.throughput.Cv →
    blake3_servil_core.throughput.LastCv →
    Result blake3_servil_core.throughput.LastCv
  root_hash :
    blake3_servil_core.throughput.TreeHasher →
    blake3_servil_core.throughput.Cv →
    blake3_servil_core.throughput.LastCv →
    U64 →
    Result blake3_servil_core.Hash
  xof_fill :
    blake3_servil_core.OutputReader →
    Slice U8 →
    Result (blake3_servil_core.OutputReader × Slice U8)
  xof_position :
    blake3_servil_core.OutputReader →
    Result U64
  xof_set_position :
    blake3_servil_core.OutputReader →
    U64 →
    Result blake3_servil_core.OutputReader

/-- UTF-8 byte-slice conversion for string literals without `by decide` so
    Lean 4.36 `leanchecker --from-export` replays cleanly. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

def blake3_servil_core.CHUNK_LEN : Result Usize := ok 1024#usize

def core.num.U64.count_ones (x : U64) : Result U32 :=
  ok (UScalar.ofNatCore ((List.range 64).countP fun i => x.bv.getLsbD i) (by
    have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
    rw [List.length_range] at h
    rw [UScalarTy.U32_numBits_eq]
    omega))

def core.num.Usize.trailing_zeros (n : Usize) : Result U32 :=
  ok ⟨BitVec.ofNat 32 n.bv.ctz.toNat⟩

def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => ok none
  | x :: xs =>
    ok (some (x, Slice.from xs (by
      have hp := s.property
      rw [h, List.length_cons] at hp
      omega)))

def blake3_servil_core.throughput.Cv.unset : Result blake3_servil_core.throughput.Cv :=
  ok ⟨Std.Array.repeat 32#usize 0#u8, 0#u64⟩

def blake3_servil_core.throughput.Cv.Insts.CoreCloneClone.clone
    (c : blake3_servil_core.throughput.Cv) : Result blake3_servil_core.throughput.Cv :=
  ok c

def blake3_servil_core.throughput.TreeHasher.parent_cv [rt : ThreadsRuntime] := rt.parent_cv
def blake3_servil_core.throughput.TreeHasher.last_parent_cv [rt : ThreadsRuntime] := rt.last_parent_cv
def blake3_servil_core.throughput.TreeHasher.root_hash [rt : ThreadsRuntime] := rt.root_hash
def blake3_servil_core.OutputReader.fill [rt : ThreadsRuntime] := rt.xof_fill
def blake3_servil_core.OutputReader.position [rt : ThreadsRuntime] := rt.xof_position
def blake3_servil_core.OutputReader.set_position [rt : ThreadsRuntime] := rt.xof_set_position

end threads_api
