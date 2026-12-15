module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open inc_api

/-! Stdlib models and the `IncRuntime` boundary class for `blake3-servil-core`
    public `Hasher` / `HasherCore` lifecycle verification. -/

/-- Exact bit-count of a 64-bit unsigned integer (pure Lean model of `u64::count_ones`). -/
def popcount64 (x : U64) : Nat :=
  (List.range 64).countP (fun i => x.bv.getLsbD i)

theorem popcount64_le (x : U64) : popcount64 x ≤ 64 := by
  unfold popcount64
  have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
  simpa using h

/-- External boundary operations called by `incremental::Hasher` and
    `incremental::HasherCore`, parameterized cleanly without axioms. -/
class IncRuntime where
  cvstack_clone : hasher.CvStack → Result hasher.CvStack
  cvstack_new : Result hasher.CvStack
  cvstack_push : hasher.CvStack → Std.Array U8 32#usize → Result hasher.CvStack
  cvstack_clear : hasher.CvStack → Result hasher.CvStack
  cvstack_merge : hasher.CvStack → hasher.Kernels incremental.HasherHooks → Usize → Result hasher.CvStack
  hasher_feed : hasher.Kernels incremental.HasherHooks → hasher.ChunkState → hasher.CvStack →
    U64 → Slice U8 → Result (hasher.ChunkState × hasher.CvStack)
  hasher_final_node : hasher.Kernels incremental.HasherHooks → hasher.ChunkState → hasher.CvStack →
    Result hasher.Output
  hasher_above : hasher.Kernels incremental.HasherHooks → hasher.CvStack → Usize → hasher.Output →
    Result hasher.Output
  chunk_clone : hasher.ChunkState → Result hasher.ChunkState
  chunk_new : Std.Array U32 8#usize → U64 → U8 → platform.Platform → Result hasher.ChunkState
  chunk_cv : hasher.ChunkState → Result (Std.Array U32 8#usize)
  chunk_counter : hasher.ChunkState → Result U64
  chunk_platform : hasher.ChunkState → Result platform.Platform
  chunk_advance : hasher.ChunkState → U64 → Result hasher.ChunkState
  chunk_count : hasher.ChunkState → Result Usize
  output_root_hash : hasher.Output → Result inc_api.Hash
  hint_buffer_cap : incremental.HintCode → Result (Option Usize)
  stage_new : Result incremental.stage.Stage
  stage_len : incremental.stage.Stage → Result Usize
  stage_is_empty : incremental.stage.Stage → Result Bool
  stage_clear : incremental.stage.Stage → Result incremental.stage.Stage
  stage_as_bytes : incremental.stage.Stage → Result (Slice U8)
  kernels_on : domain.Domain → hasher.ChunkState → platform.Platform → Option incremental.Pool →
    Result (hasher.Kernels incremental.HasherHooks)
  assert_not_poisoned : incremental.Hasher → Result Unit
  gather_part : incremental.Hasher → Slice U8 → Option incremental.Pool → Bool →
    Result (Slice U8 × incremental.Hasher)
  core_update_pooled : incremental.HasherCore → Slice U8 → Option incremental.Pool →
    Result (incremental.HasherCore × (incremental.HasherCore → incremental.HasherCore))
  core_kernels : incremental.HasherCore → Result (hasher.Kernels incremental.HasherHooks)
  prefetch_cold : Usize → platform.Platform → Bool → Result Unit
  hash_serial_from : platform.Platform → Slice U8 → Std.Array U32 8#usize → U8 → Bool → Result inc_api.Hash
  output_reader_new : hasher.Output → Result OutputReader

namespace inc_api

/-! ### Standard-library models -/

def core.num.U64.count_ones (x : U64) : Result U32 :=
  ok (UScalar.ofNatCore (popcount64 x) (by
    have h := popcount64_le x
    rw [UScalarTy.U32_numBits_eq]; omega))

def core.ops.range.Range.contains
    {Idx : Type _} {U : Type _}
    (_inst0 : core.cmp.PartialOrd Idx Idx)
    (inst1 : core.cmp.PartialOrd Idx U)
    (inst2 : core.cmp.PartialOrd U Idx)
    (r : core.ops.range.Range Idx) (item : U) : Result Bool := do
  let lo ← inst1.le r.start item
  let hi ← inst2.lt item r.«end»
  ok (lo && hi)

def core.option.Option.map_or
    {T : Type _} {U : Type _} {F : Type _}
    (fnInst : core.ops.function.FnOnce F T U)
    (o : Option T) (default : U) (f : F) : Result U :=
  match o with
  | none => ok default
  | some x => fnInst.call_once f x

/-! ### `blake3-servil-core` internal boundary bindings (routed through `[rt : IncRuntime]`) -/

def hasher.CvStack.Insts.CoreCloneClone.clone [rt : IncRuntime] := rt.cvstack_clone
def hasher.CvStack.new [rt : IncRuntime] := rt.cvstack_new
def hasher.CvStack.push [rt : IncRuntime] := rt.cvstack_push
def hasher.CvStack.clear [rt : IncRuntime] := rt.cvstack_clear

def hasher.CvStack.merge [rt : IncRuntime]
    {H : Type _} (_ : hasher.Hooks H)
    (s : hasher.CvStack) (k : hasher.Kernels H) (target : Usize) : Result hasher.CvStack :=
  rt.cvstack_merge s ⟨k.key, k.flags, k.platform⟩ target

def hasher.feed [rt : IncRuntime]
    {H : Type _} (_ : hasher.Hooks H)
    (k : hasher.Kernels H) (ch : hasher.ChunkState) (st : hasher.CvStack)
    (initial : U64) (inp : Slice U8) : Result (hasher.ChunkState × hasher.CvStack) :=
  rt.hasher_feed ⟨k.key, k.flags, k.platform⟩ ch st initial inp

def hasher.final_node [rt : IncRuntime]
    {H : Type _} (_ : hasher.Hooks H)
    (k : hasher.Kernels H) (ch : hasher.ChunkState) (st : hasher.CvStack) :
    Result hasher.Output :=
  rt.hasher_final_node ⟨k.key, k.flags, k.platform⟩ ch st

def hasher.above [rt : IncRuntime]
    {H : Type _} (_ : hasher.Hooks H)
    (k : hasher.Kernels H) (st : hasher.CvStack) (target : Usize) (out : hasher.Output) :
    Result hasher.Output :=
  rt.hasher_above ⟨k.key, k.flags, k.platform⟩ st target out

def hasher.ChunkState.Insts.CoreCloneClone.clone [rt : IncRuntime] := rt.chunk_clone
def hasher.ChunkState.new [rt : IncRuntime] := rt.chunk_new
def hasher.ChunkState.cv [rt : IncRuntime] := rt.chunk_cv
def hasher.ChunkState.chunk_counter [rt : IncRuntime] := rt.chunk_counter
def hasher.ChunkState.platform [rt : IncRuntime] := rt.chunk_platform
def hasher.ChunkState.advance_chunks [rt : IncRuntime] := rt.chunk_advance
def hasher.ChunkState.count [rt : IncRuntime] := rt.chunk_count
def hasher.Output.root_hash [rt : IncRuntime] := rt.output_root_hash

def incremental.HintCode.buffer_cap [rt : IncRuntime] := rt.hint_buffer_cap
def incremental.stage.Stage.new [rt : IncRuntime] := rt.stage_new
def incremental.stage.Stage.len [rt : IncRuntime] := rt.stage_len
def incremental.stage.Stage.is_empty [rt : IncRuntime] := rt.stage_is_empty
def incremental.stage.Stage.clear [rt : IncRuntime] := rt.stage_clear
def incremental.stage.Stage.as_bytes [rt : IncRuntime] := rt.stage_as_bytes

-- Unused hook trait slots (only passed as dictionary witness to opaque `merge`/`feed`/`final_node`/`above`).
def incremental.HasherHooks.Insts.Blake3_servil_coreHasherHooks.parents
    (_ : incremental.HasherHooks) (_ : Slice (Std.Array U8 32#usize))
    (out : Slice (Std.Array U8 32#usize)) : Result (Usize × Slice (Std.Array U8 32#usize)) :=
  ok (0#usize, out)

def incremental.HasherHooks.Insts.Blake3_servil_coreHasherHooks.cut
    (_ : incremental.HasherHooks) (_ : Slice U8) (_ : Usize) (_ : U64)
    (out : Std.Array (Std.Array U8 32#usize) 32#usize) :
    Result (Usize × Std.Array (Std.Array U8 32#usize) 32#usize) :=
  ok (0#usize, out)

def incremental.HasherHooks.Insts.Blake3_servil_coreHasherHooks.cuts
    (_ : incremental.HasherHooks) (_ : Usize) : Result Bool := ok false

def incremental.HasherHooks.Insts.Blake3_servil_coreHasherHooks.children
    (_ : incremental.HasherHooks) (_ : Slice U8) (_ : Usize) (_ : U64) :
    Result (Std.Array (Std.Array U8 32#usize) 2#usize) :=
  ok (Std.Array.repeat 2#usize (Std.Array.repeat 32#usize 0#u8))

def incremental.HasherHooks.Insts.Blake3_servil_coreHasherHooks.subtree_cv
    (_ : incremental.HasherHooks) (_ : Slice U8) (_ : Usize) (_ : U64) :
    Result (Option (Std.Array U8 32#usize)) := ok none

def incremental.kernels_on [rt : IncRuntime] := rt.kernels_on
def incremental.Hasher.assert_not_poisoned [rt : IncRuntime] := rt.assert_not_poisoned
def incremental.Hasher.gather_part [rt : IncRuntime] := rt.gather_part
def incremental.HasherCore.update_pooled [rt : IncRuntime] := rt.core_update_pooled
def incremental.HasherCore.kernels [rt : IncRuntime] := rt.core_kernels
def prefetch_cold [rt : IncRuntime] := rt.prefetch_cold
def hash_serial_from [rt : IncRuntime] := rt.hash_serial_from
def OutputReader.new [rt : IncRuntime] := rt.output_reader_new

/-- Local UTF-8 string-to-slice helper (avoids `by decide` string reduction in `leanchecker`). -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

end inc_api
