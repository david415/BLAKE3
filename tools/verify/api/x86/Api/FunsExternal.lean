module
public import Api.Scratch
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .panic

def core.ops.range.RangeInclusive.contains {I T : Type _}
    (_ : core.cmp.PartialOrd I I) (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.RangeInclusive I) (x : T) : Result Bool := do
  if r.exhausted then ok false else
    let first ← lo.le r.start x
    if first then hi.le x r.«end» else ok false

def core.num.U64.trailing_zeros (n : U64) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

def core.slice.SliceArray.as_flattened {T : Type u} {N : Usize} (s : Slice (Std.Array T N)) :
    Result (Slice T) :=
  let flat := s.val.flatMap Std.Array.val
  if h : flat.length ≤ Usize.max then ok (.from flat h) else fail .panic

def core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone.clone {T : Type u}
    (_ : core.marker.Copy T) (x : Option T) : Result (Option T) := ok x

def core.slice.Slice.split_last {T : Type u} (s : Slice T) : Result (Option (T × Slice T)) :=
  if h : s.val = [] then ok none else
    ok (some (s.val.getLast h, .from s.val.dropLast (by
      rw [List.length_dropLast]; exact le_trans (Nat.sub_le ..) s.property)))

def core.option.Option.filter {T : Type u} {P : Type v} (f : core.ops.function.FnOnce P T Bool)
    (x : Option T) (p : P) : Result (Option T) := do
  match x with
  | none => ok none
  | some v => do
    let keep ← f.call_once p v
    ok (if keep then x else none)

def core.sync.atomic.AtomicU16Align2U16.new (x : U16) : Result Detected := ok ⟨x⟩
def core.sync.atomic.AtomicU64Align8U64.new (x : U64) : Result Barrier := ok ⟨x⟩
def core.mem.forget {T : Type u} (_ : T) : Result Unit := ok ()

/-- The `repr(u8)` discriminants of the three x86-64 variants. -/
def platform.Platform.tag : platform.Platform → U8
  | .SSE41 => 3#u8
  | .AVX2 => 4#u8
  | .AVX512 => 5#u8

section
variable [host : Runtime]
abbrev core.sync.atomic.AtomicU16Align2U16.load := host.startup.read
abbrev core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak := host.startup.record
abbrev core.sync.atomic.AtomicU64Align8U64.compare_exchange := host.startup.enter
abbrev core.sync.atomic.AtomicU64Align8U64.store := host.startup.finish
abbrev self_test.ensure_slow.getpid := host.startup.pid
abbrev self_test.ensure_slow.usleep := host.startup.wait
abbrev self_test.run_checks := host.startup.checks
end

/-- Actual padding and kernel replies. The caller chooses the two inputs
    independently: a slice of full blocks and one separate complete block. -/
class RootCalls where
  pad : Std.Array (Option U8) 64#usize → Slice U8 → Result (Block × Std.Array (Option U8) 64#usize)
  kernel : platform.Platform → Slice Block → CV → Block → U8 → U8 → Result Key

abbrev chunk_root.pad_block [hot : RootCalls] := hot.pad
abbrev chunk_root.call [hot : RootCalls] := hot.kernel

/-- The two remaining batch methods. -/
class Pending where
  chunks : tree.PlatformKernels → Slice U8 → U64 → Slice Key → Result (Usize × Slice Key)
  parents : tree.PlatformKernels → Slice Key → Slice Key → Result (Usize × Slice Key)

namespace tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels
variable [pending : Pending]
abbrev chunks := pending.chunks
abbrev parents := pending.parents
end tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels
end actual_api
