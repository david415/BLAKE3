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

/-- The single-chunk worker is below the extracted `chunk_root` method.
    Keep platform, slice, key and flags visible at that boundary. -/
class RootCalls where
  chunk : platform.Platform → Slice U8 → CV → U8 → Result Key

set_option linter.dupNamespace false in
abbrev chunk_root.chunk_root [hot : RootCalls] := hot.chunk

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
