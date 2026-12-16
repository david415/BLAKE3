module
public import Api.Block
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

/-- Aeneas knows the generic checked conversion, not this specialization. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

/-- Unreachable: Split.walk proves the checked conversion succeeds. Do
    not give the unavailable formatter a successful result. -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .panic

/-- The walk calls contains on a fresh inclusive range of usize. -/
def core.ops.range.RangeInclusive.contains {I T : Type _}
    (_ : core.cmp.PartialOrd I I) (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.RangeInclusive I) (x : T) : Result Bool := do
  if r.exhausted then ok false else
    let first ← lo.le r.start x
    if first then hi.le x r.«end» else ok false

/-- Rust's u64::trailing_zeros returns a u32, including 64 on zero. -/
def core.num.U64.trailing_zeros (n : U64) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

/-- Flatten a shared slice of fixed-size arrays in order. The parent call
    uses exactly two 32-byte arrays. -/
def core.slice.SliceArray.as_flattened {T : Type u} {N : Usize} (s : Slice (Std.Array T N)) :
    Result (Slice T) :=
  let flat := s.val.flatMap Std.Array.val
  if h : flat.length ≤ Usize.max then ok (.from flat h) else fail .panic

/-- In the count-one call only the separate `last` argument is read.
    Represent `as_ptr` on a nonempty slice by a token carrying its first
    element. This is *not* a memory/address model. The kernel law must
    hold independently of this token. The empty case is unreachable. -/
def core.slice.Slice.as_ptr {T : Type u} (s : Slice T) : Result (ConstRawPtr T) :=
  match s.val with
  | [] => fail .undef
  | v :: _ => ok ⟨v⟩

/-- `TreeHasher.hash` is transparent. The long branch remains open; the
    short branch hands off at `hash_chunk_with`, not at the digest API.
    Keep all ten arguments and the const-generic kernel choice. -/
class RootCalls where
  long : throughput.TreeHasher → Slice U8 → Result Hash
  chunk : Bool → ConstRawPtr U8 → Usize → Block → U8 → CV → U64 → U8 → U8 → U8 → Key → Result Key

abbrev throughput.TreeHasher.hash_long [hot : RootCalls] := hot.long
abbrev neon_hybrid.hash_chunk_with [hot : RootCalls] := hot.chunk

/-- The pinned prelude's `FnMut` has no writeback for a mutable argument.
    Here each of the three callbacks takes one mutable output slice. Aeneas
    returns that slice after the result and the updated closure state. -/
structure FnMutWithRow (OUT : Usize) (F : Type u) (Args : Type v) (B : Type w) where
  call_mut : F → Args → Result (B × F × Slice (Std.Array U8 OUT))

/-- The packed prefix only. The Rust caller, scalar tail, and single-lane
    compression are all translated rather than supplied by this slot. -/
class TweakGroups where
  run : {OUT : Usize} → Slice U8 → Usize → Slice U64 → CV → U8 →
    Slice (Std.Array U8 OUT) → platform.Platform → Result (Usize × Slice (Std.Array U8 OUT))

abbrev ffi_packed.hash_packed_tweak_groups [groups : TweakGroups] {OUT : Usize} :=
  @TweakGroups.run groups OUT

/-- The five methods of PlatformKernels that remain open. No slots for
    degree, the root parent, the generic algorithm, or hash_serial_on. -/
class Pending where
  chunks : tree.PlatformKernels → Slice U8 → U64 → Slice Key → Result (Usize × Slice Key)
  parents : tree.PlatformKernels → Slice Key → Slice Key → Result (Usize × Slice Key)
  subtree : tree.PlatformKernels → Slice U8 → Usize → U64 → Slice Key → Result (Option Usize × Slice Key)
  children : tree.PlatformKernels → Slice U8 → Usize → U64 → Result (Option (Std.Array Key 2#usize))
  chunk_root : tree.PlatformKernels → Slice U8 → Result Key

namespace tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels
variable [pending : Pending]
abbrev chunks := pending.chunks
abbrev parents := pending.parents
abbrev subtree := pending.subtree
abbrev children := pending.children
abbrev chunk_root := pending.chunk_root
end tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels
end actual_api
