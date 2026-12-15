module
public import Api.Block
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

def core.num.U64.wrapping_neg (x : U64) : Result U64 :=
  ok ⟨-x.bv⟩

def core.num.U64.count_ones (x : U64) : Result U32 :=
  ok (UScalar.ofNatCore ((List.range 64).countP fun i => x.bv.getLsbD i) (by
    have h := List.countP_le_length (p := fun i => x.bv.getLsbD i) (l := List.range 64)
    rw [List.length_range] at h
    rw [UScalarTy.U32_numBits_eq]
    omega))
end actual_api
