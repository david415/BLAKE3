module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-! External value carriers for the `blake3-servil-core` public `Hasher` /
    `HasherCore` lifecycle suite (`tools/verify/api/inc/`).
    Every runtime operation remains parameterized through `IncRuntime` in
    `Api.FunsExternal` (zero hidden axioms). -/

/-- Abstract CPU platform tag (`Platform::Scalar` / `NEON` / `SME2` / ...). -/
abbrev platform.Platform := Nat

/-- Value carrier for `blake3_servil_core::hasher::ChunkState`. -/
structure hasher.ChunkState where
  key : Std.Array U32 8#usize
  counter : U64
  flags : U8
  platform : platform.Platform
  buf : List U8
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::hasher::CvStack`: tracks both the
    concrete CV stack entries (for `push_group` / `push_cv` / `merge_cv_stack`)
    and the accumulated whole-chunk message bytes `data`. -/
structure hasher.CvStack where
  entries : List (Std.Array U8 32#usize)
  data : List U8
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::hasher::Output`: domain key, flags,
    and exact accumulated message bytes represented by this root node. -/
structure hasher.Output where
  key : Std.Array U32 8#usize
  flags : U8
  msg : List U8
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::hasher::Kernels<H>`. -/
structure hasher.Kernels (_H : Type _) where
  key : Std.Array U32 8#usize
  flags : U8
  platform : platform.Platform
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::incremental::stage::Stage`. -/
structure incremental.stage.Stage where
  buf : List U8
  deriving DecidableEq

/-- Value carrier for `blake3_servil_core::incremental::HasherHooks`. -/
abbrev incremental.HasherHooks := Unit

/-- Value carrier for `blake3_servil_core::incremental::Pool`. -/
abbrev incremental.Pool := Unit

/-- Value carrier for `blake3_servil_core::OutputReader`. -/
structure OutputReader where
  output : hasher.Output
  deriving DecidableEq
