import Root.Parent

/-! The concrete library adapter. Of seven kernel obligations, prove two
    here. The other five remain hypotheses, not axioms or replacements for
    the walk. This is not TreeHasher::hash, which has additional fast paths. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Walk
namespace Backend
open tree.PlatformKernels.Insts

abbrev K := tree.PlatformKernels

def width (p : platform.Platform) : Usize := match p with
  | .NEON => 16#usize
  | .SME2 => 128#usize

def domain (k : K) : Walk.Domain := ⟨words k.key,k.flags.val.toUInt32⟩

/-- The SIMD degree is valid on *both* arms of this configuration. -/
theorem degree (k : K) :
    Blake3_servil_coreTreeKernels.degree k = ok (width k.platform) ∧ Degree (width k.platform).val := by
  unfold Blake3_servil_coreTreeKernels.degree platform.Platform.simd_degree
  cases k.platform
  · exact ⟨rfl,by decide,by decide,4,rfl⟩
  · exact ⟨rfl,by decide,by decide,7,rfl⟩

section
variable [host : Runtime]

/-- This path uses ordinary C1, not the unrolled C1u of the stored-root API. -/
private theorem parentArgs (k : K) (x y : Digest) :
    Blake3_servil_coreTreeKernels.parent_root k (Std.Array.make 2#usize [x,y]) = (do
      let cv ← k.platform.compress_in_place k.key (Top.joined x y) 64#u8 0#u64 (k.flags ||| 4#u8 ||| 8#u8)
      hasher.le_bytes cv) := by
  simp only [Blake3_servil_coreTreeKernels.parent_root,Std.lift,bind_ok,Top.flatten,Top.view,
    core.result.Result.expect,Top.length,core.result.Result.unwrap,
    show PARENT = ok 4#u8 by rw [PARENT]; rfl,show ROOT = ok 8#u8 by rw [ROOT]; rfl]

theorem parent (native : C1 host) (k : K) (x y : Words) :
    Blake3_servil_coreTreeKernels.parent_root k (pairBytes x y) =
      ok (digest (Blake3.parentNode (domain k).key (domain k).mode x y)) := by
  rw [pairBytes,parentArgs,dispatch _ _ _ _ _ _ (by decide),native _ _ _ _ _ (by decide),
      bind_ok,Top.encode,compressed,words_rust,Top.blockWords,Top.flags]
  rfl

variable [pending : Pending]

/-- Only the rows remain abstract. The actual Rust serial adapter builds
    PlatformKernels and its emitted trait dictionary invokes the walk. -/
theorem serial (native : C1 host) (x : Input) (key : CV) (flags : U8) (p : platform.Platform)
    (rows : Rows Blake3_servil_coreTreeKernels ⟨key,flags,p⟩ (width p)
      ⟨words key,flags.val.toUInt32⟩ x.val.length) :
    ∃ out, hash_serial_on x key flags p = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words key) flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  let k : K := ⟨key,flags,p⟩
  have laws : Laws Blake3_servil_coreTreeKernels k (width p) (domain k) x.val.length :=
    ⟨rows,(degree k).1,(degree k).2,parent native k⟩
  obtain ⟨out,run,post⟩ := Walk.hash x laws
  refine ⟨out,?_,post⟩
  unfold k at run
  rw [hash_serial_on,run,bind_ok]
end

-- Exercise consistency: the reference instance supplies only the five open
-- services. There is no slot for the two methods checked just above.
private abbrev exampleRows : Pending where
  chunks k := (exampleOps (domain k) (width k.platform)).chunks ()
  parents k := (exampleOps (domain k) (width k.platform)).parents ()
  subtree k := (exampleOps (domain k) (width k.platform)).subtree ()
  children k := (exampleOps (domain k) (width k.platform)).children ()
  chunk_root k := (exampleOps (domain k) (width k.platform)).chunk_root ()

theorem witness (p : platform.Platform) : ∃ (r : Runtime) (b : Pending), r.detect = ok p ∧ C1 r ∧
    ∀ (k : K) (stop : Nat), Rows (@Blake3_servil_coreTreeKernels r b) k
      (width k.platform) (domain k) stop := by
  refine ⟨exampleHost p, exampleRows, rfl,(consistent p).1,?_⟩
  intro k stop
  have h := realized (domain k) _ stop (degree k).2
  exact ⟨h.chunks,h.parents,h.subtree,h.children,h.chunk_root⟩
end Backend
