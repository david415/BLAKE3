import Root.Parent
import ChunkKernel

/-! Three methods of the concrete library adapter: degree, parent root
    and the single-chunk root. The four remaining batch methods are
    hypotheses, not axioms or replacements for the generic walk. -/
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

variable [pending : Pending] [hot : RootCalls]

omit host pending in
/-- The domain reaches the ordinary helper unchanged, whether or not
    the kernel meets its contract. -/
theorem chunkArgs (k : K) (x : Input) :
    Blake3_servil_coreTreeKernels.chunk_root k x = hash_one_chunk_root x k.key k.flags := by
  simp only [Blake3_servil_coreTreeKernels.chunk_root]

omit host pending in
/-- The third actual method. Not supplied by the `Pending` parameter. -/
theorem chunk (native : ChunkKernel.Calls hot false) (k : K) (x : Input) (short : x.val.length ≤ 1024) :
    Blake3_servil_coreTreeKernels.chunk_root k x = ok (digest (Walk.chunk (domain k) x 0 0)) := by
  rw [chunkArgs]; exact ChunkKernel.ordinary native x _ _ short

/-- Only the four batch operations remain abstract. The actual Rust serial
    adapter builds PlatformKernels and its emitted trait dictionary invokes the walk. -/
theorem serial (native : C1 host) (x : Input) (key : CV) (flags : U8) (p : platform.Platform)
    (root : x.val.length ≤ 1024 → ChunkKernel.Calls hot false)
    (batch : Batches Blake3_servil_coreTreeKernels ⟨key,flags,p⟩ (width p)
      ⟨words key,flags.val.toUInt32⟩ x.val.length) :
    ∃ out, hash_serial_on x key flags p = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words key) flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  let k : K := ⟨key,flags,p⟩
  have laws : Laws Blake3_servil_coreTreeKernels k (width p) (domain k) x.val.length :=
    ⟨⟨batch,fun y size short => chunk (root (size ▸ short)) k y short⟩,
      (degree k).1,(degree k).2,parent native k⟩
  obtain ⟨out,run,post⟩ := Walk.hash x laws
  refine ⟨out,?_,post⟩
  unfold k at run
  rw [hash_serial_on,run,bind_ok]
end

-- The reference instance supplies only the four open batch operations.
abbrev exampleRows : Pending where
  chunks k := (exampleOps (domain k) (width k.platform)).chunks ()
  parents k := (exampleOps (domain k) (width k.platform)).parents ()
  subtree k := (exampleOps (domain k) (width k.platform)).subtree ()
  children k := (exampleOps (domain k) (width k.platform)).children ()

theorem witness (r : Runtime) (hot : RootCalls) (k : K) (stop : Nat) :
    Batches (@Blake3_servil_coreTreeKernels r exampleRows hot) k (width k.platform) (domain k) stop := by
  have h := realized (domain k) _ stop (degree k).2
  exact ⟨h.chunks,h.parents,h.subtree,h.children⟩
end Backend
