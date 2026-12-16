import Root.Parent

/-! Concrete x86-64 `PlatformKernels` adapter: proves **four of seven** methods
    directly (`degree` across `SSE41`/`AVX2`/`AVX512`, `parent_root`,
    unconditional `subtree = None`, and unconditional `children = None`),
    and checks the argument handoff in `chunk_root`. Only `chunks` and
    `parents` are in `Pending`. -/
open Aeneas Aeneas.Std Result actual_api OneBlock Walk
namespace Backend
open tree.PlatformKernels.Insts

abbrev K := tree.PlatformKernels

def width (p : platform.Platform) : Usize := match p with
  | .SSE41 => 4#usize
  | .AVX2 => 8#usize
  | .AVX512 => 32#usize

def domain (k : K) : Walk.Domain := ⟨words k.key, k.flags.val.toUInt32⟩

/-- Valid SIMD degree across all three x86-64 platforms: 4 (SSE4.1), 8 (AVX2),
    and 32 (AVX-512). -/
theorem degree (k : K) :
    Blake3_servil_coreTreeKernels.degree k = ok (width k.platform) ∧ Degree (width k.platform).val := by
  unfold Blake3_servil_coreTreeKernels.degree platform.Platform.simd_degree
  cases k.platform
  · exact ⟨rfl, by decide, by decide, 2, rfl⟩
  · exact ⟨rfl, by decide, by decide, 3, rfl⟩
  · exact ⟨rfl, by decide, by decide, 5, rfl⟩

/-- `PlatformKernels::subtree` unconditionally declines on x86-64 (zero native premises). -/
theorem subtree_none (k : K) (x : Input) (ahead : Usize) (c : U64) (out : Slice Digest) :
    Blake3_servil_coreTreeKernels.subtree k x ahead c out = ok (none, out) := rfl

/-- `PlatformKernels::children` unconditionally declines on x86-64 (zero native premises). -/
theorem children_none (k : K) (x : Input) (ahead : Usize) (c : U64) :
    Blake3_servil_coreTreeKernels.children k x ahead c = ok none := rfl

section
variable [host : Runtime]

private theorem parentArgs (k : K) (x y : Digest) :
    Blake3_servil_coreTreeKernels.parent_root k (Std.Array.make 2#usize [x, y]) = (do
      let cv ← k.platform.compress_in_place k.key (Top.joined x y) 64#u8 0#u64 (k.flags ||| 4#u8 ||| 8#u8)
      hasher.le_bytes cv) := by
  simp only [Blake3_servil_coreTreeKernels.parent_root, Std.lift, bind_ok, Top.flatten, Top.view,
    core.result.Result.expect, Top.length, core.result.Result.unwrap,
    show PARENT = ok 4#u8 by rw [PARENT]; rfl, show ROOT = ok 8#u8 by rw [ROOT]; rfl]

theorem parent (native : C1 host) (k : K) (x y : Words) :
    Blake3_servil_coreTreeKernels.parent_root k (pairBytes x y) =
      ok (digest (Blake3.parentNode (domain k).key (domain k).mode x y)) := by
  have call : k.platform.compress_in_place k.key (Top.joined (pack x) (pack y)) 64#u8 0#u64
      (k.flags ||| 4#u8 ||| 8#u8) =
      ok (compressed k.key (Top.joined (pack x) (pack y)) 0#u64 64 (k.flags ||| 4#u8 ||| 8#u8).val) :=
    compress_ok native k.platform k.key _ 64#u8 0#u64 _ (by decide) (fun h => absurd h (by decide))
  rw [pairBytes, parentArgs, call, bind_ok, Top.encode, compressed, words_rust, Top.blockWords, Top.flags]
  rfl

variable [pending : Pending] [hot : RootCalls]

omit host pending in
theorem chunkArgs (k : K) (x : Input) :
    Blake3_servil_coreTreeKernels.chunk_root k x = hot.chunk k.platform x k.key k.flags := by
  simp only [Blake3_servil_coreTreeKernels.chunk_root, chunk_root.chunk_root]

/-- Two row operations and the single-chunk worker, never a hash of
    a multi-chunk input. The last premise is vacuous above 1024 bytes. -/
structure OpenRows (k : K) (stop : Nat) : Prop where
  chunks : ∀ (x : Input) (t : U64) (out : Row), 0 < x.val.length → count x ≤ (width k.platform).val →
    t.val + count x ≤ 2^64 → count x ≤ out.val.length →
    ∃ n buf, Blake3_servil_coreTreeKernels.chunks k x t out = ok (n, buf) ∧
      n.val = count x ∧ Filled out buf (singles (domain k) x t.val)
  parents : ∀ (xs : List Words) (src out : Row), src.val = xs.map pack →
    2 ≤ xs.length → xs.length ≤ 2 * (width k.platform).val → (xs.length + 1) / 2 ≤ out.val.length →
    ∃ n buf, Blake3_servil_coreTreeKernels.parents k src out = ok (n, buf) ∧
      n.val = (xs.length + 1) / 2 ∧ Filled out buf (layer (domain k) xs)
  chunk_root : ∀ (x : Input), x.val.length = stop → x.val.length ≤ 1024 →
    hot.chunk k.platform x k.key k.flags = ok (digest (chunk (domain k) x 0 0))

theorem serial (native : C1 host) (x : Input) (key : CV) (flags : U8) (p : platform.Platform)
    (openRows : OpenRows ⟨key, flags, p⟩ x.val.length) :
    ∃ out, hash_serial_on x key flags p = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words key) flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  let k : K := ⟨key, flags, p⟩
  have rows : Rows Blake3_servil_coreTreeKernels k (width p) (domain k) x.val.length := {
    chunks := openRows.chunks
    parents := openRows.parents
    subtree := fun y ahead c out _ _ _ _ _ _ => .inl ⟨out, subtree_none k y ahead c out, rfl⟩
    children := fun y ahead c _ _ _ _ _ => .inl (children_none k y ahead c)
    chunk_root := fun y size small => (chunkArgs k y).trans (openRows.chunk_root y size small)
  }
  have laws : Laws Blake3_servil_coreTreeKernels k (width p) (domain k) x.val.length :=
    ⟨rows, (degree k).1, (degree k).2, parent native k⟩
  obtain ⟨out, run, post⟩ := Walk.hash x laws
  refine ⟨out, ?_, post⟩
  unfold k at run
  rw [hash_serial_on, run, bind_ok]
end

private abbrev exampleRows : Pending where
  chunks k := (exampleOps (domain k) (width k.platform)).chunks ()
  parents k := (exampleOps (domain k) (width k.platform)).parents ()

private abbrev exampleRoot : RootCalls where
  chunk _ x key f := ok (digest (chunk ⟨words key, f.val.toUInt32⟩ x 0 0))

theorem witness (p : platform.Platform) : ∃ (r : Runtime) (b : Pending) (hot : RootCalls),
    r.detect = ok p ∧ C1 r ∧ ∀ (k : K) (stop : Nat), @OpenRows b hot k stop := by
  let _ : Pending := exampleRows
  let _ : RootCalls := exampleRoot
  refine ⟨exampleHost p, exampleRows, exampleRoot, rfl, (consistent p).1, ?_⟩
  intro k stop
  have h := realized (domain k) (width k.platform) stop (degree k).2
  exact ⟨h.chunks, h.parents, h.chunk_root⟩
end Backend
