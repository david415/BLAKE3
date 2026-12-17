import Rows

/-! Concrete x86-64 `PlatformKernels` adapter. The five extracted methods
    include the single-chunk caller down to `pad_block` and `call`, and
    `parents` down to the batch worker (Rows.lean). `chunks` and that
    worker remain in `Pending`. -/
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
    Blake3_servil_coreTreeKernels.chunk_root k x = chunk_root.chunk_root k.platform x k.key k.flags := by
  simp only [Blake3_servil_coreTreeKernels.chunk_root]

/-- The chunk batch operation, the worker under the parent operation, and
    the services for single-chunk calls. The last premise is vacuous above
    1024 bytes. -/
structure OpenRows (k : K) (stop : Nat) : Prop where
  chunks : ∀ (x : Input) (t : U64) (out : Row), 0 < x.val.length → count x ≤ (width k.platform).val →
    t.val + count x ≤ 2^64 → count x ≤ out.val.length → Flat out →
    ∃ n buf, Blake3_servil_coreTreeKernels.chunks k x t out = ok (n, buf) ∧
      n.val = count x ∧ Filled out buf (singles (domain k) x t.val)
  blocks : Rows.Blocks pending
  single : stop ≤ 1024 → X86Chunk.Laws hot k.platform stop

omit host hot in
/-- The parent operation is the translated Rust over that worker: no
    separate premise about `PlatformKernels::parents`. -/
theorem parents (law : Rows.Blocks pending) (k : K) (xs : List Words) (src out : Row)
    (sv : src.val = xs.map pack) (two : 2 ≤ xs.length) (most : xs.length ≤ 2 * (width k.platform).val)
    (cap : (xs.length + 1) / 2 ≤ out.val.length) (fit : Flat out) :
    ∃ n buf, Blake3_servil_coreTreeKernels.parents k src out = ok (n, buf) ∧
      n.val = (xs.length + 1) / 2 ∧ Filled out buf (layer (domain k) xs) :=
  Rows.parents law k xs src out sv two (by
    have : (width k.platform).val ≤ 32 := by unfold width; cases k.platform <;> decide
    omega) cap fit

theorem serial (native : C1 host) (x : Input) (key : CV) (flags : U8) (p : platform.Platform)
    (openRows : OpenRows ⟨key, flags, p⟩ x.val.length) :
    ∃ out, hash_serial_on x key flags p = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words key) flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  let k : K := ⟨key, flags, p⟩
  have rows : Rows Blake3_servil_coreTreeKernels k (width p) (domain k) x.val.length := {
    chunks := openRows.chunks
    parents := parents openRows.blocks k
    subtree := fun y ahead c out _ _ _ _ _ _ => .inl ⟨out, subtree_none k y ahead c out, rfl⟩
    children := fun y ahead c _ _ _ _ _ => .inl (children_none k y ahead c)
    chunk_root := fun y size small => (chunkArgs k y).trans (X86Chunk.root _ _ _ _ small
      (by rw [size]; exact openRows.single (by omega)))
  }
  have laws : Laws Blake3_servil_coreTreeKernels k (width p) (domain k) x.val.length :=
    ⟨rows, (degree k).1, (degree k).2, parent native k⟩
  obtain ⟨out, run, post⟩ := Walk.hash x laws
  refine ⟨out, ?_, post⟩
  unfold k at run
  rw [hash_serial_on, run, bind_ok]
end

/-- Any byte list as one 64-byte block; a block's own bytes give it back. -/
private def blockOf (l : List U8) : Block :=
  .from (l.take 64 ++ List.replicate (64 - l.length) 0#u8) (by
    rw [List.length_append, List.length_take, List.length_replicate, Checked.lit]; omega)

private theorem blockOf_val (b : Block) : blockOf b.val = b := by
  apply Std.Array.ext
  have l : b.val.length = 64 := by rw [b.property, Checked.lit]
  rw [blockOf, Std.Array.from_val, l, Nat.sub_self, List.replicate_zero, List.append_nil,
    List.take_of_length_le l.le]

/-- An example worker: one compression of each input, read as a block. -/
private def manyOf {N : Usize} (xs : Slice (Std.Array U8 N)) (cv : CV) (f : U8) (out : Slice U8) :
    Result (Slice U8) :=
  if h : 32 * xs.val.length ≤ out.val.length then
    ok (.from (Rows.flat (xs.val.map fun x => Rows.above cv f (blockOf x.val)) ++
      out.val.drop (32 * xs.val.length)) (by
        rw [List.length_append, Rows.flat_length, List.length_map, List.length_drop, Checked.lit]
        have := out.property; omega))
  else fail .panic

private abbrev exampleRows : Pending where
  chunks k := (exampleOps (domain k) (width k.platform)).chunks ()
  many _ xs cv _ _ f _ _ out := manyOf xs cv f out

private theorem manyBlocks (xs : Slice Block) (cv : CV) (f : U8) (out : Slice U8)
    (room : 32 * xs.val.length ≤ out.val.length) :
    ∃ buf, manyOf xs cv f out = ok buf ∧
      buf.val = Rows.flat (xs.val.map (Rows.above cv f)) ++ out.val.drop (32 * xs.val.length) := by
  have same : (xs.val.map fun x => Rows.above cv f (blockOf x.val)) = xs.val.map (Rows.above cv f) :=
    List.map_congr_left (fun x _ => by rw [blockOf_val])
  unfold manyOf
  rw [dite_eq_left room]
  exact ⟨_, rfl, by rw [Slice.from_val, same]⟩

private theorem exampleBlocks : Rows.Blocks exampleRows :=
  fun _ xs cv f out _ room => manyBlocks xs cv f out room

theorem witness (p : platform.Platform) : ∃ (r : Runtime) (b : Pending) (hot : RootCalls),
    @platform.Platform.detect r = ok p ∧ C1 r ∧ ∀ (k : K) (stop : Nat), @OpenRows b hot k stop := by
  let _ : Pending := exampleRows
  let _ : RootCalls := X86Chunk.exampleCalls
  refine ⟨exampleHost p, exampleRows, X86Chunk.exampleCalls, (consistent p).2, (consistent p).1, ?_⟩
  intro k stop
  have h := realized (domain k) (width k.platform) stop (degree k).2
  exact ⟨h.chunks, exampleBlocks, fun _ => X86Chunk.realized _ _⟩
end Backend
