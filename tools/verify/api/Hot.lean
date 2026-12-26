import Public

/-! AArch64 `TreeHasher::hash` on one block. The input and last block
    pointers coincide but the output and key do *not*. This calls the
    unrolled chunk shim, not the in-place shim used by `compress_at`. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked OneBlock
namespace Hot

/-- The one-block case of `hash_chunk_with::<true>` returns eight words
    in little-endian bytes. No padding, root flags, zero counter or public
    method call assumed. The count-one result is independent of the prefix
    pointer token and of the original destination contents. -/
def C1out (r : RootCalls) : Prop :=
  ∀ (ptr : PrefixPtr U8) (b : Block) (n : U8) (cv : CV) (t : U64) (f start last : U8)
    (out : Key), n.val ≤ 64 →
      r.chunk true ptr 1#usize b n cv t f start last out =
        ok (Walk.pack (words (compressed cv b t n.val (f ||| start ||| last).val)))

/-- The count-one contract and in-place contract hold together, even
    when all multi-block requests, pair and atomic services fail. -/
theorem realized (p : platform.Platform) :
    ∃ (r : RootCalls) (h : Runtime), C1out r ∧ C1 h ∧ @platform.Platform.detect h = ok p ∧
      (∀ x k t f, r.pair x k t f = fail .panic) ∧ (∀ q o, r.load q o = fail .panic) ∧
      (∀ q v o, r.store q v o = fail .panic) ∧
      ∀ u ptr blocks b n cv t f start last out, blocks ≠ 1#usize →
        r.chunk u ptr blocks b n cv t f start last out = fail .panic := by
  let calls : RootCalls := {
    pair _ _ _ _ := fail .panic
    load _ _ := fail .panic
    store _ _ _ := fail .panic
    chunk u _ blocks b n cv t f start last _ :=
      if u ∧ blocks = 1#usize ∧ n.val ≤ 64 then
        ok (Walk.pack (words (compressed cv b t n.val (f ||| start ||| last).val)))
      else fail .panic }
  refine ⟨calls,exampleHost p,?_,(consistent p).1,(consistent p).2,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  · intro ptr b n cv t f start last out hn
    simp +instances only [calls,hn,and_self,↓reduceIte]
  · intro u ptr blocks b n cv t f start last out many
    simp +instances [calls,many]

def padded (x : S U8) (h : x.val.length ≤ 64) : Block :=
  .from (x.val ++ List.replicate (64-x.val.length) 0#u8) (by
    rw [List.length_append,List.length_replicate,lit]; omega)

def token (b : Block) : PrefixPtr U8 := ⟨b.to_slice⟩

private theorem ptr (b : Block) : core.slice.Slice.as_ptr b.to_slice = ok (token b) := rfl

theorem full (x : S U8) (h : x.val.length ≤ 64) (len : x.len = 64#usize) :
    core.array.TryFromSharedArraySlice.try_from 64#usize x = ok (.Ok (padded x h)) := by
  have e : x.val.length = 64 := congrArg UScalar.val len
  simp only [core.array.TryFromSharedArraySlice.try_from,len,↓reduceDIte]
  apply congrArg ok; apply congrArg core.result.Result.Ok; apply Std.Array.ext
  simp only [padded,Std.Array.from_val,e,Nat.sub_self,List.replicate_zero,List.append_nil]

variable [hot : RootCalls]

/-- The actual handoff, even if the callee fails. Exactly 64 bytes take
    the shared array path; shorter inputs (including 0) take the mutable
    loan on a fresh block. In both cases the length is the unpadded one. -/
theorem arguments (x : S U8) (cv : CV) (f : U8) (h : x.val.length ≤ 64) :
    hash_one_block_root x cv f = hot.chunk true (token (padded x h)) 1#usize (padded x h)
      (word x.len.val) cv 0#u64 f 1#u8 10#u8 (Std.Array.repeat 32#usize 0#u8) := by
  have hx : x.len ≤ BLOCK_LEN := by simp [UScalar.le_equiv,BLOCK_LEN,h]
  have n := narrow x.len (by simpa using h)
  simp only [hash_one_block_root,one_block_root,hx,massert,↓reduceIte,bind_ok,Std.lift,ptr,n,core.result.Result.expect,
    show CHUNK_START = ok 1#u8 by rw [CHUNK_START]; rfl,
    show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl,
    show ROOT = ok 8#u8 by rw [ROOT]; rfl,show 2#u8 ||| 8#u8 = 10#u8 by decide,
    neon_hybrid.hash_chunk_with,Std.bind_pure]
  by_cases eq : x.len = 64#usize
  · rw [full x h eq,bind_ok]
  · obtain ⟨s,back,view,cp,pad⟩ := buffer x h
    have endBlock : back x = padded x h := by
      apply Std.Array.ext; rw [padded,Std.Array.from_val,pad]
    unfold emptyBlock at view
    simp only [core.array.TryFromSharedArraySlice.try_from,eq,↓reduceDIte,view,bind_ok,
      uncurry_apply_pair,cp,endBlock]

/-- This limit is enforced by the private helper itself in both profiles.
    `TreeHasher::hash` uses its *other* branch above this length. -/
theorem too_long (x : S U8) (cv : CV) (f : U8) (h : 64 < x.val.length) :
    hash_one_block_root x cv f = fail .assertionFailure := by
  have hx : ¬ x.len ≤ BLOCK_LEN := by simp [UScalar.le_equiv,BLOCK_LEN,h]
  simp only [hash_one_block_root,hx,massert,↓reduceIte,bind_fail]

variable [host : Runtime] [pending : Pending]

/-- Detection and the long-worker response are arbitrary here. -/
theorem route (s : TreeHasher) (x : S U8) : s.hash x =
    if x.val.length ≤ 64 then
      Std.bind platform.Platform.detect (fun _ => hash_one_block_root x s.domain.key s.domain.flags)
    else s.hash_long x := by
  have e : x.len ≤ BLOCK_LEN ↔ x.val.length ≤ 64 := by rw [UScalar.le_equiv,BLOCK_LEN]; rfl
  simp only [TreeHasher.hash,e,domain.Domain.impl.key,domain.Domain.impl.flags,bind_ok]

omit hot host pending in
private theorem startEnd (f : U8) : f ||| 1#u8 ||| 10#u8 = OneBlock.root f := by
  apply UScalar.eq_of_val_eq
  simp only [OneBlock.root,UScalar.val_or,Nat.or_assoc]
  rfl

omit host pending in
theorem single (native : C1out hot) (x : S U8) (cv : CV) (f : U8) (h : x.val.length ≤ 64) :
    ∃ out, hash_one_block_root x cv f = ok out ∧
      out.val.map byte = root32 (words cv) f.val.toUInt32 (bytes x.val) 0 := by
  have n : (word x.len.val : U8).val = x.val.length := by
    change (word x.val.length : U8).val = _
    exact wval (by rw [UScalarTy.U8_numBits_eq]; omega)
  rw [arguments x cv f h,native _ _ _ _ _ _ _ _ _ (by rw [n]; exact h)]
  refine ⟨_,rfl,?_⟩
  rw [Walk.packed,compressed,words_rust,padded,Std.Array.from_val,zeroPad,n,
      startEnd,OneBlock.flags,lit,root32,size]; rfl

/-- C2SP on 0..=64 for every existing receiver. No cold, tree or
    in-place compression contract is used. -/
theorem hash (ready : Ready host) (native : C1out hot) (s : TreeHasher) (x : S U8)
    (h : x.val.length ≤ 64) :
    ∃ out, s.hash x = ok out ∧ out.val.map byte =
      (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) 32).data.toList := by
  obtain ⟨p,hp⟩ := ready
  obtain ⟨out,run,post⟩ := single native x s.domain.key s.domain.flags h
  refine ⟨out,?_,?_⟩
  · rw [route,ite_eq_left h,hp,bind_ok,run]
  · rw [post]; exact (window _ _ _ 0 (by simpa using h) (by decide)).2

/-- Equality of the complete outputs of the two different Rust paths.
    At counter zero the packed API and the hot hash are interchangeable
    under their *separate* native contracts, including on a full block. -/
theorem same (ready : Ready host) (unrolled : C1out hot) (packed : C1 host) (short : Short host)
    (s : TreeHasher) (x : S U8) (h : x.val.length ≤ 64) :
    s.hash x = Std.bind s.compressor (fun c => c.compress_at x 0#u64) := by
  obtain ⟨a,run,post⟩ := single unrolled x s.domain.key s.domain.flags h
  obtain ⟨b,other,value⟩ := compress_at ready packed short ⟨s.domain, s.on_this_core⟩ x 0#u64 h
  obtain ⟨p,hp⟩ := ready
  rw [route,ite_eq_left h,hp,bind_ok,run,TreeHasher.compressor,bind_ok,other]
  apply congrArg ok; apply Std.Array.ext
  apply (List.map_injective_iff.mpr (show Function.Injective byte from
    fun a b e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
  rw [post,value]; rfl

/-- Actual methods from construction to the digest byte accessor. -/
noncomputable def call (m : Mode) (own : Bool) (x : S U8) : Result (List UInt8) := do
  let s ← TreeHasher.new m
  let s ← if own then TreeHasher.impl.on_this_core s else ok s
  let v ← s.hash x
  let out ← Hash.as_bytes v
  ok (out.val.map byte)

variable {m : Mode} {k : KeyWords} {f : UInt32}

/-- Set up and observe the call without assuming that hashing succeeds. -/
theorem receiver (mode : DomainOf host m k f) (own : Bool) (x : S U8) :
    ∃ s : TreeHasher, s.on_this_core = own ∧ words s.domain.key = k ∧ s.domain.flags.val.toUInt32 = f ∧
      call m own x = Std.bind (s.hash x) (fun out => ok (out.val.map byte)) := by
  obtain ⟨d,init,keys,flags⟩ := setup mode
  have core : (if own then TreeHasher.impl.on_this_core ⟨d,false⟩ else ok ⟨d,false⟩) = ok ⟨d,own⟩ := by
    cases own <;> rfl
  refine ⟨⟨d,own⟩,rfl,keys,flags,?_⟩
  simp only [call,init,core,bind_ok,Hash.as_bytes]

/-- Raw context strings need a separate observation of `context_key`.
    Keyed mode needs just the supplied 32 bytes. -/
theorem configured (ready : Ready host) (native : C1out hot)
    (mode : DomainOf host m k f) (own : Bool) (x : S U8) (h : x.val.length ≤ 64) :
    call m own x = ok (Blake3.blake3 k f (bytes x.val) 32).data.toList := by
  obtain ⟨s,_,keys,flags,use⟩ := receiver mode own x
  obtain ⟨v,run,post⟩ := hash ready native s x h
  rw [use,run,bind_ok,post,keys,flags]

end Hot
