import Backend

/-! The actual `hash_long` arms on AArch64. First check the routing with
    arbitrary lower-service results. No assumption that whole-message
    hashing, the long branch, the serial walk or the root digest works. -/
open Aeneas Aeneas.Std Result actual_api actual_api.throughput Checked OneBlock Walk
namespace HashRoute

private theorem twice :
    2#usize * CHUNK_LEN = ok 2048#usize ∧ Usize.wrapping_mul 2#usize CHUNK_LEN = 2048#usize := by
  obtain ⟨v,pair,val⟩ := Walk.limit 2#usize (by rw [lit,maxDegree,lit]; decide)
  have e : v = 2048#usize := UScalar.eq_of_val_eq (by rw [val,lit,lit])
  rwa [e] at pair

private theorem start : SME2_SIZED_LEN = ok 16384#usize := by
  obtain ⟨v,pair,val⟩ := Walk.limit 16#usize (by rw [lit,maxDegree,lit]; decide)
  have e : v = 16384#usize := UScalar.eq_of_val_eq (by rw [val,lit,lit])
  rw [SME2_SIZED_LEN,pair.1,e]

private theorem indices (l r : Key) :
    (Std.Array.make 2#usize [l,r]).index_usize 0#usize = ok l ∧
    (Std.Array.make 2#usize [l,r]).index_usize 1#usize = ok r := by
  let a := Std.Array.make 2#usize [l,r]
  obtain ⟨_,readL,rfl⟩ := Checked.succeeds (Std.Array.index_usize_spec a 0#usize (by change 0 < 2; decide))
  obtain ⟨_,readR,rfl⟩ := Checked.succeeds (Std.Array.index_usize_spec a 1#usize (by change 1 < 2; decide))
  exact ⟨readL,readR⟩

variable [host : Runtime] [pending : Pending] [hot : RootCalls]

/-- 65 through 1024. The one-block cutoff, detection, key, counter,
    exact count, final block and flags are all checked above the shim. -/
theorem medium (s : TreeHasher) (x : Input) (over : 64 < x.val.length) (le : x.val.length ≤ 1024) :
    s.hash x = Std.bind host.detect fun _ =>
      hot.chunk true ⟨x⟩ (word (ChunkInput.length x)) (ChunkInput.last x) (ChunkInput.used x)
        s.domain.key 0#u64 s.domain.flags 1#u8 10#u8 (Std.Array.repeat 32#usize 0#u8) := by
  have short : x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,le]
  rw [Hot.route,ite_eq_right (not_le.mpr over)]
  simp only [TreeHasher.hash_long,short,↓reduceIte,platform.Platform.detect,
    domain.Domain.impl.key,domain.Domain.impl.flags,bind_ok,Std.lift,
    show CHUNK_END = ok 2#u8 by rw [CHUNK_END]; rfl,
    show ROOT = ok 8#u8 by rw [ROOT]; rfl,show 2#u8 ||| 8#u8 = 10#u8 by decide,
    (ChunkInput.arguments x s.domain.key 0#u64 s.domain.flags 10#u8 _ le).2,Std.bind_pure]

/-- 1025 through 2048. Neither the pair of child CVs nor the parent
    result is presumed correct here. The two slots cannot be reversed. -/
theorem children (s : TreeHasher) (x : Input) (over : 1024 < x.val.length) (le : x.val.length ≤ 2048)
    (l r : Key) (got : hot.pair x s.domain.key 0#u64 s.domain.flags = ok (Std.Array.make 2#usize [l,r])) :
    s.hash x = Std.bind host.detect fun _ => aarch64_parent_compress s.domain.key
      (s.domain.flags ||| 4#u8 ||| 8#u8) l r := by
  have many : ¬ x.len ≤ CHUNK_LEN := by simp [UScalar.le_equiv,CHUNK_LEN,over]
  have two : x.len ≤ 2048#usize := (UScalar.le_equiv ..).mpr le
  rw [Hot.route,ite_eq_right (by omega)]
  simp only [TreeHasher.hash_long,many,↓reduceIte,Std.lift,twice,bind_ok,two,
    domain.Domain.impl.key,domain.Domain.impl.flags,platform.Platform.detect,
    neon_hybrid.hash_two_chunks_unrolled,got,indices l r,
    show PARENT = ok 4#u8 by rw [PARENT]; rfl,show ROOT = ok 8#u8 by rw [ROOT]; rfl,Std.bind_pure]

/-- Above 2048. At exactly 16 KiB the request bit changes to true.
    Pinning names NEON even on an SME2 machine. The Rust return uses
    the platform from the acquired turn. This is not a concurrency law. -/
theorem serial (s : TreeHasher) (x : Input) (over : 2048 < x.val.length)
    (p : platform.Platform) (detected : host.detect = ok p) :
    s.hash x = Std.bind (hot.acquire (if s.on_this_core then .NEON else p)
      (decide (16384 ≤ x.val.length))) fun turn =>
        hash_serial_on x s.domain.key s.domain.flags turn.platform := by
  have many : ¬ x.len ≤ CHUNK_LEN := by
    rw [UScalar.le_equiv,CHUNK_LEN,lit]; change ¬ x.val.length ≤ 1024; omega
  have more : ¬ x.len ≤ 2048#usize := not_le.mpr ((UScalar.lt_equiv ..).mpr over)
  have threshold : x.len ≥ 16384#usize ↔ 16384 ≤ x.val.length := by
    rw [ge_iff_le,UScalar.le_equiv,lit]; rfl
  rw [Hot.route,ite_eq_right (by omega)]
  simp only [TreeHasher.hash_long,many,↓reduceIte,Std.lift,twice,bind_ok,more,
    TreeHasher.turn,start,threshold,TreeHasher.turn_if,selected s p detected,
    platform.Sme2Turn.take,domain.Domain.impl.key,domain.Domain.impl.flags,platform.Sme2Turn.impl.platform]

end HashRoute
