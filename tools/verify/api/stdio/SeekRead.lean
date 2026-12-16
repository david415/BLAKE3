import Seek
import WrappersAndIo

/-! Arbitrary finite histories of real `Seek` and `Read` calls. Derive
    the whole requested window from C2SP rather than assuming independent
    evaluations for different lengths agree. No prefix allocation in Rust. -/
open Aeneas Aeneas.Std Result threads_std
namespace StdioVerify.Seek

abbrev Hasher := wrappers.Hasher

def output (h : Hasher) (n : Nat) :=
  (Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) n).data.toList

private def words (root : Blake3.Node) (i : Nat) :=
  (Blake3.BLAKE3_COMPRESS root.h root.m i.toUInt64 root.len (root.flags ||| Blake3.ROOT)).toList

private def blocks (root : Blake3.Node) (n : Nat) :=
  (Blake3.bytesLE ((List.range n).map (words root)).flatten).data.toList

private theorem length_blocks (root : Blake3.Node) (n : Nat) : (blocks root n).length = 64 * n := by
  have len : ((List.range n).map (words root)).flatten.length = 16 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,List.length_append,ih]
      simp [words,Nat.mul_succ]
  unfold blocks
  change (Blake3.bytesLE _).size = _
  rw [bytesLE_size,len]; omega

private theorem via_root (h : Hasher) : ∃ r, ∀ n, output h n = (blocks r ((n+63)/64)).take n := by
  have take (root : Blake3.Node) (n : Nat) :
      (Blake3.output root n).data.toList = (blocks root ((n+63)/64)).take n := by
    simp only [Blake3.output,blocks,ByteArray.data_extract,Array.toList_extract,
      List.extract_eq_take_drop,Nat.sub_zero,List.drop_zero]
    rfl
  unfold output Blake3.blake3
  exact ⟨_,take _⟩

theorem stream_length (h : Hasher) (n : Nat) : (output h n).length = n := by
  obtain ⟨r,h⟩ := via_root h
  rw [h,List.length_take,length_blocks]; omega

theorem stream_prefix (h : Hasher) (a b : Nat) (le : a ≤ b) : (output h b).take a = output h a := by
  obtain ⟨root,out⟩ := via_root h
  rw [out,out,List.take_take,Nat.min_eq_left le]
  have split : (b+63)/64 = (a+63)/64 + ((b+63)/64 - (a+63)/64) := by omega
  have size := length_blocks root ((a+63)/64)
  conv => lhs; rw [split]
  simp only [blocks,Blake3.bytesLE,List.toList_toArray,List.range_add,List.map_append,
    List.flatten_append,List.flatMap_append] at size ⊢
  apply List.take_append_of_le_length; omega

def Matches (h : Hasher) (r : Reader) : Prop :=
  ∀ i : Nat, r.stream i =
    (Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) (i+1)).get! i

private theorem elem (h : Hasher) (r : Reader) (same : Matches h r) (n i : Nat) (lt : i < n) :
    r.stream i = (output h n)[i]'(by rwa [stream_length]) := by
  have atByte : r.stream i = (output h (i+1))[i]! := by
    rw [same]
    simp [output,ByteArray.get!,Array.getElem!_eq_getD,List.getElem!_eq_getElem?_getD]
  rw [atByte,← stream_prefix h (i+1) n lt,getElem!_pos]
  · rw [List.getElem_take]
  · rw [List.length_take,stream_length]; omega

/-- A cursor indexes one consistent C2SP output. The contract uses the
    last byte of an `(i+1)`-byte output; this states the contiguous slice. -/
theorem window (h : Hasher) (r : Reader) (same : Matches h r) (start n : Nat) :
    (List.range n).map (fun i => u8of (r.stream (start + i))) =
      ((output h (start+n)).drop start).map u8of := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_map,List.length_range,List.length_drop,stream_length]; omega
  · intro i hi _
    rw [List.length_map,List.length_range] at hi
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_drop,
        elem h r same (start+n) (start+i) (by omega)]

inductive Request where
  | seekTo (q : From)
  | read (buf : Slice U8)

inductive Event where
  | sought (answer : Reply)
  | received (n : Nat) (buf : List U8)
  | error (e : core.io.error.Error) (buf : List U8)

variable [rt : StdioRuntime]

/-- A caller continuing after an error with the actual returned state. -/
def issue (r : Reader) : Request → Result (Event × Reader)
  | .seekTo q => Std.bind (seek r q) fun (z,t) => ok (.sought z,t)
  | .read b => Std.bind (wrappers.OutputReader.Insts.AllocIoReadRead.read r b) fun (z,t,x) =>
    match z with
    | .Ok n => ok (.received n.val x.val,t)
    | .Err e => ok (.error e x.val,t)

def play (r : Reader) : List Request → Result (List Event × Reader)
  | [] => ok ([],r)
  | req :: more => Std.bind (issue r req) fun (e,t) =>
    Std.bind (play t more) fun (events,last) => ok (e::events,last)

/-- Reference behavior uses only the mathematical seek rule and C2SP.
    A short read preserves every previous byte in the unused suffix. -/
def predict (h : Hasher) (p : U64) : Request → Event × U64
  | .seekTo q => (.sought (answer p q),after p q)
  | .read b =>
    let n := min b.val.length (limit - p.val)
    let data := ((output h (p.val+n)).drop p.val).map u8of
    (.received n (data ++ b.val.drop n),clip (p.val+n))

def plan (h : Hasher) (p : U64) : List Request → List Event × U64
  | [] => ([],p)
  | req :: more =>
    let (event,pos) := predict h p req
    let (events,last) := plan h pos more
    (event::events,last)

theorem one (hc : StdioContract rt) (setter : Sets rt) (h : Hasher) (r : Reader)
    (same : Matches h r) (req : Request) :
    ∃ t, issue r req = ok ((predict h r.pos req).1,t) ∧
      t.pos = (predict h r.pos req).2 ∧ t.stream = r.stream := by
  cases req with
  | seekTo q =>
    refine ⟨{r with pos := after r.pos q},?_,rfl,rfl⟩
    simp only [issue,cursor hc.xof_position_exact setter,bind_ok,predict]
  | read b =>
    obtain ⟨k,t,x,read,len,stream,pos,data⟩ := output_reader_read_exact hc r b
    rw [window h r same] at data
    refine ⟨t,?_,?_,stream⟩
    · simp only [issue,read,bind_ok,predict,len,data,limit]
    · apply UScalar.eq_of_val_eq
      simp only [predict,clip_val,limit,pos]
      have := r.pos.hBounds; rw [UScalarTy.U64_numBits_eq] at this; omega

/-- Seeking to or past the limit then reading returns a zero count and
    leaves even a nonempty buffer untouched, not bytes from offset zero. -/
theorem at_eof (hc : StdioContract rt) (setter : Sets rt) (r : Reader) (d : I64)
    (high : (limit : Int) ≤ (r.pos.val : Int) + d.val) (b : Slice U8) :
    let top := { r with pos := core.num.U64.MAX }
    seek r (.Current d) = ok (.Ok core.num.U64.MAX,top) ∧
    ∃ last out, wrappers.OutputReader.Insts.AllocIoReadRead.read top b = ok (.Ok 0#usize,last,out) ∧
      last.pos = core.num.U64.MAX ∧ out.val = b.val := by
  intro top
  exact ⟨clamped hc.xof_position_exact setter r d high,output_reader_read_eof_zero hc top b rfl⟩

/-- Includes repeated reads, backwards seeks, overflow clamping, and
    further reads on the unchanged cursor after a refused seek. -/
theorem history (hc : StdioContract rt) (setter : Sets rt) (h : Hasher) (r : Reader)
    (same : Matches h r) (requests : List Request) :
    ∃ last, play r requests = ok ((plan h r.pos requests).1,last) ∧
      last.pos = (plan h r.pos requests).2 ∧ last.stream = r.stream := by
  induction requests generalizing r with
  | nil => exact ⟨r,rfl,rfl,rfl⟩
  | cons req more ih =>
    obtain ⟨t,first,pos,stream⟩ := one hc setter h r same req
    have valid : Matches h t := by intro i; rw [stream,same]
    obtain ⟨last,rest,final,keep⟩ := ih t valid
    rw [pos] at rest final
    refine ⟨last,?_,final,keep.trans stream⟩
    simp only [play,first,bind_ok,rest,plan]

/-- From the actual `finalize_xof` wrapper through any finite script.
    The expected bytes come from the full C2SP output of this hasher,
    not an assumed window service. -/
theorem finalized (hc : StdioContract rt) (setter : Sets rt) (h : Hasher) (hp : h.poisoned = false)
    (requests : List Request) :
    ∃ r last, wrappers.Hasher.finalize_xof h = ok r ∧ r.pos = 0#u64 ∧
      play r requests = ok ((plan h 0#u64 requests).1,last) ∧
      last.pos = (plan h 0#u64 requests).2 ∧ Matches h last := by
  obtain ⟨r,final,zero,stream⟩ := hasher_finalize_xof_c2sp hc h hp
  obtain ⟨last,run,pos,keep⟩ := history hc setter h r stream requests
  rw [zero] at run pos
  exact ⟨r,last,final,zero,run,pos,fun i => by rw [keep,stream]⟩

end StdioVerify.Seek
