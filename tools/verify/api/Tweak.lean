import HashAll

/-! Per-lane correctness of `Compressor::compress_many_at` (32-byte digests) and
    `Compressor::compress_many_at_trunc16` (16-byte truncated digests).
    The vector prefix (`Tweak.Groups`) and SME2 turn availability
    (`HashAll.Available`) are the external assumptions; the range, indexing,
    scalar compression and slice writeback in the remainder are extracted Rust. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api actual_api.throughput Checked OneBlock
namespace Tweak

abbrev Inputs (n : Usize) := S (A U8 n)
abbrev Outputs := S (A U8 16#usize)
abbrev Outputs32 := S (A U8 32#usize)

def Width (n : Usize) : Prop := n = 16#usize ∨ n = 32#usize ∨ n = 64#usize
def OutWidth (w : Usize) : Prop := w = 16#usize ∨ w = 32#usize

/-- The first `count` lanes exist and contain the first `w` bytes of the
    C2SP root compression at the original lane's full 64-bit counter. -/
def PrefixOut {n w : Usize} (xs : Inputs n) (ts : S U64) (cv : CV) (f : U8)
    (ys : S (A U8 w)) (count : Nat) : Prop :=
  ∀ i : Nat, i < count → ∃ x t y,
    xs.val[i]? = some x ∧ ts.val[i]? = some t ∧ ys.val[i]? = some y ∧
    y.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take w.val

/-- The first `count` lanes exist and contain the first 16 bytes of the
    C2SP root compression at the original lane's full 64-bit counter. -/
abbrev Prefix {n : Usize} (xs : Inputs n) (ts : S U64) (cv : CV) (f : U8)
    (ys : Outputs) (count : Nat) : Prop :=
  PrefixOut xs ts cv f ys count

/-- `hash_packed_tweak_groups` owes a bounded prefix of the original row
    on correctly flattened input, for both 16- and 32-byte outputs. No
    condition on unwritten lanes. -/
def Groups (g : TweakGroups) : Prop :=
  ∀ {n w : Usize} (xs : Inputs n) (ts : S U64) (cv : CV) (f : U8)
    (ys : S (A U8 w)) (p : platform.Platform) (flat : S U8),
    Width n → OutWidth w → xs.val.length = ys.val.length → ts.val.length = ys.val.length →
    ys.val.length ≠ 0 → flat.val = xs.val.flatMap Std.Array.val →
    ∃ k zs, g.run flat n ts cv f ys p = ok (k, zs) ∧
      k.val ≤ ys.val.length ∧ zs.val.length = ys.val.length ∧ PrefixOut xs ts cv f zs k.val

/-- A prefix implementation can always leave the entire row to the scalar loop. -/
theorem realized : ∃ g, Groups g := by
  refine ⟨{ run := fun _ _ _ _ _ ys _ => ok (0#usize, ys) }, ?_⟩
  intro n w xs ts cv f ys p flat _ _ _ _ _ _
  exact ⟨0#usize, ys, rfl, Nat.zero_le _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

variable {n w : Usize} {xs : Inputs n} {ts : S U64} {cv : CV} {f : U8}

private theorem extend (ys : S (A U8 w)) (i : Usize) (hi : i.val < ys.val.length)
    (pref : PrefixOut xs ts cv f ys i.val) (x : A U8 n) (t : U64) (y : A U8 w)
    (hx : xs.val[i.val]? = some x) (ht : ts.val[i.val]? = some t)
    (hy : y.val.map byte = (root32 (words cv) f.val.toUInt32 (bytes x.val) t.val.toUInt64).take w.val) :
    PrefixOut xs ts cv f (ys.set i y) (i.val + 1) := by
  intro j hj
  by_cases eq : j = i.val
  · subst j
    exact ⟨x,t,y,hx,ht,by simp [Slice.set, Slice.setAtNat, hi],hy⟩
  · obtain ⟨a,b,c,ha,hb,hc,h⟩ := pref j (by omega)
    exact ⟨a,b,c,ha,hb,by simpa [Slice.set, Slice.setAtNat, List.getElem?_set, eq, Ne.symm eq] using hc,h⟩

variable [host : Runtime]

/-- Induction on the length of the unprocessed suffix, polymorphic over both
    16- and 32-byte outputs. The prefix can be empty, already complete, or end
    at any intermediate lane. -/
theorem finish (native : C1 host) (short : Short host) (width : Width n) (outWidth : OutWidth w) (p : platform.Platform)
    (ys : S (A U8 w)) (i stop : Usize) (lim : i.val ≤ stop.val)
    (nx : xs.val.length = stop.val) (nt : ts.val.length = stop.val)
    (ny : ys.val.length = stop.val) (pref : PrefixOut xs ts cv f ys i.val) :
    ∃ zs, ffi_packed.compress_many_at_on_loop ⟨i,stop⟩ xs ts cv f ys p = ok zs ∧
      zs.val.length = stop.val ∧ PrefixOut xs ts cv f zs stop.val := by
  by_cases more : i.val < stop.val
  · obtain ⟨⟨opt,⟨j,last⟩⟩,next,hopt,hj,hl⟩ := succeeds
      (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i,stop⟩ more)
    change opt = some i at hopt
    change last = stop at hl
    change j.val = i.val + 1 at hj
    subst opt; subst last
    have ix : i.val < xs.val.length := by omega
    have it : i.val < ts.val.length := by omega
    have iy : i.val < ys.val.length := by omega
    let x := xs.val[i.val]
    let t := ts.val[i.val]
    have gx : xs.val[i.val]? = some x := List.getElem?_eq_getElem ix
    have gt : ts.val[i.val]? = some t := List.getElem?_eq_getElem it
    have readx : Slice.index_usize xs i = ok x := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, gx]
    have readt : Slice.index_usize ts i = ok t := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, gt]
    have size : x.to_slice.val.length ≤ 64 := by
      rw [Std.Array.val_to_slice, x.property]
      rcases width with h | h | h <;> rw [h,lit] <;> decide
    obtain ⟨y,compress,hy⟩ := scalar native short w x.to_slice t cv f p outWidth size
    rw [Std.Array.val_to_slice] at hy
    obtain ⟨out,write,rfl⟩ := succeeds (Slice.update_spec ys i y iy)
    have step : ffi_packed.compress_many_at_on_loop.body xs ts cv f p ⟨i,stop⟩ ys =
        ok (cont (⟨j,stop⟩, ys.set i y)) := by
      simp only [ffi_packed.compress_many_at_on_loop.body, next, bind_ok, uncurry_apply_pair,
        readx, Std.lift, readt, compress, write]
    obtain ⟨zs,run,len,post⟩ := finish native short width outWidth p (ys.set i y) j stop (by omega) nx nt
      (by simp [Slice.set, Slice.setAtNat, ny]) (by rw [hj]; exact extend ys i iy pref x t y gx gt hy)
    refine ⟨zs,?_,len,post⟩
    unfold ffi_packed.compress_many_at_on_loop
    rw [loop.eq_1]; simp only [step,bind_ok]; exact run
  · obtain ⟨⟨opt,iter⟩,next,hopt,hi⟩ := succeeds
      (core.iter.range.IteratorRange.next_Usize_none_spec ⟨i,stop⟩ (Nat.le_of_not_gt more))
    subst opt; subst iter
    refine ⟨ys,?_,ny,by rwa [show stop.val = i.val by omega]⟩
    unfold ffi_packed.compress_many_at_on_loop
    rw [loop.eq_1]; simp only [ffi_packed.compress_many_at_on_loop.body, next, bind_ok, uncurry_apply_pair]
termination_by stop.val - i.val
decreasing_by omega

variable [g : TweakGroups] [hot : RootCalls]

omit host g hot in
private theorem allowed (width : Width n) :
    ((n = 16#usize) || ((n = 32#usize) || (n = 64#usize))) = true := by
  rcases width with h | h | h <;> simp [h]

omit hot in
/-- Invalid widths are rejected during Rust const evaluation. No premise on
    the vector worker, the scalar kernel, or initialized detection. -/
theorem bad_width (xs : Inputs n) (ts : S U64) (cv : CV) (f : U8) (ys : Outputs)
    (p : platform.Platform) (bad : ¬ Width n) :
    ffi_packed.compress_many_at_on xs ts cv f ys p = fail .assertionFailure := by
  simp only [Width, not_or] at bad
  simp [ffi_packed.compress_many_at_on, massert, bad.1, bad.2.1, bad.2.2]

/-- The two length checks precede both the empty shortcut and the workers. -/
theorem mismatch (startup : Ready host) (turns : HashAll.Available hot) (s : Compressor) (xs : Inputs n) (ts : S U64)
    (ys : Outputs) (width : Width n)
    (bad : xs.val.length ≠ ys.val.length ∨ ts.val.length ≠ ys.val.length) :
    s.compress_many_at_trunc16 xs ts ys = fail .panic := by
  obtain ⟨p,hp⟩ := startup
  obtain ⟨turn,taken⟩ := turns (if s.on_this_core then platform.Platform.NEON else p) (ys.len >= SME2_SIZED_BATCH)
  have guards : xs.len ≠ ys.len ∨ ts.len ≠ ys.len := by
    rcases bad with hx | ht
    · exact .inl (fun h => hx (congrArg UScalar.val h))
    · exact .inr (fun h => ht (congrArg UScalar.val h))
  simp only [Compressor.compress_many_at_trunc16,Compressor.turn_if,domain.Domain.impl.key,
    domain.Domain.impl.flags,selected_compressor s p hp,taken,platform.Sme2Turn.impl.platform,bind_ok,
    ffi_packed.compress_many_at_on,allowed width,massert,decide_true, Bool.true_or, ↓reduceIte]
  by_cases h : xs.len = ys.len
  · have ne := guards.resolve_left (not_not.mpr h)
    simp only [h, ne, ↓reduceIte, core.fmt.Arguments.from_str, core.fmt.Arguments, bind_ok]
  · simp only [h, ↓reduceIte, core.fmt.Arguments.from_str, core.fmt.Arguments, bind_ok]

/-- All lanes of the public method, including the empty row. Flattening must
    fit in usize, as it does for the represented Rust slices of these widths.
    The scalar suffix needs only the already used one-block contract. -/
theorem many (startup : Ready host) (turns : HashAll.Available hot) (native : C1 host) (short : Short host) (prefixes : Groups g)
    (s : Compressor) (xs : Inputs n) (ts : S U64) (ys : Outputs) (width : Width n)
    (nx : xs.val.length = ys.val.length) (nt : ts.val.length = ys.val.length)
    (fits : (xs.val.flatMap Std.Array.val).length ≤ Usize.max) :
    ∃ zs, s.compress_many_at_trunc16 xs ts ys = ok zs ∧ zs.val.length = xs.val.length ∧
      Prefix xs ts s.domain.key s.domain.flags zs xs.val.length := by
  obtain ⟨p,hp⟩ := startup
  obtain ⟨turn,taken⟩ := turns (if s.on_this_core then platform.Platform.NEON else p) (ys.len >= SME2_SIZED_BATCH)
  have gx : xs.len = ys.len := UScalar.eq_of_val_eq nx
  have gt : ts.len = ys.len := UScalar.eq_of_val_eq nt
  simp only [Compressor.compress_many_at_trunc16,Compressor.turn_if,domain.Domain.impl.key,
    domain.Domain.impl.flags,selected_compressor s p hp,taken,platform.Sme2Turn.impl.platform,bind_ok,
    ffi_packed.compress_many_at_on,allowed width,massert,decide_true, Bool.true_or, gx,gt,↓reduceIte]
  by_cases emp : ys.val.length = 0
  · refine ⟨ys,?_,nx.symm,fun i hi => by omega⟩
    simp [core.slice.Slice.is_empty, Slice.length, emp]
  · let flat : S U8 := .from (xs.val.flatMap Std.Array.val) fits
    have flatten : core.slice.SliceArray.as_flattened xs = ok flat := by
      simp only [core.slice.SliceArray.as_flattened, fits, ↓reduceDIte, flat]
    obtain ⟨k,zs,run,limit,len,pref⟩ := prefixes xs ts s.domain.key s.domain.flags ys turn.platform flat
      width (.inl rfl) nx nt emp (Slice.from_val _ _)
    obtain ⟨out,tailRun,sz,post⟩ := finish native short width (.inl rfl) turn.platform zs k zs.len
      (by simpa [len] using limit) (by simp [nx,len]) (by simp [nt,len]) (by simp) pref
    refine ⟨out,?_,by simpa [nx,len] using sz,by simpa [nx,len] using post⟩
    have nonempty : core.slice.Slice.is_empty ys = ok false := by
      simp [core.slice.Slice.is_empty, Slice.length, emp]
    simp only [nonempty,bind_ok,Bool.false_eq_true,↓reduceIte,flatten,
      ffi_packed.hash_packed_tweak_groups,run,uncurry_apply_pair]
    exact tailRun

/-- For counters below 2^58, a lane is also the 16-byte XOF window starting
    at 64 times that counter. No XOF interpretation is needed for other lanes. -/
theorem xof (startup : Ready host) (turns : HashAll.Available hot) (native : C1 host) (short : Short host) (prefixes : Groups g)
    (s : Compressor) (xs : Inputs n) (ts : S U64) (ys : Outputs) (width : Width n)
    (nx : xs.val.length = ys.val.length) (nt : ts.val.length = ys.val.length)
    (fits : (xs.val.flatMap Std.Array.val).length ≤ Usize.max) :
    ∃ zs, s.compress_many_at_trunc16 xs ts ys = ok zs ∧ zs.val.length = xs.val.length ∧
      ∀ i : Nat, i < xs.val.length → ∃ x t y,
        xs.val[i]? = some x ∧ ts.val[i]? = some t ∧ zs.val[i]? = some y ∧
        (t.val < 2^58 → y.val.map byte =
          (((Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val)
              (64*t.val+32)).data.toList.drop (64*t.val)).take 16)) := by
  obtain ⟨zs,run,len,post⟩ := many startup turns native short prefixes s xs ts ys width nx nt fits
  refine ⟨zs,run,len,?_⟩
  intro i hi
  obtain ⟨x,t,y,hx,ht,hy,digest⟩ := post i hi
  refine ⟨x,t,y,hx,ht,hy,?_⟩
  intro small
  have size : (bytes x.val).size ≤ 64 := by
    rw [OneBlock.size,x.property]
    rcases width with h | h | h <;> rw [h,lit] <;> decide
  rw [lit] at digest
  rw [digest,(window _ _ _ _ size small).2]

omit host g hot in
private theorem root32_take32 (k : KeyWords) (m : Blake3.Word) (b : ByteArray) (t : UInt64) :
    (root32 k m b t).take 32 = root32 k m b t := by
  apply List.take_of_length_le
  simp [root32, Blake3.bytesLE]

/-- The two length checks precede both the empty shortcut and the workers
    on full 32-byte `Compressor::compress_many_at`. -/
theorem mismatch32 (startup : Ready host) (turns : HashAll.Available hot) (s : Compressor)
    (xs : Inputs n) (ts : S U64) (ys : Outputs32) (width : Width n)
    (bad : xs.val.length ≠ ys.val.length ∨ ts.val.length ≠ ys.val.length) :
    s.compress_many_at xs ts ys = fail .panic := by
  obtain ⟨p,hp⟩ := startup
  obtain ⟨turn,taken⟩ := turns (if s.on_this_core then platform.Platform.NEON else p) (ys.len >= SME2_SIZED_BATCH)
  have guards : xs.len ≠ ys.len ∨ ts.len ≠ ys.len := by
    rcases bad with hx | ht
    · exact .inl (fun h => hx (congrArg UScalar.val h))
    · exact .inr (fun h => ht (congrArg UScalar.val h))
  simp only [Compressor.compress_many_at,Compressor.turn_if,domain.Domain.impl.key,
    domain.Domain.impl.flags,selected_compressor s p hp,taken,platform.Sme2Turn.impl.platform,bind_ok,
    ffi_packed.compress_many_at_on,allowed width,massert,decide_true, Bool.or_true, ↓reduceIte]
  by_cases h : xs.len = ys.len
  · have ne := guards.resolve_left (not_not.mpr h)
    simp only [h, ne, ↓reduceIte, core.fmt.Arguments.from_str, core.fmt.Arguments, bind_ok]
  · simp only [h, ↓reduceIte, core.fmt.Arguments.from_str, core.fmt.Arguments, bind_ok]

/-- All lanes of `Compressor::compress_many_at` (full 32-byte C2SP digests),
    including the empty row. -/
theorem many32 (startup : Ready host) (turns : HashAll.Available hot) (native : C1 host) (short : Short host) (prefixes : Groups g)
    (s : Compressor) (xs : Inputs n) (ts : S U64) (ys : Outputs32) (width : Width n)
    (nx : xs.val.length = ys.val.length) (nt : ts.val.length = ys.val.length)
    (fits : (xs.val.flatMap Std.Array.val).length ≤ Usize.max) :
    ∃ zs, s.compress_many_at xs ts ys = ok zs ∧ zs.val.length = xs.val.length ∧
      ∀ i : Nat, i < xs.val.length → ∃ x t y,
        xs.val[i]? = some x ∧ ts.val[i]? = some t ∧ zs.val[i]? = some y ∧
        y.val.map byte = root32 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val) t.val.toUInt64 := by
  obtain ⟨p,hp⟩ := startup
  obtain ⟨turn,taken⟩ := turns (if s.on_this_core then platform.Platform.NEON else p) (ys.len >= SME2_SIZED_BATCH)
  have gx : xs.len = ys.len := UScalar.eq_of_val_eq nx
  have gt : ts.len = ys.len := UScalar.eq_of_val_eq nt
  simp only [Compressor.compress_many_at,Compressor.turn_if,domain.Domain.impl.key,
    domain.Domain.impl.flags,selected_compressor s p hp,taken,platform.Sme2Turn.impl.platform,bind_ok,
    ffi_packed.compress_many_at_on,allowed width,massert,decide_true, Bool.or_true, gx,gt,↓reduceIte]
  by_cases emp : ys.val.length = 0
  · refine ⟨ys,?_,nx.symm,fun i hi => by omega⟩
    simp [core.slice.Slice.is_empty, Slice.length, emp]
  · let flat : S U8 := .from (xs.val.flatMap Std.Array.val) fits
    have flatten : core.slice.SliceArray.as_flattened xs = ok flat := by
      simp only [core.slice.SliceArray.as_flattened, fits, ↓reduceDIte, flat]
    obtain ⟨k,zs,run,limit,len,pref⟩ := prefixes xs ts s.domain.key s.domain.flags ys turn.platform flat
      width (.inr rfl) nx nt emp (Slice.from_val _ _)
    obtain ⟨out,tailRun,sz,post⟩ := finish native short width (.inr rfl) turn.platform zs k zs.len
      (by simpa [len] using limit) (by simp [nx,len]) (by simp [nt,len]) (by simp) pref
    refine ⟨out,?_,by simpa [nx,len] using sz,?_⟩
    · have nonempty : core.slice.Slice.is_empty ys = ok false := by
        simp [core.slice.Slice.is_empty, Slice.length, emp]
      simp only [nonempty,bind_ok,Bool.false_eq_true,↓reduceIte,flatten,
        ffi_packed.hash_packed_tweak_groups,run,uncurry_apply_pair]
      exact tailRun
    · intro i hi
      obtain ⟨x,t,y,hx,ht,hy,digest⟩ := post i (by simpa [nx,len] using hi)
      rw [lit,root32_take32] at digest
      exact ⟨x,t,y,hx,ht,hy,digest⟩

/-- For counters below 2^58, each lane of `Compressor::compress_many_at` is
    the full 32-byte XOF window starting at 64 times that counter. -/
theorem xof32 (startup : Ready host) (turns : HashAll.Available hot) (native : C1 host) (short : Short host) (prefixes : Groups g)
    (s : Compressor) (xs : Inputs n) (ts : S U64) (ys : Outputs32) (width : Width n)
    (nx : xs.val.length = ys.val.length) (nt : ts.val.length = ys.val.length)
    (fits : (xs.val.flatMap Std.Array.val).length ≤ Usize.max) :
    ∃ zs, s.compress_many_at xs ts ys = ok zs ∧ zs.val.length = xs.val.length ∧
      ∀ i : Nat, i < xs.val.length → ∃ x t y,
        xs.val[i]? = some x ∧ ts.val[i]? = some t ∧ zs.val[i]? = some y ∧
        (t.val < 2^58 → y.val.map byte =
          (Blake3.blake3 (words s.domain.key) s.domain.flags.val.toUInt32 (bytes x.val)
            (64*t.val+32)).data.toList.drop (64*t.val)) := by
  obtain ⟨zs,run,len,post⟩ := many32 startup turns native short prefixes s xs ts ys width nx nt fits
  refine ⟨zs,run,len,?_⟩
  intro i hi
  obtain ⟨x,t,y,hx,ht,hy,digest⟩ := post i hi
  refine ⟨x,t,y,hx,ht,hy,?_⟩
  intro small
  have size : (bytes x.val).size ≤ 64 := by
    rw [OneBlock.size,x.property]
    rcases width with h | h | h <;> rw [h,lit] <;> decide
  rw [digest,(window _ _ _ _ size small).2]

end Tweak
