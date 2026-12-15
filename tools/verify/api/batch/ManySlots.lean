import BlockSlots

/-! Zero-runtime-axiom proofs for `src/many.rs` (`slot_len`, `packed`,
    `assert_slots` `#419`, `chunked`, `sme2_chunked_min`, and `sme2_sized`)
    across both `dev` and `release` profiles. -/
open Aeneas Aeneas.Std Result batch_api Checked
namespace BatchVerify

theorem sme2_sized_batch_eq : SME2_SIZED_BATCH = 16#usize := by unfold SME2_SIZED_BATCH; rfl
theorem one_block_pad_min_eq : many.ONE_BLOCK_PAD_MIN = 11#usize := by unfold many.ONE_BLOCK_PAD_MIN; rfl
theorem sme2_tail_min_eq : many.SME2_TAIL_MIN = 10#usize := by unfold many.SME2_TAIL_MIN; rfl

theorem sme2_sized_len_const : SME2_SIZED_LEN = ok 16384#usize := by
  unfold SME2_SIZED_LEN
  rw [chunk_len_eq]
  have hle : (16#usize : Usize).val * (1024#usize : Usize).val ≤ UScalar.max .Usize := by
    have := usize_max_ge_2_32; change 16 * 1024 ≤ UScalar.max .Usize; omega
  obtain ⟨c, hc, hcv⟩ := mul_usize_both 16#usize 1024#usize hle
  have hceq : c = 16384#usize := UScalar.eq_of_val_eq (by simpa using hcv)
  rw [hceq] at hc
  simp only [hc]

/-- **Theorem (`BatchVerify.slot_len_exact`):** For every `len ≤ Usize.max - 63`,
    `many::slot_len len` succeeds and equals `slotLenNat len` (`64 * blocksPerNat len`). -/
theorem slot_len_exact (len : Usize) (hfit : len.val ≤ UScalar.max .Usize - 63) :
    ∃ out : Usize, many.slot_len len = ok out ∧ out.val = slotLenNat len.val := by
  obtain ⟨m, hm, hmv⟩ := checked_next_multiple_64_ok len hfit
  refine ⟨core.cmp.impls.OrdUsize.max m 64#usize, ?_, ?_⟩
  · unfold many.slot_len
    simp only [block_len_eq, hm, bind_ok, expect_some]
  · rw [ord_usize_max_val, hmv]
    unfold slotLenNat blocksPerNat
    change max (64 * ((len.val + 63) / 64)) 64 = 64 * max 1 ((len.val + 63) / 64)
    omega

/-- **Theorem (`BatchVerify.slot_len_refuses_overflow`):** When
    `len > Usize.max - 63`, `many::slot_len` panics instead of wrapping. -/
theorem slot_len_refuses_overflow (len : Usize) (hover : UScalar.max .Usize - 63 < len.val) :
    many.slot_len len = fail .panic := by
  have hm := checked_next_multiple_64_overflow len hover
  unfold many.slot_len
  simp only [block_len_eq, hm, bind_ok, expect_none, bind_fail]

/-- **Theorem (`BatchVerify.packed_exact`):** `many::packed len slot` returns
    `true` iff `(len = 16 ∨ len = 32) ∧ slot = len`. -/
theorem packed_exact (len slot : Usize) :
    many.packed len slot = ok (decide (packedProp len.val slot.val)) := by
  unfold many.packed packedProp
  by_cases h16 : len.val = 16
  · have hEq : (slot = len) ↔ slot.val = 16 := by
      constructor
      · intro e; rw [e, h16]
      · intro hv; exact UScalar.eq_of_val_eq (by omega)
    simp only [h16, bind_ok, ↓reduceIte, true_or, true_and]
    congr 1; exact propext hEq |> fun h => by simp [h]
  · by_cases h32 : len.val = 32
    · have hEq : (slot = len) ↔ slot.val = 32 := by
        constructor
        · intro e; rw [e, h32]
        · intro hv; exact UScalar.eq_of_val_eq (by omega)
      simp only [h32, bind_ok, ↓reduceIte, or_true, true_and]
      congr 1; exact propext hEq |> fun h => by simp [h]
    · split
      · exact absurd ‹_› h16
      · exact absurd ‹_› h32
      · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h16, h32, or_self, false_and, decide_false]

private theorem packed_eq_true (len slot : Usize) (hp : packedProp len.val slot.val) :
    many.packed len slot = ok true := by
  rw [packed_exact, decide_eq_true hp]

private theorem packed_eq_false (len slot : Usize) (hnp : ¬ packedProp len.val slot.val) :
    many.packed len slot = ok false := by
  rw [packed_exact, decide_eq_false hnp]

/-- Zero-padding invariant for batch input slices: every trailing byte past
    `len` inside every `slot`-byte message slot is `0#u8`. -/
def ZeroPadded (bs : List U8) (len slot : Nat) : Prop :=
  ∀ c ∈ (if h : 0 < slot then (List.toChunksExact slot h bs).1 else []),
    c.length = slot ∧ ∀ x ∈ c.drop len, x = 0#u8

private theorem toChunksExact_len_eq {α : Type _} {n : Nat} (hn : 0 < n) (l : List α) :
    ∀ c ∈ (List.toChunksExact n hn l).1, c.length = n := by
  unfold List.toChunksExact
  split
  · simp
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · rw [List.length_take]; omega
    · exact toChunksExact_len_eq hn (l.drop n) c hc
termination_by l.length
decreasing_by simp [List.length_drop]; omega

private theorem sliceIterAllLoop_zeros (s : Slice U8) (idx : Nat) (l : List U8)
    (hz : ∀ x ∈ l, x = 0#u8) :
    ∃ it', sliceIterAllLoop
      many.assert_slots.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared3U8Bool
      s idx () l = ok (true, it') := by
  induction l generalizing idx with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    have hx : x = 0#u8 := hz x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y = 0#u8 := fun y hy => hz y (List.mem_cons_of_mem _ hy)
    obtain ⟨it', hit'⟩ := ih (idx + 1) hxs
    refine ⟨it', ?_⟩
    unfold sliceIterAllLoop
    change (do let (b, f') ← ok (decide (x = 0#u8), ())
               if b = true then sliceIterAllLoop _ s (idx + 1) f' xs
               else ok (false, { slice := s, i := idx + 1 })) = ok (true, it')
    simp only [hx, decide_true, bind_ok]
    exact hit'

private theorem chunksExact_all_zeros (chunks : List (Slice U8)) (rem : Slice U8) (len : Usize)
    (hall : ∀ c ∈ chunks, len.val ≤ c.val.length ∧ ∀ x ∈ c.val.drop len.val, x = 0#u8) :
    ∃ ce', core.iter.traits.iterator.Iterator.all.default
      (core.iter.traits.iterator.IteratorChunksExact Std.U8)
      many.assert_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool
      { chunks, remainder := rem } len = ok (true, ce') := by
  induction chunks with
  | nil =>
    refine ⟨{ chunks := [], remainder := rem }, ?_⟩
    rw [core.iter.traits.iterator.Iterator.all.default.eq_1]
    have hnext : (core.iter.traits.iterator.IteratorChunksExact Std.U8).next
        ({ chunks := [], remainder := rem } : core.slice.iter.ChunksExact U8) =
        ok (none, { chunks := [], remainder := rem }) := rfl
    rw [hnext, bind_ok]
    rfl
  | cons c cs ih =>
    have hc := hall c (List.mem_cons_self ..)
    have hcs : ∀ c' ∈ cs, len.val ≤ c'.val.length ∧ ∀ x ∈ c'.val.drop len.val, x = 0#u8 :=
      fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')
    obtain ⟨ce', hce'⟩ := ih hcs
    have hidx : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) c { start := len } =
        ok (Slice.from (c.val.drop len.val)
          (le_trans (by rw [List.length_drop]; omega) c.property)) := by
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
             core.slice.index.SliceIndexRangeFromUsizeSlice.index
      have hle : len.val ≤ c.val.length := hc.1
      simp only [Slice.length, hle, ↓reduceIte]
      rfl
    obtain ⟨it', hit'⟩ := sliceIterAllLoop_zeros
      (Slice.from (c.val.drop len.val) (le_trans (by rw [List.length_drop]; omega) c.property))
      0 (c.val.drop len.val) hc.2
    have hcall :
        many.assert_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool.call_mut len c =
          ok (true, len) := by
      unfold many.assert_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool.call_mut
      simp only [hidx, bind_ok, core.slice.Slice.iter,
                 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
                 List.drop_zero, Slice.from_val, hit']
      rfl
    refine ⟨ce', ?_⟩
    rw [core.iter.traits.iterator.Iterator.all.default.eq_1]
    have hnext : (core.iter.traits.iterator.IteratorChunksExact Std.U8).next
        ({ chunks := c :: cs, remainder := rem } : core.slice.iter.ChunksExact U8) =
        ok (some c, { chunks := cs, remainder := rem }) := rfl
    rw [hnext, bind_ok]
    change (do let (b, f') ←
                 many.assert_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool.call_mut len c
               if b = true then
                 core.iter.traits.iterator.Iterator.all.default
                   (core.iter.traits.iterator.IteratorChunksExact Std.U8)
                   many.assert_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool
                   { chunks := cs, remainder := rem } f'
               else ok (false, { chunks := cs, remainder := rem })) = ok (true, ce')
    rw [hcall, bind_ok]
    exact hce'

private theorem assert_slots_dev_tail (input : Slice U8) (len slot : Usize)
    (hpos : 0 < slot.val) (hle : len.val ≤ slot.val)
    (hpad : ZeroPadded input.val len.val slot.val) :
    (do let i2 ← len % BLOCK_LEN
        if i2 = 0#usize then ok ()
        else if slot = len then ok ()
        else
          let ce ← core.slice.Slice.chunks_exact input slot
          let (b1, _) ←
            core.iter.traits.iterator.Iterator.all.default
              (core.iter.traits.iterator.IteratorChunksExact Std.U8)
              many.assert_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared1SliceU8Bool
              ce len
          massert b1
          ok ()) = ok () := by
  obtain ⟨r, hr, _⟩ := Checked.succeeds (UScalar.rem_spec (x := len) (y := 64#usize) (by decide))
  rw [block_len_eq, hr, bind_ok]
  by_cases hr0 : r = 0#usize
  · simp [hr0]
  · by_cases hsl : slot = len
    · simp [hr0, hsl]
    · simp only [hr0, hsl, ↓reduceIte]
      have hce : ∃ ce : core.slice.iter.ChunksExact U8,
          core.slice.Slice.chunks_exact input slot = ok ce ∧
          ∀ c ∈ ce.chunks, len.val ≤ c.val.length ∧ ∀ x ∈ c.val.drop len.val, x = 0#u8 := by
        unfold core.slice.Slice.chunks_exact
        simp only [hpos, ↓reduceDIte]
        refine ⟨_, rfl, ?_⟩
        intro c hc
        rw [List.mem_map] at hc
        rcases hc with ⟨⟨l, hl⟩, _, rfl⟩
        have hzp := hpad l (by simpa [hpos] using hl)
        exact ⟨by rw [Slice.from_val, hzp.1]; exact hle, by simpa using hzp.2⟩
      obtain ⟨⟨chunks, rem⟩, hce_ok, hall⟩ := hce
      obtain ⟨ce', hce'⟩ := chunksExact_all_zeros chunks rem len hall
      rw [hce_ok, bind_ok, hce', bind_ok]
      simp [massert]

/-- **Theorem (`BatchVerify.assert_slots_valid`):** (`BLAKE3 #419`) For any
    valid slot stride, exact `input.len = slot * count`, and zero-padded slots,
    `many::assert_slots` succeeds in both `dev` (checking the padding invariant)
    and `release`. -/
theorem assert_slots_valid (input : Slice U8) (len slot count : Usize)
    (hfit : len.val ≤ UScalar.max .Usize - 63)
    (hlayout : slot.val = slotLenNat len.val ∨ packedProp len.val slot.val)
    (hlen : input.val.length = slot.val * count.val)
    (hpad : ZeroPadded input.val len.val slot.val) :
    many.assert_slots input len slot count = ok () := by
  obtain ⟨sl, hsl, hslv⟩ := slot_len_exact len hfit
  have hslot_pos : 0 < slot.val := by
    rcases hlayout with h | ⟨h16 | h32, hs⟩
    · rw [h]; unfold slotLenNat blocksPerNat; omega
    · omega
    · omega
  have hlen_le_slot : len.val ≤ slot.val := by
    rcases hlayout with h | ⟨_, hs⟩
    · rw [h]; unfold slotLenNat blocksPerNat; omega
    · omega
  have hcheck1 : (if slot = sl then ok () else do let b ← many.packed len slot; massert b) = ok () := by
    rcases hlayout with h | hp
    · have hseq : slot = sl := UScalar.eq_of_val_eq (by rw [h, hslv])
      simp [hseq]
    · by_cases hseq : slot = sl
      · simp [hseq]
      · simp only [hseq, ↓reduceIte, packed_eq_true len slot hp, bind_ok, massert]
  have hcm : Usize.checked_mul slot count = some (Slice.len input) := by
    have hspec := Usize.checked_mul_bv_spec slot count
    cases h : Usize.checked_mul slot count with
    | none =>
      rw [h] at hspec
      have hp := input.property
      omega
    | some z =>
      rw [h] at hspec
      congr 1; apply UScalar.eq_of_val_eq
      rw [hspec.2.1]; exact hlen.symm
  have heq_opt : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      (some (Slice.len input)) (some (Slice.len input)) = ok true := by
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have hboth := And.intro heq_opt (assert_slots_dev_tail input len slot hslot_pos hlen_le_slot hpad)
  unfold many.assert_slots
  simp only [hsl, bind_ok, hcheck1, hcm, Std.lift, hboth, ↓reduceIte]

/-- **Theorem (`BatchVerify.assert_slots_refuses_bad_slot`):** (`BLAKE3 #419`)
    When `slot` is neither `slotLenNat len` nor a packed 16/32 B stride,
    `many::assert_slots` fails with `assertionFailure`. -/
theorem assert_slots_refuses_bad_slot (input : Slice U8) (len slot count : Usize)
    (hfit : len.val ≤ UScalar.max .Usize - 63)
    (hbad : slot.val ≠ slotLenNat len.val ∧ ¬ packedProp len.val slot.val) :
    many.assert_slots input len slot count = fail .assertionFailure := by
  obtain ⟨sl, hsl, hslv⟩ := slot_len_exact len hfit
  have hne : slot ≠ sl := fun e => hbad.1 (by rw [e, hslv])
  unfold many.assert_slots
  simp only [hsl, bind_ok, hne, ↓reduceIte, packed_eq_false len slot hbad.2,
             massert, Bool.false_eq_true, bind_fail]

/-- **Theorem (`BatchVerify.assert_slots_refuses_wrong_len`):** (`BLAKE3 #419`)
    For any valid slot stride, if `input.len ≠ slot * count` (including
    `slot * count > Usize.max` overflow), `many::assert_slots` panics in both
    `dev` and `release`. -/
theorem assert_slots_refuses_wrong_len (input : Slice U8) (len slot count : Usize)
    (hfit : len.val ≤ UScalar.max .Usize - 63)
    (hlayout : slot.val = slotLenNat len.val ∨ packedProp len.val slot.val)
    (hbad : input.val.length ≠ slot.val * count.val) :
    many.assert_slots input len slot count = fail .panic := by
  obtain ⟨sl, hsl, hslv⟩ := slot_len_exact len hfit
  have hcheck1 : (if slot = sl then ok () else do let b ← many.packed len slot; massert b) = ok () := by
    rcases hlayout with h | hp
    · have hseq : slot = sl := UScalar.eq_of_val_eq (by rw [h, hslv])
      simp [hseq]
    · by_cases hseq : slot = sl
      · simp [hseq]
      · simp only [hseq, ↓reduceIte, packed_eq_true len slot hp, bind_ok, massert]
  have heq_false : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      (some (Slice.len input)) (Usize.checked_mul slot count) = ok false := by
    have hspec := Usize.checked_mul_bv_spec slot count
    cases h : Usize.checked_mul slot count with
    | none => rfl
    | some z =>
      rw [h] at hspec
      have hne : Slice.len input ≠ z := fun e => by
        have hv := congrArg UScalar.val e
        rw [hspec.2.1] at hv; exact hbad hv
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
  unfold many.assert_slots
  simp only [hsl, bind_ok, hcheck1, Std.lift, heq_false, Bool.false_eq_true, ↓reduceIte,
             batch_api.core.fmt.Arguments.from_str]

/-- **Theorem (`BatchVerify.chunked_exact`):** `many::chunked len` returns
    `true` iff `1025 ≤ len ≤ 15360` (2 to 15 chunks). -/
theorem chunked_exact (len : Usize) :
    many.chunked len = ok (decide (1025 ≤ len.val ∧ len.val ≤ 15360)) := by
  have hmax := usize_max_ge_2_32
  obtain ⟨c1, hc1, hc1v⟩ := add_usize_both 1024#usize 1#usize (by change 1024 + 1 ≤ UScalar.max .Usize; omega)
  have hc1_eq : c1 = 1025#usize := UScalar.eq_of_val_eq (by simpa using hc1v)
  rw [hc1_eq] at hc1
  obtain ⟨c2, hc2, hc2v⟩ := mul_usize_both 15#usize 1024#usize (by change 15 * 1024 ≤ UScalar.max .Usize; omega)
  have hc2_eq : c2 = 15360#usize := UScalar.eq_of_val_eq (by simpa using hc2v)
  rw [hc2_eq] at hc2
  unfold many.chunked
  simp only [chunk_len_eq, hc1, hc2, bind_ok, core.ops.range.RangeInclusive.new,
             core.ops.range.RangeInclusive.contains, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : 1025 ≤ len.val
  · by_cases h2 : len.val ≤ 15360
    · simp [core.cmp.impls.PartialOrdUsize.le, h1, h2]
    · simp [core.cmp.impls.PartialOrdUsize.le, h1, h2]
  · simp [core.cmp.impls.PartialOrdUsize.le, h1]

/-- Exact specification of `many::SME2_CHUNKED_MIN` by chunk count `2..=15`. -/
def sme2ChunkedMinSpec : Nat → Nat
  | 2 => 7
  | 3 | 4 => 9
  | 5 | 6 => 10
  | 7 | 8 => 11
  | 9 | 10 | 11 | 12 | 13 | 14 | 15 => 12
  | _ => 0

private theorem div_ceil_1024 (x : Usize) :
    ∃ z : Usize, core.num.Usize.div_ceil x 1024#usize = ok z ∧ z.val = (x.val + 1023) / 1024 := by
  obtain ⟨z, hz, hle, hlt⟩ := Checked.succeeds
    (core.num.Usize.div_ceil.spec_bounds x 1024#usize (by decide))
  refine ⟨z, hz, ?_⟩
  change x.val ≤ z.val * 1024 at hle
  change z.val * 1024 < x.val + 1024 at hlt
  omega

/-- **Theorem (`BatchVerify.sme2_chunked_min_exact`):** For every chunked
    message length `1025 ≤ len ≤ 15360`, `many::sme2_chunked_min len` never
    panics and returns `sme2ChunkedMinSpec ((len + 1023) / 1024) ∈ [7, 12]`. -/
theorem sme2_chunked_min_exact (len : Usize) (hlo : 1025 ≤ len.val) (hhi : len.val ≤ 15360) :
    ∃ out : Usize, many.sme2_chunked_min len = ok out ∧
      out.val = sme2ChunkedMinSpec ((len.val + 1023) / 1024) ∧
      7 ≤ out.val ∧ out.val ≤ 12 := by
  obtain ⟨q, hq, hqv⟩ := div_ceil_1024 len
  have hq_range : 2 ≤ q.val ∧ q.val ≤ 15 := by omega
  have hcase : q = 2#usize ∨ q = 3#usize ∨ q = 4#usize ∨ q = 5#usize ∨ q = 6#usize ∨
      q = 7#usize ∨ q = 8#usize ∨ q = 9#usize ∨ q = 10#usize ∨ q = 11#usize ∨
      q = 12#usize ∨ q = 13#usize ∨ q = 14#usize ∨ q = 15#usize := by
    have : q.val = 2 ∨ q.val = 3 ∨ q.val = 4 ∨ q.val = 5 ∨ q.val = 6 ∨ q.val = 7 ∨
        q.val = 8 ∨ q.val = 9 ∨ q.val = 10 ∨ q.val = 11 ∨ q.val = 12 ∨ q.val = 13 ∨
        q.val = 14 ∨ q.val = 15 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
    · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h)))))))))))))
  unfold many.sme2_chunked_min many.SME2_CHUNKED_MIN
  rw [chunk_len_eq, hq, bind_ok]
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, by rw [← hqv]; rfl, by decide, by decide⟩

/-- **Theorem (`BatchVerify.sme2_sized_zero_false`):** Empty messages (`len = 0`)
    or empty batches (`count = 0`) never take an SME2 turn. -/
theorem sme2_sized_zero_false (len slot count : Usize)
    (hz : len.val = 0 ∨ count.val = 0) :
    many.sme2_sized len slot count = ok false := by
  unfold many.sme2_sized
  rcases hz with hl | hc
  · have h0 : len = 0#usize := UScalar.eq_of_val_eq hl
    simp [h0]
  · have h0 : count = 0#usize := UScalar.eq_of_val_eq hc
    by_cases hl0 : len = 0#usize <;> simp [hl0, h0]

/-- **Theorem (`BatchVerify.sme2_sized_packed`):** Nonempty packed 16/32 B
    batches take SME2 iff `16 ≤ count`. -/
theorem sme2_sized_packed (len slot count : Usize)
    (hp : packedProp len.val slot.val) (hc : 0 < count.val) :
    many.sme2_sized len slot count = ok (decide (16 ≤ count.val)) := by
  have hlne : len ≠ 0#usize := fun e => by
    have hv : len.val = 0 := by rw [e]; rfl
    rcases hp with ⟨h16 | h32, _⟩ <;> omega
  have hcne : count ≠ 0#usize := fun e => by rw [e] at hc; exact Nat.lt_irrefl 0 hc
  unfold many.sme2_sized
  simp only [hlne, hcne, ↓reduceIte, packed_eq_true len slot hp, bind_ok, sme2_sized_batch_eq]
  rfl

/-- **Theorem (`BatchVerify.sme2_sized_one_block`):** Nonempty unpacked
    single-block batches (`1 ≤ len ≤ 64`) take SME2 iff `11 ≤ count`. -/
theorem sme2_sized_one_block (len slot count : Usize)
    (hlo : 1 ≤ len.val) (hhi : len.val ≤ 64) (hnp : ¬ packedProp len.val slot.val)
    (hc : 0 < count.val) :
    many.sme2_sized len slot count = ok (decide (11 ≤ count.val)) := by
  have hlne : len ≠ 0#usize := fun e => by rw [e] at hlo; change 1 ≤ 0 at hlo; omega
  have hcne : count ≠ 0#usize := fun e => by rw [e] at hc; exact Nat.lt_irrefl 0 hc
  have hle64 : len <= 64#usize := (UScalar.le_equiv ..).mpr hhi
  have hngt64 : ¬ (len > 64#usize) := fun h => by have := (UScalar.lt_equiv ..).mp h; change 64 < len.val at this; omega
  have hnc : ¬ (1025 ≤ len.val ∧ len.val ≤ 15360) := by omega
  have hlt16k : ¬ (len >= 16384#usize) := by change ¬ (16384 ≤ len.val); omega
  unfold many.sme2_sized
  simp only [hlne, hcne, ↓reduceIte, packed_exact, hnp, decide_false, Bool.false_eq_true, bind_ok,
             sme2_sized_batch_eq, block_len_eq, one_block_pad_min_eq]
  by_cases h16 : count >= 16#usize
  · have h16v : 16 ≤ count.val := h16
    simp [h16, show 11 ≤ count.val by omega]
  · by_cases h11 : count >= 11#usize
    · have h11v : 11 ≤ count.val := h11
      simp [h16, hle64, h11, h11v]
    · have h11v : ¬ (11 ≤ count.val) := h11
      simp only [h16, hle64, h11, hngt64, ↓reduceIte, chunked_exact, hnc, decide_false,
                 Bool.false_eq_true, bind_ok, sme2_sized_len_const, hlt16k, h11v]

/-- **Theorem (`BatchVerify.sme2_sized_single_chunk`):** Nonempty multi-block
    single-chunk batches (`65 ≤ len ≤ 1024`) take SME2 iff `10 ≤ count`. -/
theorem sme2_sized_single_chunk (len slot count : Usize)
    (hlo : 65 ≤ len.val) (hhi : len.val ≤ 1024) (hc : 0 < count.val) :
    many.sme2_sized len slot count = ok (decide (10 ≤ count.val)) := by
  have hlne : len ≠ 0#usize := fun e => by rw [e] at hlo; change 65 ≤ 0 at hlo; omega
  have hcne : count ≠ 0#usize := fun e => by rw [e] at hc; exact Nat.lt_irrefl 0 hc
  have hnp : ¬ packedProp len.val slot.val := fun ⟨h, _⟩ => by rcases h with h | h <;> omega
  have hnle64 : ¬ (len <= 64#usize) := fun h => by have := (UScalar.le_equiv ..).mp h; change len.val ≤ 64 at this; omega
  have hgt64 : len > 64#usize := (UScalar.lt_equiv ..).mpr (by change 64 < len.val; omega)
  have hle1024 : len <= 1024#usize := (UScalar.le_equiv ..).mpr hhi
  have hnc : ¬ (1025 ≤ len.val ∧ len.val ≤ 15360) := by omega
  have hlt16k : ¬ (len >= 16384#usize) := by change ¬ (16384 ≤ len.val); omega
  unfold many.sme2_sized
  simp only [hlne, hcne, ↓reduceIte, packed_eq_false len slot hnp, Bool.false_eq_true, bind_ok,
             sme2_sized_batch_eq, block_len_eq, chunk_len_eq, sme2_tail_min_eq]
  by_cases h16 : count >= 16#usize
  · have h16v : 16 ≤ count.val := h16
    simp [h16, show 10 ≤ count.val by omega]
  · by_cases h10 : count >= 10#usize
    · have h10v : 10 ≤ count.val := h10
      simp [h16, hnle64, hgt64, hle1024, h10, h10v]
    · have h10v : ¬ (10 ≤ count.val) := h10
      simp only [h16, hnle64, hgt64, hle1024, h10, ↓reduceIte, chunked_exact, hnc, decide_false,
                 Bool.false_eq_true, bind_ok, sme2_sized_len_const, hlt16k, h10v]

/-- **Theorem (`BatchVerify.sme2_sized_chunked`):** Nonempty 2..=15 chunk
    batches (`1025 ≤ len ≤ 15360`) take SME2 iff `sme2ChunkedMinSpec (ceil(len/1024)) ≤ count`. -/
theorem sme2_sized_chunked (len slot count : Usize)
    (hlo : 1025 ≤ len.val) (hhi : len.val ≤ 15360) (hc : 0 < count.val) :
    many.sme2_sized len slot count =
      ok (decide (sme2ChunkedMinSpec ((len.val + 1023) / 1024) ≤ count.val)) := by
  have hlne : len ≠ 0#usize := fun e => by rw [e] at hlo; change 1025 ≤ 0 at hlo; omega
  have hcne : count ≠ 0#usize := fun e => by rw [e] at hc; exact Nat.lt_irrefl 0 hc
  have hnp : ¬ packedProp len.val slot.val := fun ⟨h, _⟩ => by rcases h with h | h <;> omega
  have hnle64 : ¬ (len <= 64#usize) := fun h => by have := (UScalar.le_equiv ..).mp h; change len.val ≤ 64 at this; omega
  have hgt64 : len > 64#usize := (UScalar.lt_equiv ..).mpr (by change 64 < len.val; omega)
  have hnle1024 : ¬ (len <= 1024#usize) := fun h => by have := (UScalar.le_equiv ..).mp h; change len.val ≤ 1024 at this; omega
  have hch_ok : many.chunked len = ok true := by rw [chunked_exact, decide_eq_true ⟨hlo, hhi⟩]
  obtain ⟨m, hm, hmv, _, hmle12⟩ := sme2_chunked_min_exact len hlo hhi
  unfold many.sme2_sized
  simp only [hlne, hcne, ↓reduceIte, packed_eq_false len slot hnp, Bool.false_eq_true, bind_ok,
             sme2_sized_batch_eq, block_len_eq, chunk_len_eq]
  by_cases h16 : count >= 16#usize
  · have h16v : 16 ≤ count.val := h16
    simp [h16, show sme2ChunkedMinSpec ((len.val + 1023) / 1024) ≤ count.val by omega]
  · simp only [h16, hnle64, hgt64, hnle1024, ↓reduceIte, hch_ok, bind_ok, hm]
    by_cases hcm : count >= m
    · have hcmv : sme2ChunkedMinSpec ((len.val + 1023) / 1024) ≤ count.val := by
        rw [← hmv]; exact hcm
      simp [hcm, hcmv]
    · have hcmv : ¬ (sme2ChunkedMinSpec ((len.val + 1023) / 1024) ≤ count.val) := by
        rw [← hmv]; exact hcm
      simp [hcm, sme2_sized_len_const, hcmv]; omega

/-- **Theorem (`BatchVerify.sme2_sized_long`):** Nonempty long-message batches
    (`15361 ≤ len`) take SME2 iff `16 ≤ count ∨ 16384 ≤ len`. -/
theorem sme2_sized_long (len slot count : Usize)
    (hlo : 15361 ≤ len.val) (hc : 0 < count.val) :
    many.sme2_sized len slot count = ok (decide (16 ≤ count.val ∨ 16384 ≤ len.val)) := by
  have hlne : len ≠ 0#usize := fun e => by rw [e] at hlo; change 15361 ≤ 0 at hlo; omega
  have hcne : count ≠ 0#usize := fun e => by rw [e] at hc; exact Nat.lt_irrefl 0 hc
  have hnp : ¬ packedProp len.val slot.val := fun ⟨h, _⟩ => by rcases h with h | h <;> omega
  have hnle64 : ¬ (len <= 64#usize) := fun h => by have := (UScalar.le_equiv ..).mp h; change len.val ≤ 64 at this; omega
  have hgt64 : len > 64#usize := (UScalar.lt_equiv ..).mpr (by change 64 < len.val; omega)
  have hnle1024 : ¬ (len <= 1024#usize) := fun h => by have := (UScalar.le_equiv ..).mp h; change len.val ≤ 1024 at this; omega
  have hnc : ¬ (1025 ≤ len.val ∧ len.val ≤ 15360) := by omega
  unfold many.sme2_sized
  simp only [hlne, hcne, ↓reduceIte, packed_eq_false len slot hnp, Bool.false_eq_true, bind_ok,
             sme2_sized_batch_eq, block_len_eq, chunk_len_eq]
  by_cases h16 : count >= 16#usize
  · have h16v : 16 ≤ count.val := h16
    simp [h16, h16v]
  · have h16v : ¬ (16 ≤ count.val) := h16
    simp only [h16, hnle64, hgt64, hnle1024, ↓reduceIte, chunked_exact, hnc, decide_false,
               Bool.false_eq_true, bind_ok, sme2_sized_len_const, h16v, false_or]
    rfl

end BatchVerify
