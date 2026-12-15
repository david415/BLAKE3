import Contract

/-! Proofs for `blake3-servil`'s multi-threaded pipeline Merkle piece folding
    (`threads/src/pipeline.rs`):
    - `pipeline::merge_pieces` (exact inductive lazy binary-counter Merkle merges)
    - `pipeline::push_piece` (exact lazy merge + push preserving stack prefix/height)
    - `pipeline::finish_pieces` (exact reverse right-edge `last_parent_cv` fold +
      `root_hash` equal to C2SP `Blake3.output`, plus empty-stack refusal) -/
open Aeneas Aeneas.Std Result threads_api Checked
namespace ThreadsVerify

/-- Recursive C2SP merge relation: `MergeChain th xs y` means `xs` (non-empty
    stack top, ordered left-to-right) collapses bottom-up from the right via
    valid `TreeHasher::parent_cv` sibling merges into `y`, with every merged CV
    matching C2SP `c2spParentCvBytes`. -/
inductive MergeChain (th : CoreTree) : List CoreCv → CoreCv → Prop where
  | single (c : CoreCv) : MergeChain th [c] c
  | step {xs : List CoreCv} {left right parent : CoreCv} {l k : Nat} :
      ValidPlace (l + 1) k →
      left.place.val = placeNat l (2 * k) →
      right.place.val = placeNat l (2 * k + 1) →
      parent.place.val = placeNat (l + 1) k →
      (bytes parent.value.val).data.toList = c2spParentCvBytes th left.value right.value →
      MergeChain th (xs ++ [parent]) top →
      MergeChain th (xs ++ [left, right]) top

/-- Recursive C2SP right-edge fold relation: `RightFold th rest last out` means
    folding `rest` right-to-left onto `last` via valid `TreeHasher::last_parent_cv`
    sibling joins produces `out`, with every joined CV matching C2SP `c2spParentCvBytes`. -/
inductive RightFold (th : CoreTree) : List CoreCv → CoreLastCv → CoreLastCv → Prop where
  | nil (last : CoreLastCv) : RightFold th [] last last
  | snoc {xs : List CoreCv} {left : CoreCv} {last joined final : CoreLastCv} {l k : Nat} :
      ValidPlace l (2 * k) →
      left.place.val = placeNat l (2 * k) →
      last.first_chunk.val = (2 * k + 1) * 2 ^ l →
      1024 * 2 ^ l + last.len.val < 2 ^ 64 →
      joined.first_chunk.val = 2 * k * 2 ^ l →
      joined.len.val = 1024 * 2 ^ l + last.len.val →
      (bytes joined.value.val).data.toList = c2spParentCvBytes th left.value last.value →
      RightFold th xs joined final →
      RightFold th (xs ++ [left]) last final

private theorem range_next_lt (s e : Usize) (hlt : s.val < e.val) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨s, e⟩ = ok (some s, ⟨s1, e⟩) ∧
      s1.val = s.val + 1 := by
  have he := e.hBounds
  have hmax : s.val + (1#usize).val ≤ UScalar.max .Usize := by
    rw [UScalar.max]; change s.val + 1 ≤ _; omega
  let s1 : Usize := UScalar.ofNatCore (s.val + (1#usize).val) (by change s.val + 1 < _; omega)
  have hlt_ok : core.cmp.PartialOrdUsize.lt s e = ok true := by
    unfold core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
    simp [hlt]
  have hcl_ok : core.clone.CloneUsize.clone s = ok s := rfl
  have hfwd : core.iter.range.UScalarStep.forward_checked s 1#usize = ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    rw [dite_eq_left hmax]
  refine ⟨s1, ?_, by simp [s1]⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
             core.iter.range.UScalarStep, hlt_ok, hcl_ok, hfwd, ↓reduceIte, bind_ok]

private theorem range_next_done (s e : Usize) (hge : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨s, e⟩ = ok (none, ⟨s, e⟩) := by
  have hnlt : ¬ (s.val < e.val) := by omega
  have hlt_ok : core.cmp.PartialOrdUsize.lt s e = ok false := by
    unfold core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
    simp [hnlt]
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
             core.iter.range.UScalarStep, hlt_ok, Bool.false_eq_true, ↓reduceIte, bind_ok]

private theorem bytes_list_inj (a b : CvBytes)
    (h : (bytes a.val).data.toList = (bytes b.val).data.toList) : a = b := by
  apply Std.Array.ext
  have hm : a.val.map byte = b.val.map byte := by simpa [bytes] using h
  have h1 : (a.val.map byte).map u8of = a.val := by
    induction a.val with | nil => rfl | cons x xs ih => cases x; simp [u8of, byte, ih]
  have h2 : (b.val.map byte).map u8of = b.val := by
    induction b.val with | nil => rfl | cons x xs ih => cases x; simp [u8of, byte, ih]
  rw [← h1, ← h2, hm]

/-- Recursive predicate characterizing an `m`-step sibling merge on `stack` starting at
    height `used` under `ThreadsContract`. -/
inductive MergeableStack (th : CoreTree) : Nat → List CoreCv → Nat → Prop where
  | zero (xs : List CoreCv) (used : Nat) (h : used ≤ xs.length) :
      MergeableStack th 0 xs used
  | step {m used l k : Nat} {xs : List CoreCv}
      (h2 : 2 ≤ used) (hle : used ≤ xs.length) :
      ValidPlace (l + 1) k →
      (xs[used - 2]'(by omega)).place.val = placeNat l (2 * k) →
      (xs[used - 1]'(by omega)).place.val = placeNat l (2 * k + 1) →
      (∀ parent : CoreCv,
        parent.place.val = placeNat (l + 1) k →
        (bytes parent.value.val).data.toList =
          c2spParentCvBytes th (xs[used - 2]'(by omega)).value (xs[used - 1]'(by omega)).value →
        MergeableStack th m (xs.set (used - 2) parent) (used - 1)) →
      MergeableStack th (m + 1) xs used

theorem MergeableStack.used_le {th : CoreTree} {m used : Nat} {xs : List CoreCv}
    (h : MergeableStack th m xs used) : used ≤ xs.length := by
  cases h with
  | zero _ _ hle => exact hle
  | step _ hle _ _ _ _ => exact hle

theorem MergeableStack.m_lt {th : CoreTree} {m used : Nat} {xs : List CoreCv}
    (h : MergeableStack th m xs used) : m > 0 → m < used := by
  induction h with
  | zero _ _ _ => intro h0; omega
  | @step m' used' l' k' xs' h2 hle hv hl hr _ ih =>
    intro _
    by_cases hm : m' = 0
    · omega
    · obtain ⟨_, hc⟩ := runtime_consistent
      obtain ⟨par, _, hpl, hbytes⟩ :=
        hc.parent_cv_exact th (xs'[used' - 2]'(by omega)) (xs'[used' - 1]'(by omega)) l' k' hv hl hr
      have hrec := ih par hpl hbytes (by omega)
      omega

private theorem merge_loop_ind [rt : ThreadsRuntime] (hc : ThreadsContract rt) (th : CoreTree) :
    ∀ (m : Nat) (s e : Usize) (stack : Slice CoreCv) (used : Usize),
      s.val + m = e.val →
      MergeableStack th m stack.val used.val →
      ∃ (used' : Usize) (stack' : Slice CoreCv),
        pipeline.merge_pieces_loop ⟨s, e⟩ th stack used = ok (used', stack') ∧
        used'.val = used.val - m ∧
        stack'.val.length = stack.val.length ∧
        stack'.val.take (used.val - m - 1) = stack.val.take (used.val - m - 1) ∧
        (m > 0 → ∃ top : CoreCv,
          stack'.val[used'.val - 1]? = some top ∧
          MergeChain th ((stack.val.take used.val).drop (used.val - m - 1)) top) := by
  intro m
  induction m with
  | zero =>
    intro s e stack used hse _
    have hge : e.val ≤ s.val := by omega
    refine ⟨used, stack, ?_, by omega, rfl, rfl, fun h => by omega⟩
    unfold pipeline.merge_pieces_loop
    rw [loop.eq_1]
    simp only [pipeline.merge_pieces_loop.body, range_next_done s e hge, bind_ok, uncurry_apply_pair]
  | succ m' ih =>
    intro s e stack used hse hms
    have hmlt := hms.m_lt (by omega)
    cases hms with
    | @step _ _ l k _ h2 hle hv hl hr hnext =>
      obtain ⟨s1, hs1_next, hs1_v⟩ := range_next_lt s e (by omega)
      obtain ⟨i2, ⟨hi2_ok, hi2_w⟩, hi2_v⟩ := sub_usize_both used 2#usize (by change 2 ≤ used.val; omega)
      obtain ⟨i1, ⟨hi1_ok, hi1_w⟩, hi1_v⟩ := sub_usize_both used 1#usize (by change 1 ≤ used.val; omega)
      have hi2_nat : i2.val = used.val - 2 := by simpa using hi2_v
      have hi1_nat : i1.val = used.val - 1 := by simpa using hi1_v
      have hget2 : Slice.index_usize stack i2 = ok (stack.val[used.val - 2]'(by omega)) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hi2_nat,
                   List.getElem?_eq_getElem (by omega : used.val - 2 < stack.val.length)]
      have hget1 : Slice.index_usize stack i1 = ok (stack.val[used.val - 1]'(by omega)) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hi1_nat,
                   List.getElem?_eq_getElem (by omega : used.val - 1 < stack.val.length)]
      obtain ⟨par, hpar_ok, hpar_pl, hpar_bytes⟩ :=
        hc.parent_cv_exact th (stack.val[used.val - 2]'(by omega)) (stack.val[used.val - 1]'(by omega)) l k hv hl hr
      let stack1 : Slice CoreCv := Slice.from (stack.val.set (used.val - 2) par) (by rw [List.length_set]; exact stack.property)
      have hupd : Slice.update stack i2 par = ok stack1 := by
        simp only [Slice.update, hi2_nat, List.getElem?_eq_getElem (by omega : used.val - 2 < stack.val.length), stack1]
      have hms1 : MergeableStack th m' stack1.val i1.val := by
        rw [hi1_nat, Slice.from_val]; exact hnext par hpar_pl hpar_bytes
      obtain ⟨used', stack', hloop', hused', hlen', hpref', hchain'⟩ :=
        ih s1 e stack1 i1 (by omega) hms1
      have hbody : pipeline.merge_pieces_loop.body th ⟨s, e⟩ stack used = ok (.cont (⟨s1, e⟩, stack1, i1)) := by
        have hi2_lift : Std.lift (Std.Usize.wrapping_sub used 2#usize) = ok i2 := congrArg ok hi2_w
        have hi1_lift : Std.lift (Std.Usize.wrapping_sub used 1#usize) = ok i1 := congrArg ok hi1_w
        simp only [pipeline.merge_pieces_loop.body, hs1_next, uncurry_apply_pair,
                   And.intro hi2_ok hi2_lift, hget2, And.intro hi1_ok hi1_lift, hget1,
                   blake3_servil_core.throughput.TreeHasher.parent_cv, hpar_ok, hupd, bind_ok]
      refine ⟨used', stack', ?_, by omega, by rw [hlen', Slice.from_val, List.length_set], ?_, ?_⟩
      · unfold pipeline.merge_pieces_loop
        rw [loop.eq_1]
        simp only [hbody, bind_ok]
        exact hloop'
      · have htake_eq : stack1.val.take (used.val - (m' + 1) - 1) = stack.val.take (used.val - (m' + 1) - 1) := by
          rw [Slice.from_val]
          apply List.ext_getElem
          · simp [List.length_take, List.length_set]
          · intro j hj1 hj2
            simp only [List.getElem_take]
            have hlt_j : j < used.val - (m' + 1) - 1 := by
              rw [List.length_take, List.length_set] at hj1; omega
            have hne : used.val - 2 ≠ j := by omega
            exact List.getElem_set_ne hne _
        have hidx_eq : i1.val - m' - 1 = used.val - (m' + 1) - 1 := by omega
        rw [← hidx_eq, hpref', hidx_eq, htake_eq]
      · intro _
        have hdrop_split :
            (stack.val.take used.val).drop (used.val - (m' + 1) - 1) =
            ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)) ++
              [stack.val[used.val - 2]'(by omega), stack.val[used.val - 1]'(by omega)] := by
          apply List.ext_getElem
          · simp [List.length_drop, List.length_take]; omega
          · intro j hj1 hj2
            have hj_lt : j < m' + 2 := by simp [List.length_drop, List.length_take] at hj1; omega
            simp only [List.getElem_drop, List.getElem_take]
            by_cases hjm : j < m'
            · rw [List.getElem_append_left (by simp [List.length_drop, List.length_take]; omega)]
              simp only [List.getElem_drop, List.getElem_take]
            · rw [List.getElem_append_right (by simp [List.length_drop, List.length_take]; omega)]
              have hlen_pre : ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)).length = m' := by
                simp [List.length_drop, List.length_take]; omega
              by_cases hj0 : j = m'
              · have h0 : j - ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)).length = 0 := by omega
                simp only [h0, List.getElem_cons_zero]; congr 1; omega
              · have h1 : j - ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)).length = 1 := by omega
                simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
        by_cases hm0 : m' = 0
        · subst hm0
          have hstack'_eq : stack' = stack1 := by
            unfold pipeline.merge_pieces_loop at hloop'
            rw [loop.eq_1] at hloop'
            have hge : e.val ≤ s1.val := by omega
            simp only [pipeline.merge_pieces_loop.body, range_next_done s1 e hge, bind_ok, uncurry_apply_pair] at hloop'
            simp only [Result.ok.injEq, Prod.mk.injEq] at hloop'
            exact hloop'.2.symm
          refine ⟨par, ?_, ?_⟩
          · rw [hstack'_eq, Slice.from_val]
            have hpos : used'.val - 1 = used.val - 2 := by omega
            rw [hpos, List.getElem?_eq_getElem (by rw [List.length_set]; omega), List.getElem_set_self]
          · rw [hdrop_split]
            have hnil : (stack.val.take (used.val - 2)).drop (used.val - 1 - 1) = [] := by
              apply List.eq_nil_of_length_eq_zero; simp [List.length_drop, List.length_take]; omega
            rw [hnil]
            exact MergeChain.step hv hl hr hpar_pl hpar_bytes (MergeChain.single par)
        · obtain ⟨top, htop_eq, htop_chain⟩ := hchain' (by omega)
          have hdrop1 :
              (stack1.val.take i1.val).drop (i1.val - m' - 1) =
              ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)) ++ [par] := by
            rw [Slice.from_val, hi1_nat]
            apply List.ext_getElem
            · simp [List.length_drop, List.length_take, List.length_set]; omega
            · intro j hj1 hj2
              have hj_lt : j < m' + 1 := by simp [List.length_drop, List.length_take, List.length_set] at hj1; omega
              simp only [List.getElem_drop, List.getElem_take]
              by_cases hjm : j < m'
              · rw [List.getElem_append_left (by simp [List.length_drop, List.length_take]; omega)]
                simp only [List.getElem_drop, List.getElem_take]
                have hne : used.val - 2 ≠ used.val - 1 - m' - 1 + j := by omega
                rw [List.getElem_set_ne hne]; congr 1; omega
              · have hjeq : j = m' := by omega
                rw [List.getElem_append_right (by simp [List.length_drop, List.length_take]; omega)]
                have hlen_pre : ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)).length = m' := by
                  simp [List.length_drop, List.length_take]; omega
                have hsub : j - ((stack.val.take (used.val - 2)).drop (used.val - (m' + 1) - 1)).length = 0 := by omega
                have hidx : used.val - 1 - m' - 1 + j = used.val - 2 := by omega
                simp only [hsub, List.getElem_singleton, hidx, List.getElem_set_self]
          rw [hdrop1] at htop_chain
          refine ⟨top, htop_eq, ?_⟩
          rw [hdrop_split]
          exact MergeChain.step hv hl hr hpar_pl hpar_bytes htop_chain

private theorem sat_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.Usize.saturating_sub UScalar.saturating_sub
  change (BitVec.ofNat System.Platform.numBits (a.val - b.val)).toNat = a.val - b.val
  rw [BitVec.toNat_ofNat]
  have ha : a.val < 2 ^ System.Platform.numBits := by rw [← UScalarTy.Usize_numBits_eq]; exact a.hBounds
  exact Nat.mod_eq_of_lt (by omega)

/-- **Theorem (`ThreadsVerify.merge_pieces_noop`):** When `used ≤ popcount64 count`,
    `pipeline::merge_pieces` performs zero merges and returns `(used, stack)` unchanged. -/
theorem merge_pieces_noop [ThreadsRuntime] (th : CoreTree) (stack : Slice CoreCv)
    (used : Usize) (count : U64) (hle : used.val ≤ popcount64 count) :
    pipeline.merge_pieces th stack used count = ok (used, stack) := by
  have hpc_le := popcount64_le count
  have hnb := usize_numBits_ge32
  have hcast : (UScalar.cast .Usize (UScalar.ofNatCore (popcount64 count)
      (by rw [UScalarTy.U32_numBits_eq]; omega))).val = popcount64 count := by
    rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : popcount64 count < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb))
  have hsat : core.num.Usize.saturating_sub used
      (UScalar.cast .Usize (UScalar.ofNatCore (popcount64 count)
        (by rw [UScalarTy.U32_numBits_eq]; omega))) = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [sat_sub_val, hcast]
    change used.val - popcount64 count = 0; omega
  have hco : core.num.U64.count_ones count = ok (UScalar.ofNatCore (popcount64 count)
      (by rw [UScalarTy.U32_numBits_eq]; omega)) := rfl
  simp only [pipeline.merge_pieces, hco, Std.lift, hsat, bind_ok]
  unfold pipeline.merge_pieces_loop
  rw [loop.eq_1]
  simp only [pipeline.merge_pieces_loop.body, range_next_done 0#usize 0#usize (by decide), bind_ok, uncurry_apply_pair]

/-- **Theorem (`ThreadsVerify.merge_pieces_exact`):** When `used ≥ popcount64 count`
    and `stack` satisfies `MergeableStack th (used - popcount64 count) stack used`,
    `pipeline::merge_pieces` executes all `used - popcount64 count` sibling merges
    via `TreeHasher::parent_cv`, returning `used' = popcount64 count` with the new
    top CV satisfying C2SP `MergeChain`. -/
theorem merge_pieces_exact [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (th : CoreTree) (stack : Slice CoreCv) (used : Usize) (count : U64)
    (hge : popcount64 count ≤ used.val)
    (hms : MergeableStack th (used.val - popcount64 count) stack.val used.val) :
    ∃ (used' : Usize) (stack' : Slice CoreCv),
      pipeline.merge_pieces th stack used count = ok (used', stack') ∧
      used'.val = popcount64 count ∧
      stack'.val.length = stack.val.length ∧
      stack'.val.take (popcount64 count - 1) = stack.val.take (popcount64 count - 1) ∧
      (popcount64 count < used.val → ∃ top : CoreCv,
        stack'.val[used'.val - 1]? = some top ∧
        MergeChain th ((stack.val.take used.val).drop (popcount64 count - 1)) top) := by
  have hpc_le := popcount64_le count
  have hnb := usize_numBits_ge32
  have hcast : (UScalar.cast .Usize (UScalar.ofNatCore (popcount64 count)
      (by rw [UScalarTy.U32_numBits_eq]; omega))).val = popcount64 count := by
    rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : popcount64 count < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hnb))
  let merges := core.num.Usize.saturating_sub used
    (UScalar.cast .Usize (UScalar.ofNatCore (popcount64 count) (by rw [UScalarTy.U32_numBits_eq]; omega)))
  have hmerges_v : merges.val = used.val - popcount64 count := by
    dsimp [merges]; rw [sat_sub_val, hcast]
  obtain ⟨used', stack', hloop, hused', hlen', hpref', hchain'⟩ :=
    merge_loop_ind hc th (used.val - popcount64 count) 0#usize merges stack used
      (by change 0 + _ = merges.val; omega) hms
  have hsub_eq : used.val - (used.val - popcount64 count) = popcount64 count := by omega
  have hco : core.num.U64.count_ones count = ok (UScalar.ofNatCore (popcount64 count)
      (by rw [UScalarTy.U32_numBits_eq]; omega)) := rfl
  refine ⟨used', stack', ?_, by omega, hlen', by simpa [hsub_eq] using hpref',
          fun hlt => by simpa [hsub_eq] using hchain' (by omega)⟩
  simp only [pipeline.merge_pieces, hco, Std.lift, bind_ok]
  exact hloop

/-- **Theorem (`ThreadsVerify.push_piece_exact`):** `pipeline::push_piece` settles
    all lazy merges for `preceding` pieces down to `n = popcount64 preceding`,
    writes `piece` at `stack'[n]`, and returns `used' = n + 1` (identical in `dev`
    and `release`). -/
theorem push_piece_exact [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (th : CoreTree) (stack : Slice CoreCv) (used : Usize) (preceding : U64) (piece : CoreCv)
    (hge : popcount64 preceding ≤ used.val)
    (hroom : popcount64 preceding < stack.val.length)
    (hms : MergeableStack th (used.val - popcount64 preceding) stack.val used.val) :
    ∃ (stack2 : Slice CoreCv) (used1 : Usize),
      pipeline.push_piece th stack used preceding piece = ok (stack2, used1) ∧
      used1.val = popcount64 preceding + 1 ∧
      stack2.val.length = stack.val.length ∧
      stack2.val[popcount64 preceding]? = some piece := by
  obtain ⟨n, stack1, hmerge, hn_v, hlen1, _, _⟩ :=
    merge_pieces_exact hc th stack used preceding hge hms
  have hn_lt : n.val < stack1.val.length := by omega
  let stack2 : Slice CoreCv :=
    Slice.from (stack1.val.set n.val piece) (by rw [List.length_set]; exact stack1.property)
  have hupd : Slice.update stack1 n piece = ok stack2 := by
    simp only [Slice.update, List.getElem?_eq_getElem hn_lt, stack2]
  have hmax := usize_max_ge
  have hpc_le := popcount64_le preceding
  obtain ⟨used1, ⟨hu_ok, hu_w⟩, hu_v⟩ :=
    add_usize_both n 1#usize (by rw [hn_v]; change popcount64 preceding + 1 ≤ _; omega)
  have hu_lift : Std.lift (Std.Usize.wrapping_add n 1#usize) = ok used1 := congrArg ok hu_w
  refine ⟨stack2, used1, ?_, by simpa [hn_v] using hu_v,
          by rw [Slice.from_val, List.length_set, hlen1], ?_⟩
  · simp only [pipeline.push_piece, hmerge, uncurry_apply_pair, hupd,
               And.intro hu_ok hu_lift, bind_ok]
  · dsimp only [stack2]
    rw [← hn_v, Slice.from_val, List.getElem?_eq_getElem (by rw [List.length_set]; exact hn_lt),
        List.getElem_set_self]

/-- Helper induction for `pipeline::finish_pieces_loop`: pops elements of `s`
    right-to-left via `Rev<slice::Iter>` and folds them onto `last` via
    `TreeHasher::last_parent_cv`. -/
private theorem finish_loop_ind [rt : ThreadsRuntime] (hc : ThreadsContract rt) (th : CoreTree)
    {xs : List CoreCv} {last final : CoreLastCv} (hrf : RightFold th xs last final) :
    ∀ (s : Slice CoreCv), s.val = xs →
      ∃ out : CoreLastCv,
        pipeline.finish_pieces_loop
          (⟨⟨s, 0⟩⟩ : core.iter.adapters.rev.Rev (core.slice.iter.Iter CoreCv)) th last = ok out ∧
        out.first_chunk = final.first_chunk ∧
        out.len = final.len ∧
        (bytes out.value.val).data.toList = (bytes final.value.val).data.toList := by
  induction hrf with
  | nil last =>
    intro s hs
    refine ⟨last, ?_, rfl, rfl, rfl⟩
    unfold pipeline.finish_pieces_loop
    rw [loop.eq_1]
    have hnb : core.slice.iter.IteratorSliceIter.next_back ⟨s, 0⟩ = ok (none, ⟨s, 0⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      rw [dite_eq_right (by rw [hs]; simp)]
    simp only [pipeline.finish_pieces_loop.body,
               core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
               hnb, bind_ok, uncurry_apply_pair]
  | @snoc xs left last joined final l k hv hl hfc hroom hj_fc hj_len hj_bytes _ ih =>
    intro s hs
    have hpos : 0 < s.val.length := by rw [hs]; simp
    have hlast_idx : s.val.length - 1 = xs.length := by rw [hs]; simp
    have hget_last : s.val[s.val.length - 1]'(by omega) = left := by simp [hs]
    have htake_eq : s.val.take (s.val.length - 1) = xs := by rw [hlast_idx, hs, List.take_left]
    let s' : Slice CoreCv := Slice.from (s.val.take (s.val.length - 1))
      (by rw [List.length_take]; exact le_trans (Nat.min_le_right ..) s.property)
    have hnb : core.slice.iter.IteratorSliceIter.next_back ⟨s, 0⟩ = ok (some left, ⟨s', 0⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next_back
      rw [dite_eq_left hpos]
      change ok (some (s.val[s.val.length - 1]'(by omega)), (⟨s', 0⟩ : core.slice.iter.Iter CoreCv)) =
             ok (some left, (⟨s', 0⟩ : core.slice.iter.Iter CoreCv))
      rw [hget_last]
    obtain ⟨joined', hj'_ok, hj'_fc, hj'_len, hj'_bytes⟩ :=
      hc.last_parent_cv_exact th left last l k hv hl hfc hroom
    have hjeq : joined' = joined := by
      cases joined' with | mk v1 f1 l1 => cases joined with | mk v2 f2 l2 =>
      have hv_eq : v1 = v2 := bytes_list_inj v1 v2 (by rw [hj'_bytes, hj_bytes])
      have hf_eq : f1 = f2 := UScalar.eq_of_val_eq (by rw [hj'_fc, hj_fc])
      have hl_eq : l1 = l2 := UScalar.eq_of_val_eq (by rw [hj'_len, hj_len])
      subst hv_eq; subst hf_eq; subst hl_eq; rfl
    rw [hjeq] at hj'_ok
    obtain ⟨out, hout_ok, hout_fc, hout_len, hout_bytes⟩ := ih s' (by rw [Slice.from_val, htake_eq])
    refine ⟨out, ?_, hout_fc, hout_len, hout_bytes⟩
    unfold pipeline.finish_pieces_loop
    rw [loop.eq_1]
    simp only [pipeline.finish_pieces_loop.body,
               core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
               hnb, blake3_servil_core.throughput.TreeHasher.last_parent_cv, hj'_ok,
               bind_ok, uncurry_apply_pair]
    exact hout_ok

/-- **Theorem (`ThreadsVerify.finish_pieces_c2sp`):** When `stack[..used]` has
    already settled to `used ≤ popcount64 count` (with `used ≥ 1`), `stack[0]` is
    at root left-child coordinate `(l, 0)`, `stack[1..used]` folds right-to-left
    onto `last` via `RightFold th _ last final` with `final.first_chunk = 2^l`
    and `1024 * 2^l + final.len = len`, `pipeline::finish_pieces` succeeds (in
    both `dev` and `release`) and returns the **exact C2SP `Blake3.output` root
    digest** `c2spRootBytes th stack[0].value final.value`! -/
theorem finish_pieces_c2sp [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (th : CoreTree) (stack : Slice CoreCv) (used : Usize) (count : U64)
    (last final : CoreLastCv) (len : U64) (l : Nat)
    (hsettled : used.val ≤ popcount64 count)
    (hpos : 1 ≤ used.val) (hle : used.val ≤ stack.val.length)
    (hvl : ValidPlace l 0)
    (hfirst : (stack.val[0]'(by omega)).place.val = placeNat l 0)
    (hrf : RightFold th ((stack.val.take used.val).drop 1) last final)
    (hfc : final.first_chunk.val = 2 ^ l)
    (hlen : 1024 * 2 ^ l + final.len.val = len.val) :
    ∃ h : CoreHash,
      pipeline.finish_pieces th stack used count last len = ok (h, stack) ∧
      bytes h.val = c2spRootBytes th (stack.val[0]'(by omega)).value final.value := by
  have hmerge := merge_pieces_noop th stack used count hsettled
  let pref : Slice CoreCv := Slice.from (stack.val.take used.val)
    (by rw [List.length_take]; exact le_trans (Nat.min_le_right ..) stack.property)
  have hslice_list : List.slice 0 used.val stack.val = stack.val.take used.val := by
    simp [List.slice]
  have hslice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice CoreCv) stack { «end» := used } = ok pref := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
               hle, ↓reduceIte, hslice_list, pref]
  have hpref_cons : pref.val = (stack.val[0]'(by omega)) :: (stack.val.take used.val).drop 1 := by
    rw [Slice.from_val]
    cases ht : stack.val.take used.val with
    | nil =>
      have : (stack.val.take used.val).length = 0 := by rw [ht]; rfl
      rw [List.length_take] at this; omega
    | cons x xs =>
      have hx : x = stack.val[0]'(by omega) := by
        have h0 : (stack.val.take used.val)[0]'(by rw [List.length_take]; omega) = x := by simp [ht]
        rw [List.getElem_take] at h0; exact h0.symm
      rw [hx]; simp
  let rest : Slice CoreCv := Slice.from ((stack.val.take used.val).drop 1)
    (by rw [List.length_drop, List.length_take]; exact le_trans (Nat.sub_le ..) (le_trans (Nat.min_le_right ..) stack.property))
  have hsplit : core.slice.Slice.split_first pref = ok (some (stack.val[0]'(by omega), rest)) := by
    unfold core.slice.Slice.split_first
    split
    · rename_i heq; rw [hpref_cons] at heq; cases heq
    · rename_i x xs heq
      rw [hpref_cons] at heq; injection heq with hx hxs
      subst hx; subst hxs; rfl
  obtain ⟨out, hout_ok, hout_fc, hout_len, hout_bytes⟩ :=
    finish_loop_ind hc th hrf rest (Slice.from_val _ _)
  have hout_eq : out = final := by
    cases out with | mk v1 f1 l1 => cases final with | mk v2 f2 l2 =>
    have hv := bytes_list_inj v1 v2 hout_bytes
    subst hv; subst hout_fc; subst hout_len; rfl
  rw [hout_eq] at hout_ok
  obtain ⟨h, hh_ok, hh_c2sp⟩ :=
    hc.root_hash_exact th (stack.val[0]'(by omega)) final l len hvl hfirst hfc hlen
  refine ⟨h, ?_, hh_c2sp⟩
  simp only [pipeline.finish_pieces, hmerge, uncurry_apply_pair, hslice, hsplit,
             core.option.Option.expect, ofOption, core.slice.Slice.iter,
             core.iter.traits.iterator.Iterator.rev.trait_default,
             core.iter.traits.iterator.Iterator.rev.default,
             hout_ok, blake3_servil_core.throughput.TreeHasher.root_hash, hh_ok, bind_ok]

/-- **Theorem (`ThreadsVerify.finish_pieces_empty_refused`):** Calling
    `pipeline::finish_pieces` with `used = 0` fails closed with `panic`. -/
theorem finish_pieces_empty_refused [ThreadsRuntime] (th : CoreTree)
    (stack : Slice CoreCv) (count : U64) (last : CoreLastCv) (len : U64) :
    pipeline.finish_pieces th stack 0#usize count last len = fail .panic := by
  have hmerge := merge_pieces_noop th stack 0#usize count (Nat.zero_le _)
  let pref : Slice CoreCv := Slice.from [] (Nat.zero_le _)
  have hslice_list : List.slice 0 (0#usize).val stack.val = [] := by
    simp [List.slice]
  have hslice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice CoreCv) stack { «end» := 0#usize } = ok pref := by
    have h0 : (0#usize).val ≤ stack.val.length := Nat.zero_le _
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
               h0, ↓reduceIte, hslice_list, pref]
  have hsplit : core.slice.Slice.split_first pref = ok none := by
    unfold core.slice.Slice.split_first; rfl
  simp only [pipeline.finish_pieces, hmerge, uncurry_apply_pair, hslice, hsplit,
             core.option.Option.expect, ofOption, bind_ok, bind_fail]

/-! ### 4. End-to-end `pipeline::fold_multi_cvs` C2SP Merkle-root proof -/

theorem leftCount_eq_pow2 {n r : Nat} (hlo : 2 ^ r < n) (hhi : n ≤ 2 ^ (r + 1)) :
    Blake3.leftCount n = 2 ^ r := by
  unfold Blake3.leftCount
  have hlog : (n - 1).log2 = r := by
    rw [Nat.log2_eq_iff (by omega)]
    exact ⟨by omega, by omega⟩
  rw [hlog]

def c2spParentCvList (th : CoreTree) (l r : List UInt8) : List UInt8 :=
  cvBytesOf (Blake3.parentNode (cvWords th.key) (modeWord th.flags)
    (Blake3.wordsLE ⟨l.toArray⟩ 0 8) (Blake3.wordsLE ⟨r.toArray⟩ 0 8)).cv

def c2spRootList (th : CoreTree) (l r : List UInt8) : ByteArray :=
  Blake3.output (Blake3.parentNode (cvWords th.key) (modeWord th.flags)
    (Blake3.wordsLE ⟨l.toArray⟩ 0 8) (Blake3.wordsLE ⟨r.toArray⟩ 0 8)) 32

/-- Independent top-down C2SP `Blake3.leftCount` Merkle CV over leaf CVs. -/
def merkleCv (th : CoreTree) (leaves : List (List UInt8)) : List UInt8 :=
  if _h : leaves.length ≤ 1 then leaves.headD []
  else
    let m := Blake3.leftCount leaves.length
    c2spParentCvList th (merkleCv th (leaves.take m)) (merkleCv th (leaves.drop m))
termination_by leaves.length
decreasing_by
  · simp only [List.length_take]; have := Blake3.leftCount_lt leaves.length (by omega); omega
  · simp only [List.length_drop]; have := Blake3.leftCount_pos leaves.length; omega

/-- Independent top-down C2SP `Blake3.output` root digest over `leaves` (`length ≥ 2`). -/
def merkleRoot (th : CoreTree) (leaves : List (List UInt8)) : ByteArray :=
  let m := Blake3.leftCount leaves.length
  c2spRootList th (merkleCv th (leaves.take m)) (merkleCv th (leaves.drop m))

theorem merkleCv_singleton (th : CoreTree) (c : List UInt8) : merkleCv th [c] = c := by
  rw [merkleCv]; simp

theorem merkleCv_split (th : CoreTree) {leaves : List (List UInt8)} {r : Nat}
    (hlo : 2 ^ r < leaves.length) (hhi : leaves.length ≤ 2 ^ (r + 1)) :
    merkleCv th leaves =
      c2spParentCvList th (merkleCv th (leaves.take (2 ^ r))) (merkleCv th (leaves.drop (2 ^ r))) := by
  have h2 : ¬ leaves.length ≤ 1 := by have := Nat.two_pow_pos r; omega
  rw [merkleCv, dite_eq_right h2, leftCount_eq_pow2 hlo hhi]

/-- Binary-counter subtree decomposition of `[0 .. m)`: one `(height_offset, index)`
    pair per 1-bit of `m`, in strictly descending order of height. -/
def chunksOf (m : Nat) : List (Nat × Nat) :=
  if _h : m = 0 then []
  else
    let hi := (chunksOf (m / 2)).map fun p => (p.1 + 1, p.2)
    if m % 2 = 0 then hi else hi ++ [(0, m - 1)]
termination_by m

theorem chunksOf_zero : chunksOf 0 = [] := by rw [chunksOf]; simp

theorem chunksOf_even (q : Nat) :
    chunksOf (2 * q) = (chunksOf q).map fun p => (p.1 + 1, p.2) := by
  by_cases hq : q = 0
  · subst hq; simp [chunksOf_zero]
  · rw [chunksOf, dite_eq_right (by omega : 2 * q ≠ 0)]
    have hdiv : 2 * q / 2 = q := by omega
    have hmod : 2 * q % 2 = 0 := by omega
    simp [hdiv, hmod]

theorem chunksOf_odd (q : Nat) :
    chunksOf (2 * q + 1) = chunksOf (2 * q) ++ [(0, 2 * q)] := by
  rw [chunksOf, dite_eq_right (by omega : 2 * q + 1 ≠ 0)]
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simp [hdiv, chunksOf_even]

private def chunksOfFuel : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, m =>
    if m = 0 then []
    else
      let hi := (chunksOfFuel fuel (m / 2)).map fun p => (p.1 + 1, p.2)
      if m % 2 = 0 then hi else hi ++ [(0, m - 1)]

private theorem chunksOf_eq_fuel : ∀ (fuel m : Nat), m < 2 ^ fuel → chunksOf m = chunksOfFuel fuel m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm; have hm0 : m = 0 := by omega
    subst hm0; rw [chunksOf_zero]; rfl
  | succ f ih =>
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [chunksOf_zero]; rfl
    · rw [chunksOf, dite_eq_right hm0]
      simp only [chunksOfFuel, hm0, ↓reduceIte]
      have hhalf : m / 2 < 2 ^ f := by rw [Nat.pow_succ] at hm; omega
      rw [ih (m / 2) hhalf]

private theorem chunksOfFuel_len_lt64 :
    ∀ m : Fin 64,
      (chunksOfFuel 6 m.val).length =
        popcount64 (UScalar.ofNatCore m.val (by rw [UScalarTy.U64_numBits_eq]; omega)) := by
  decide

private theorem chunksOfFuel_len_le5 : ∀ m : Fin 63, (chunksOfFuel 6 m.val).length ≤ 5 := by
  decide

private theorem chunksOf_one : chunksOf 1 = [(0, 0)] := by
  rw [chunksOf_eq_fuel 1 1 (by decide)]; rfl

private theorem pow_add2 (d : Nat) : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 :=
  Nat.pow_succ 2 (d + 1)

private theorem chunksOf_len_lt64 (m : Fin 64) :
    (chunksOf m.val).length =
      popcount64 (UScalar.ofNatCore m.val (by rw [UScalarTy.U64_numBits_eq]; omega)) := by
  rw [chunksOf_eq_fuel 6 m.val (by have := m.isLt; omega)]
  exact chunksOfFuel_len_lt64 m

private theorem chunksOf_len_le5 (m : Fin 63) : (chunksOf m.val).length ≤ 5 := by
  rw [chunksOf_eq_fuel 6 m.val (by have := m.isLt; omega)]
  exact chunksOfFuel_len_le5 m

private theorem log2_le_of_le {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have h1 : 2 ^ a.log2 ≤ a := Nat.log2_self_le ha
    have h2 : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
    have h3 : 2 ^ a.log2 < 2 ^ (b.log2 + 1) := by omega
    have h4 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp h3
    omega

private theorem chunksOf_len_pos (m : Nat) (hm : 0 < m) : 0 < (chunksOf m).length := by
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq' : m = 2 * q := by omega
    rw [hq', chunksOf_even, List.length_map]
    exact chunksOf_len_pos q (by omega)
  · rw [hq, chunksOf_odd]; simp
termination_by m

/-- `StackMatches th baseLevel leaves stack spec`: `stack[..spec.length]` holds
    the exact C2SP `merkleCv` and `placeNat` coordinates for every `(d, k)` in `spec`. -/
structure StackMatches (th : CoreTree) (baseLevel : Nat) (leaves : List (List UInt8))
    (stack : List CoreCv) (spec : List (Nat × Nat)) : Prop where
  len_le : spec.length ≤ stack.length
  entries : ∀ j (hj : j < spec.length),
    let (d, k) := spec[j]'hj
    ValidPlace (baseLevel + d) k ∧
    (stack[j]'(lt_of_lt_of_le hj len_le)).place.val = placeNat (baseLevel + d) k ∧
    (bytes (stack[j]'(lt_of_lt_of_le hj len_le)).value.val).data.toList =
      merkleCv th ((leaves.drop (k * 2 ^ d)).take (2 ^ d))

private theorem mul_pow_succ_t (a r : Nat) : a * 2 ^ (r + 1) = (2 * a) * 2 ^ r := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ r) 2, ← Nat.mul_assoc]

private theorem chunksOf_bound : ∀ (m j : Nat) (hj : j < (chunksOf m).length),
    (((chunksOf m)[j]'hj).2 + 1) * 2 ^ ((chunksOf m)[j]'hj).1 ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro j hj
    by_cases hm0 : m = 0
    · subst hm0; simp [chunksOf_zero] at hj
    · by_cases hme : m % 2 = 0
      · have hm2 : m = 2 * (m / 2) := by omega
        have hcm : chunksOf m = (chunksOf (m / 2)).map fun p => (p.1 + 1, p.2) := by
          conv => lhs; rw [hm2]; rw [chunksOf_even]
        have hj_half : j < (chunksOf (m / 2)).length := by rw [hcm, List.length_map] at hj; exact hj
        have hih := ihm (m / 2) (by omega) j hj_half
        have hge : (chunksOf m)[j]'hj =
            (((chunksOf (m / 2))[j]'hj_half).1 + 1, ((chunksOf (m / 2))[j]'hj_half).2) := by simp [hcm]
        rw [hge]; dsimp only
        rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
      · have hm2 : m = 2 * (m / 2) + 1 := by omega
        have hcm : chunksOf m = chunksOf (2 * (m / 2)) ++ [(0, 2 * (m / 2))] := by
          conv => lhs; rw [hm2]; rw [chunksOf_odd]
        by_cases hj_last : j < (chunksOf (2 * (m / 2))).length
        · have hih := ihm (2 * (m / 2)) (by omega) j hj_last
          have hge : (chunksOf m)[j]'hj = (chunksOf (2 * (m / 2)))[j]'hj_last := by
            simp [hcm, List.getElem_append_left hj_last]
          rw [hge]; omega
        · have hj_eq : j = (chunksOf (2 * (m / 2))).length := by
            rw [hcm, List.length_append, List.length_singleton] at hj; omega
          have hge : (chunksOf m)[j]'hj = (0, 2 * (m / 2)) := by simp [hcm, hj_eq]
          rw [hge]; simp; omega

private theorem chunksOf_succ_len_le : ∀ n : Nat, (chunksOf (n + 1)).length ≤ (chunksOf n).length + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases he : n % 2 = 0
    · have h1 := chunksOf_odd (n / 2)
      rw [show 2 * (n / 2) = n by omega] at h1
      rw [h1]; simp
    · set q := n / 2
      have h1 : chunksOf n = (chunksOf q).map (fun p => (p.1 + 1, p.2)) ++ [(0, 2 * q)] := by
        rw [show n = 2 * q + 1 by omega, chunksOf_odd, chunksOf_even]
      have h2 : chunksOf (n + 1) = (chunksOf (q + 1)).map fun p => (p.1 + 1, p.2) := by
        rw [show n + 1 = 2 * (q + 1) by omega, chunksOf_even]
      have hih := ih q (by omega)
      rw [h1, h2]; simp; omega

/-- Direct settlement of `pipeline::merge_pieces_loop` on `chunksOf n ++ [(0, n)]`
    down to `chunksOf (n + 1)` — preserving exact C2SP `StackMatches`. -/
private theorem merge_loop_settle [rt : ThreadsRuntime] (hc : ThreadsContract rt) (th : CoreTree) :
    ∀ (n baseLevel : Nat) (leaves : List (List UInt8)) (s e : Usize)
      (stack : Slice CoreCv) (used : Usize),
      (n + 1) ≤ leaves.length →
      baseLevel + (n + 1).log2 ≤ 53 →
      ValidPlace baseLevel n →
      used.val = (chunksOf n).length + 1 →
      s.val + (used.val - (chunksOf (n + 1)).length) = e.val →
      StackMatches th baseLevel leaves stack.val (chunksOf n ++ [(0, n)]) →
      ∃ (used' : Usize) (stack' : Slice CoreCv),
        pipeline.merge_pieces_loop ⟨s, e⟩ th stack used = ok (used', stack') ∧
        used'.val = (chunksOf (n + 1)).length ∧
        stack'.val.length = stack.val.length ∧
        StackMatches th baseLevel leaves stack'.val (chunksOf (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro baseLevel leaves s e stack used hlen hbl hv hused hse hsm
    by_cases heven : n % 2 = 0
    · have hco : chunksOf (n + 1) = chunksOf n ++ [(0, n)] := by
        have h1 := chunksOf_odd (n / 2)
        rw [show 2 * (n / 2) = n by omega] at h1; exact h1
      have hlen_eq : (chunksOf (n + 1)).length = (chunksOf n).length + 1 := by rw [hco]; simp
      have hge : e.val ≤ s.val := by omega
      refine ⟨used, stack, ?_, by omega, rfl, by rw [hco]; exact hsm⟩
      unfold pipeline.merge_pieces_loop
      rw [loop.eq_1]
      simp only [pipeline.merge_pieces_loop.body, range_next_done s e hge, bind_ok, uncurry_apply_pair]
    · set q := n / 2
      have hn_eq : n = 2 * q + 1 := by omega
      have hnp1_eq : n + 1 = 2 * (q + 1) := by omega
      have hco_n : chunksOf n = chunksOf (2 * q) ++ [(0, 2 * q)] := by rw [hn_eq]; exact chunksOf_odd q
      have hco_np1 : chunksOf (n + 1) = (chunksOf (q + 1)).map fun p => (p.1 + 1, p.2) := by
        rw [hnp1_eq]; exact chunksOf_even (q + 1)
      have hco_2q : chunksOf (2 * q) = (chunksOf q).map fun p => (p.1 + 1, p.2) := chunksOf_even q
      have hlen_n : (chunksOf n).length = (chunksOf q).length + 1 := by rw [hco_n, hco_2q]; simp
      have hlen_np1 : (chunksOf (n + 1)).length = (chunksOf (q + 1)).length := by rw [hco_np1, List.length_map]
      have hle_q := chunksOf_succ_len_le q
      have hs_lt : s.val < e.val := by omega
      have hused_le : used.val ≤ stack.val.length := by
        have := hsm.1; simp at this; omega
      obtain ⟨s1, hs1_next, hs1_v⟩ := range_next_lt s e hs_lt
      obtain ⟨i2, ⟨hi2_ok, hi2_w⟩, hi2_v⟩ := sub_usize_both used 2#usize (by change 2 ≤ used.val; omega)
      obtain ⟨i1, ⟨hi1_ok, hi1_w⟩, hi1_v⟩ := sub_usize_both used 1#usize (by change 1 ≤ used.val; omega)
      have hi2_nat : i2.val = (chunksOf q).length := by change i2.val = used.val - 2 at hi2_v; omega
      have hi1_nat : i1.val = (chunksOf q).length + 1 := by change i1.val = used.val - 1 at hi1_v; omega
      have hspec_eq : chunksOf n ++ [(0, n)] =
          ((chunksOf q).map fun p => (p.1 + 1, p.2)) ++ [(0, 2 * q), (0, 2 * q + 1)] := by
        rw [hco_n, hco_2q, hn_eq, List.append_assoc]; rfl
      have hL_spec := hsm.2 ((chunksOf q).length) (by rw [hspec_eq]; simp)
      have hR_spec := hsm.2 ((chunksOf q).length + 1) (by rw [hspec_eq]; simp)
      have hgetL : (chunksOf n ++ [(0, n)])[(chunksOf q).length]'(by rw [hspec_eq]; simp) = (0, 2 * q) := by simp [hspec_eq]
      have hgetR : (chunksOf n ++ [(0, n)])[(chunksOf q).length + 1]'(by rw [hspec_eq]; simp) = (0, 2 * q + 1) := by simp [hspec_eq]
      rw [hgetL] at hL_spec; rw [hgetR] at hR_spec
      have hvp_par : ValidPlace (baseLevel + 1) q := by
        rcases hv with ⟨_, hq_lt⟩
        have hbl1 : baseLevel + 1 ≤ 53 := by
          have hlog : 1 ≤ (n + 1).log2 := by
            by_contra h0; have h0' : (n + 1).log2 = 0 := by omega
            have hlt := Nat.lt_log2_self (n := n + 1); rw [h0'] at hlt; omega
          omega
        refine ⟨hbl1, ?_⟩
        rw [show baseLevel + 1 + 10 = (baseLevel + 10) + 1 by omega,
            show 2 ^ (baseLevel + 10 + 1) = 2 ^ (baseLevel + 10) * 2 from Nat.pow_succ _ _,
            ← Nat.div_div_eq_div_mul]; omega
      have hget2 : Slice.index_usize stack i2 = ok (stack.val[(chunksOf q).length]'(by omega)) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hi2_nat,
                   List.getElem?_eq_getElem (by omega : (chunksOf q).length < stack.val.length)]
      have hget1 : Slice.index_usize stack i1 = ok (stack.val[(chunksOf q).length + 1]'(by omega)) := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hi1_nat,
                   List.getElem?_eq_getElem (by omega : (chunksOf q).length + 1 < stack.val.length)]
      obtain ⟨par, hpar_ok, hpar_pl, hpar_b⟩ :=
        hc.parent_cv_exact th _ _ baseLevel q hvp_par hL_spec.2.1 hR_spec.2.1
      let stack1 : Slice CoreCv :=
        Slice.from (stack.val.set ((chunksOf q).length) par) (by rw [List.length_set]; exact stack.property)
      have hupd : Slice.update stack i2 par = ok stack1 := by
        simp only [Slice.update, hi2_nat,
                   List.getElem?_eq_getElem (by omega : (chunksOf q).length < stack.val.length), stack1]
      let pairLeaves : List (List UInt8) :=
        (List.range (q + 1)).map fun j => merkleCv th ((leaves.drop (2 * j)).take 2)
      have hpl_len : pairLeaves.length = q + 1 := by simp [pairLeaves]
      have hpl_sub : ∀ (d k : Nat), (k + 1) * 2 ^ d ≤ q + 1 →
          merkleCv th ((pairLeaves.drop (k * 2 ^ d)).take (2 ^ d)) =
          merkleCv th ((leaves.drop (k * 2 ^ (d + 1))).take (2 ^ (d + 1))) := by
        intro d
        induction d with
        | zero =>
          intro k hk
          simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one] at hk ⊢
          have htk : (pairLeaves.drop k).take 1 = [pairLeaves[k]'(by omega)] := by
            apply List.ext_getElem
            · simp [hpl_len]; omega
            · intro j hj1 hj2; have hj0 : j = 0 := by simp at hj2; omega
              subst hj0; simp
          rw [htk, merkleCv_singleton]
          simp [pairLeaves, Nat.mul_comm]
        | succ d' ihd =>
          intro k hk
          have hlen_p : ((pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))).length = 2 ^ (d' + 1) := by
            rw [List.length_take, List.length_drop, hpl_len]
            have : k * 2 ^ (d' + 1) + 2 ^ (d' + 1) = (k + 1) * 2 ^ (d' + 1) := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hlen_l : ((leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))).length = 2 ^ (d' + 2) := by
            rw [List.length_take, List.length_drop]
            have h1 : k * 2 ^ (d' + 2) + 2 ^ (d' + 2) = (k + 1) * 2 ^ (d' + 2) := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : (k + 1) * 2 ^ (d' + 2) = ((k + 1) * 2 ^ (d' + 1)) * 2 := by
              rw [pow_add2, ← Nat.mul_assoc]
            omega
          have hpos_d' := Nat.two_pow_pos d'
          have hpos_d1 := Nat.two_pow_pos (d' + 1)
          rw [merkleCv_split th (leaves := (pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))) (r := d')
                (by rw [hlen_p, Nat.pow_succ]; omega) (by rw [hlen_p]),
              merkleCv_split th (leaves := (leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))) (r := d' + 1)
                (by rw [hlen_l, pow_add2]; omega) (by rw [hlen_l])]
          have ht1 : ((pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))).take (2 ^ d') =
              (pairLeaves.drop ((2 * k) * 2 ^ d')).take (2 ^ d') := by
            rw [List.take_take, Nat.min_eq_left (by rw [Nat.pow_succ]; omega), mul_pow_succ_t]
          have hd1 : ((pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))).drop (2 ^ d') =
              (pairLeaves.drop ((2 * k + 1) * 2 ^ d')).take (2 ^ d') := by
            rw [List.drop_take, List.drop_drop, show 2 ^ (d' + 1) - 2 ^ d' = 2 ^ d' by rw [Nat.pow_succ]; omega,
                mul_pow_succ_t, show 2 * k * 2 ^ d' + 2 ^ d' = (2 * k + 1) * 2 ^ d' by rw [Nat.add_mul, Nat.one_mul]]
          have ht2 : ((leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))).take (2 ^ (d' + 1)) =
              (leaves.drop ((2 * k) * 2 ^ (d' + 1))).take (2 ^ (d' + 1)) := by
            rw [List.take_take, Nat.min_eq_left (by rw [pow_add2]; omega), mul_pow_succ_t]
          have hd2 : ((leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))).drop (2 ^ (d' + 1)) =
              (leaves.drop ((2 * k + 1) * 2 ^ (d' + 1))).take (2 ^ (d' + 1)) := by
            rw [List.drop_take, List.drop_drop, show 2 ^ (d' + 2) - 2 ^ (d' + 1) = 2 ^ (d' + 1) by rw [pow_add2]; omega,
                mul_pow_succ_t, show 2 * k * 2 ^ (d' + 1) + 2 ^ (d' + 1) = (2 * k + 1) * 2 ^ (d' + 1) by
                  rw [Nat.add_mul, Nat.one_mul]]
          rw [ht1, hd1, ht2, hd2]
          have hk2 : (2 * k + 2) * 2 ^ d' = (k + 1) * 2 ^ (d' + 1) := by
            rw [show 2 * k + 2 = 2 * (k + 1) by omega]; exact (mul_pow_succ_t (k + 1) d').symm
          have hkL : (2 * k + 1) * 2 ^ d' ≤ q + 1 := by
            have := Nat.mul_le_mul_right (2 ^ d') (by omega : 2 * k + 1 ≤ 2 * k + 2); omega
          have hkR : (2 * k + 1 + 1) * 2 ^ d' ≤ q + 1 := by
            rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hk2]; exact hk
          rw [ihd (2 * k) hkL, ihd (2 * k + 1) hkR]
      have hlog_q : (q + 1).log2 + 1 = (n + 1).log2 := by
        have h1 : 2 ^ (q + 1).log2 ≤ q + 1 := Nat.log2_self_le (by omega)
        have h2 : q + 1 < 2 ^ ((q + 1).log2 + 1) := Nat.lt_log2_self
        have hlo : 2 ^ ((q + 1).log2 + 1) ≤ n + 1 := by rw [Nat.pow_succ]; omega
        have hhi : n + 1 < 2 ^ ((q + 1).log2 + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        have := (Nat.log2_eq_iff (by omega : n + 1 ≠ 0)).mpr ⟨hlo, hhi⟩; omega
      have hsm1 : StackMatches th (baseLevel + 1) pairLeaves stack1.val (chunksOf q ++ [(0, q)]) := by
        refine ⟨by rw [Slice.from_val, List.length_set]; simp; omega, ?_⟩
        intro j hj
        simp only [stack1, Slice.from_val]
        by_cases hjq : j < (chunksOf q).length
        · have hne : (chunksOf q).length ≠ j := by omega
          simp only [List.getElem_append_left hjq, List.getElem_set_ne hne]
          have hspec_j := hsm.2 j (by rw [hspec_eq]; simp; omega)
          have hgj : (chunksOf n ++ [(0, n)])[j]'(by rw [hspec_eq]; simp; omega) =
              (((chunksOf q)[j]'hjq).1 + 1, ((chunksOf q)[j]'hjq).2) := by
            simp [hspec_eq, List.getElem_append_left (by simp; exact hjq : j < ((chunksOf q).map _).length)]
          rw [hgj] at hspec_j
          dsimp only at hspec_j ⊢
          have hdk := chunksOf_bound q j hjq
          have hsub := hpl_sub ((chunksOf q)[j]'hjq).1 ((chunksOf q)[j]'hjq).2 (by omega)
          rw [show baseLevel + 1 + ((chunksOf q)[j]'hjq).1 = baseLevel + (((chunksOf q)[j]'hjq).1 + 1) by omega]
          exact ⟨hspec_j.1, hspec_j.2.1, by rw [hspec_j.2.2, hsub]⟩
        · have hj_eq : j = (chunksOf q).length := by simp at hj; omega
          subst hj_eq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
                     List.getElem_set_self, Nat.add_zero]
          refine ⟨hvp_par, hpar_pl, ?_⟩
          rw [hpar_b]
          have hpair_at : (pairLeaves.drop (q * 2 ^ 0)).take (2 ^ 0) = [merkleCv th ((leaves.drop (2 * q)).take 2)] := by
            simp only [Nat.pow_zero, Nat.mul_one]
            apply List.ext_getElem
            · simp [hpl_len]
            · intro i hi1 hi2; have hi0 : i = 0 := by simp at hi2; omega
              subst hi0; simp [pairLeaves]
          rw [hpair_at, merkleCv_singleton]
          have htk2_len : ((leaves.drop (2 * q)).take 2).length = 2 := by
            rw [List.length_take, List.length_drop]; omega
          rw [merkleCv_split th (r := 0) (by rw [htk2_len]; decide) (by rw [htk2_len]; decide)]
          have htL : ((leaves.drop (2 * q)).take 2).take (2 ^ 0) = (leaves.drop (2 * q * 2 ^ 0)).take (2 ^ 0) := by
            simp [List.take_take]
          have htR : ((leaves.drop (2 * q)).take 2).drop (2 ^ 0) = (leaves.drop ((2 * q + 1) * 2 ^ 0)).take (2 ^ 0) := by
            simp [List.drop_take, List.drop_drop]
          rw [htL, htR, ← hL_spec.2.2, ← hR_spec.2.2]; rfl
      obtain ⟨used', stack', hloop', hused', hlen', hsm'⟩ :=
        ih q (by omega) (baseLevel + 1) pairLeaves s1 e stack1 i1 (by rw [hpl_len]) (by omega) hvp_par
          hi1_nat (by omega) hsm1
      have hbody : pipeline.merge_pieces_loop.body th ⟨s, e⟩ stack used = ok (.cont (⟨s1, e⟩, stack1, i1)) := by
        have hi2_lift : Std.lift (Std.Usize.wrapping_sub used 2#usize) = ok i2 := congrArg ok hi2_w
        have hi1_lift : Std.lift (Std.Usize.wrapping_sub used 1#usize) = ok i1 := congrArg ok hi1_w
        simp only [pipeline.merge_pieces_loop.body, hs1_next, uncurry_apply_pair,
                   And.intro hi2_ok hi2_lift, hget2, And.intro hi1_ok hi1_lift, hget1,
                   blake3_servil_core.throughput.TreeHasher.parent_cv, hpar_ok, hupd, bind_ok]
      refine ⟨used', stack', ?_, by rw [hused', hlen_np1],
              by rw [hlen', Slice.from_val, List.length_set], ?_⟩
      · unfold pipeline.merge_pieces_loop; rw [loop.eq_1]; simp only [hbody, bind_ok]; exact hloop'
      · refine ⟨by rw [hco_np1, List.length_map]; exact hsm'.1, ?_⟩
        intro j hj
        have hjq : j < (chunksOf (q + 1)).length := by rw [hco_np1, List.length_map] at hj; exact hj
        have hget_map : (chunksOf (n + 1))[j]'hj =
            (((chunksOf (q + 1))[j]'hjq).1 + 1, ((chunksOf (q + 1))[j]'hjq).2) := by simp [hco_np1]
        rw [hget_map]; dsimp only
        have hsp := hsm'.2 j hjq
        dsimp only at hsp
        have hdk := chunksOf_bound (q + 1) j hjq
        have hsub := hpl_sub ((chunksOf (q + 1))[j]'hjq).1 ((chunksOf (q + 1))[j]'hjq).2 hdk
        rw [show baseLevel + (((chunksOf (q + 1))[j]'hjq).1 + 1) = baseLevel + 1 + ((chunksOf (q + 1))[j]'hjq).1 by omega]
        exact ⟨hsp.1, hsp.2.1, by rw [hsp.2.2, hsub]⟩



private theorem merge_pieces_settle [rt : ThreadsRuntime] (hc : ThreadsContract rt) (th : CoreTree)
    (n baseLevel : Nat) (leaves : List (List UInt8)) (stack : Slice CoreCv) (used : Usize)
    (count : U64) (hcnt : count.val = n + 1) (hn64 : n + 1 < 64)
    (hlen : n + 1 ≤ leaves.length) (hbl : baseLevel + (n + 1).log2 ≤ 53)
    (hv : ValidPlace baseLevel n) (hused : used.val = (chunksOf n).length + 1)
    (hsm : StackMatches th baseLevel leaves stack.val (chunksOf n ++ [(0, n)])) :
    ∃ (used' : Usize) (stack' : Slice CoreCv),
      pipeline.merge_pieces th stack used count = ok (used', stack') ∧
      used'.val = (chunksOf (n + 1)).length ∧
      stack'.val.length = stack.val.length ∧
      StackMatches th baseLevel leaves stack'.val (chunksOf (n + 1)) := by
  have hpc_eq : popcount64 count = (chunksOf (n + 1)).length := by
    have hfin := chunksOf_len_lt64 ⟨n + 1, hn64⟩
    have hceq : count = UScalar.ofNatCore (n + 1) (by rw [UScalarTy.U64_numBits_eq]; omega) :=
      UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq]; exact hcnt)
    rw [hceq, ← hfin]
  have hpc_le := popcount64_le count
  have hnb := usize_numBits_ge32
  have hcast : (UScalar.cast .Usize (UScalar.ofNatCore (popcount64 count)
      (by rw [UScalarTy.U32_numBits_eq]; omega))).val = popcount64 count := by
    rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : popcount64 count < 2 ^ 32)
      (Nat.pow_le_pow_right (by decide) hnb))
  let merges := core.num.Usize.saturating_sub used
    (UScalar.cast .Usize (UScalar.ofNatCore (popcount64 count) (by rw [UScalarTy.U32_numBits_eq]; omega)))
  have hmerges_v : merges.val = used.val - (chunksOf (n + 1)).length := by
    dsimp [merges]; rw [sat_sub_val, hcast, hpc_eq]
  obtain ⟨used', stack', hloop, hused', hlen', hsm'⟩ :=
    merge_loop_settle hc th n baseLevel leaves 0#usize merges stack used hlen hbl hv hused
      (by change 0 + _ = merges.val; omega) hsm
  have hco : core.num.U64.count_ones count = ok (UScalar.ofNatCore (popcount64 count)
      (by rw [UScalarTy.U32_numBits_eq]; omega)) := rfl
  refine ⟨used', stack', ?_, hused', hlen', hsm'⟩
  simp only [pipeline.merge_pieces, hco, Std.lift, bind_ok]
  exact hloop

/-- The first entry of `chunksOf N` (`N ≥ 1`) is `(N.log2, 0)` and every subsequent
    entry folds right-to-left onto `last` (covering `[N .. N + 1)`) via `RightFold`
    to yield `final` with `first_chunk = 2^(baseLevel + N.log2)`,
    `1024 * 2^(baseLevel + N.log2) + final.len = len`, and CV `merkleCv th (leaves.drop (2 ^ N.log2))`! -/
private theorem chunksOf_head (m : Nat) (hm : 1 ≤ m) :
    (chunksOf m)[0]'(chunksOf_len_pos m hm) = (m.log2, 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [chunksOf_one]
    · have hm2 : 2 ≤ m := by omega
      have hlog : (m / 2).log2 + 1 = m.log2 := by
        have h1 : 2 ^ (m / 2).log2 ≤ m / 2 := Nat.log2_self_le (by omega)
        have h2 : m / 2 < 2 ^ ((m / 2).log2 + 1) := Nat.lt_log2_self
        have hlo : 2 ^ ((m / 2).log2 + 1) ≤ m := by rw [Nat.pow_succ]; omega
        have hhi : m < 2 ^ ((m / 2).log2 + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        have := (Nat.log2_eq_iff (by omega : m ≠ 0)).mpr ⟨hlo, hhi⟩; omega
      have hih := ih (m / 2) (by omega) (by omega)
      by_cases he : m % 2 = 0
      · have hcm : chunksOf m = (chunksOf (m / 2)).map fun p => (p.1 + 1, p.2) := by
          conv => lhs; rw [show m = 2 * (m / 2) by omega]; rw [chunksOf_even]
        simp only [hcm, List.getElem_map, hih, hlog]
      · have hcm : chunksOf m = (chunksOf (m / 2)).map (fun p => (p.1 + 1, p.2)) ++ [(0, 2 * (m / 2))] := by
          conv => lhs; rw [show m = 2 * (m / 2) + 1 by omega]; rw [chunksOf_odd, chunksOf_even]
        have hpos_half := chunksOf_len_pos (m / 2) (by omega)
        have hlt_map : 0 < ((chunksOf (m / 2)).map fun p => (p.1 + 1, p.2)).length := by
          rw [List.length_map]; exact hpos_half
        simp only [hcm, List.getElem_append_left hlt_map, List.getElem_map, hih, hlog]

private theorem chunksOf_rightFold (th : CoreTree) :
    ∀ (m baseLevel : Nat) (leaves : List (List UInt8)) (stack : List CoreCv)
      (last : CoreLastCv) (len : U64),
      1 ≤ m →
      leaves.length = m + 1 →
      baseLevel + m.log2 ≤ 53 →
      StackMatches th baseLevel leaves stack (chunksOf m) →
      last.first_chunk.val = m * 2 ^ baseLevel →
      1024 * m * 2 ^ baseLevel + last.len.val = len.val →
      (bytes last.value.val).data.toList = merkleCv th (leaves.drop m) →
      ∃ final : CoreLastCv,
        RightFold th ((stack.take (chunksOf m).length).drop 1) last final ∧
        final.first_chunk.val = 2 ^ (baseLevel + m.log2) ∧
        1024 * 2 ^ (baseLevel + m.log2) + final.len.val = len.val ∧
        (bytes final.value.val).data.toList = merkleCv th (leaves.drop (2 ^ m.log2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro baseLevel leaves stack last len hm hlen hbl hsm hfc hll hcv
    by_cases hm1 : m = 1
    · subst hm1
      have hlen1 : (chunksOf 1).length = 1 := by simp [chunksOf_one]
      have hnil : (stack.take (chunksOf 1).length).drop 1 = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [List.length_take, hlen1]
      rw [hnil]
      refine ⟨last, RightFold.nil last, ?_, ?_, ?_⟩
      · simpa using hfc
      · simpa using hll
      · simpa using hcv
    · have hm2 : 2 ≤ m := by omega
      set q := m / 2
      have hlog : q.log2 + 1 = m.log2 := by
        have h1 : 2 ^ q.log2 ≤ q := Nat.log2_self_le (by omega)
        have h2 : q < 2 ^ (q.log2 + 1) := Nat.lt_log2_self
        have hlo : 2 ^ (q.log2 + 1) ≤ m := by rw [Nat.pow_succ]; omega
        have hhi : m < 2 ^ (q.log2 + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        have := (Nat.log2_eq_iff (by omega : m ≠ 0)).mpr ⟨hlo, hhi⟩; omega
      let pairLeaves : List (List UInt8) :=
        ((List.range q).map fun j => merkleCv th ((leaves.drop (2 * j)).take 2)) ++
          [merkleCv th (leaves.drop (2 * q))]
      have hpl_len : pairLeaves.length = q + 1 := by simp [pairLeaves]
      have hpl_sub : ∀ (d k : Nat), (k + 1) * 2 ^ d ≤ q →
          merkleCv th ((pairLeaves.drop (k * 2 ^ d)).take (2 ^ d)) =
          merkleCv th ((leaves.drop (k * 2 ^ (d + 1))).take (2 ^ (d + 1))) := by
        intro d
        induction d with
        | zero =>
          intro k hk
          simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one] at hk ⊢
          have htk : (pairLeaves.drop k).take 1 = [pairLeaves[k]'(by omega)] := by
            apply List.ext_getElem
            · simp [hpl_len]; omega
            · intro j hj1 hj2; have hj0 : j = 0 := by simp at hj2; omega
              subst hj0; simp
          rw [htk, merkleCv_singleton]
          simp only [pairLeaves, List.getElem_append_left (by simp; omega : k < ((List.range q).map _).length),
                     List.getElem_map, List.getElem_range]
          rw [Nat.mul_comm]
        | succ d' ihd =>
          intro k hk
          have hlen_p : ((pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))).length = 2 ^ (d' + 1) := by
            rw [List.length_take, List.length_drop, hpl_len]
            have : k * 2 ^ (d' + 1) + 2 ^ (d' + 1) = (k + 1) * 2 ^ (d' + 1) := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hlen_l : ((leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))).length = 2 ^ (d' + 2) := by
            rw [List.length_take, List.length_drop, hlen]
            have h1 : k * 2 ^ (d' + 2) + 2 ^ (d' + 2) = (k + 1) * 2 ^ (d' + 2) := by rw [Nat.add_mul, Nat.one_mul]
            have h2 : (k + 1) * 2 ^ (d' + 2) = ((k + 1) * 2 ^ (d' + 1)) * 2 := by
              rw [pow_add2, ← Nat.mul_assoc]
            omega
          have hpos_d' := Nat.two_pow_pos d'
          have hpos_d1 := Nat.two_pow_pos (d' + 1)
          rw [merkleCv_split th (leaves := (pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))) (r := d')
                (by rw [hlen_p, Nat.pow_succ]; omega) (by rw [hlen_p]),
              merkleCv_split th (leaves := (leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))) (r := d' + 1)
                (by rw [hlen_l, pow_add2]; omega) (by rw [hlen_l])]
          have ht1 : ((pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))).take (2 ^ d') =
              (pairLeaves.drop ((2 * k) * 2 ^ d')).take (2 ^ d') := by
            rw [List.take_take, Nat.min_eq_left (by rw [Nat.pow_succ]; omega), mul_pow_succ_t]
          have hd1 : ((pairLeaves.drop (k * 2 ^ (d' + 1))).take (2 ^ (d' + 1))).drop (2 ^ d') =
              (pairLeaves.drop ((2 * k + 1) * 2 ^ d')).take (2 ^ d') := by
            rw [List.drop_take, List.drop_drop, show 2 ^ (d' + 1) - 2 ^ d' = 2 ^ d' by rw [Nat.pow_succ]; omega,
                mul_pow_succ_t, show 2 * k * 2 ^ d' + 2 ^ d' = (2 * k + 1) * 2 ^ d' by rw [Nat.add_mul, Nat.one_mul]]
          have ht2 : ((leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))).take (2 ^ (d' + 1)) =
              (leaves.drop ((2 * k) * 2 ^ (d' + 1))).take (2 ^ (d' + 1)) := by
            rw [List.take_take, Nat.min_eq_left (by rw [pow_add2]; omega), mul_pow_succ_t]
          have hd2 : ((leaves.drop (k * 2 ^ (d' + 2))).take (2 ^ (d' + 2))).drop (2 ^ (d' + 1)) =
              (leaves.drop ((2 * k + 1) * 2 ^ (d' + 1))).take (2 ^ (d' + 1)) := by
            rw [List.drop_take, List.drop_drop, show 2 ^ (d' + 2) - 2 ^ (d' + 1) = 2 ^ (d' + 1) by rw [pow_add2]; omega,
                mul_pow_succ_t, show 2 * k * 2 ^ (d' + 1) + 2 ^ (d' + 1) = (2 * k + 1) * 2 ^ (d' + 1) by
                  rw [Nat.add_mul, Nat.one_mul]]
          rw [ht1, hd1, ht2, hd2]
          have hk2 : (2 * k + 2) * 2 ^ d' = (k + 1) * 2 ^ (d' + 1) := by
            rw [show 2 * k + 2 = 2 * (k + 1) by omega]; exact (mul_pow_succ_t (k + 1) d').symm
          have hkL : (2 * k + 1) * 2 ^ d' ≤ q := by
            have := Nat.mul_le_mul_right (2 ^ d') (by omega : 2 * k + 1 ≤ 2 * k + 2); omega
          have hkR : (2 * k + 1 + 1) * 2 ^ d' ≤ q := by
            rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hk2]; exact hk
          rw [ihd (2 * k) hkL, ihd (2 * k + 1) hkR]
      have hpl_drop : ∀ (a : Nat), a ≤ q →
          merkleCv th (pairLeaves.drop a) = merkleCv th (leaves.drop (2 * a)) := by
        intro a ha
        induction hd_rem : q - a using Nat.strong_induction_on generalizing a with
        | _ rem ihd =>
          by_cases haq : a = q
          · subst haq
            have hdp : pairLeaves.drop q = [merkleCv th (leaves.drop (2 * q))] := by
              simp only [pairLeaves]
              have hl : ((List.range q).map fun j => merkleCv th ((leaves.drop (2 * j)).take 2)).length = q := by simp
              rw [List.drop_append, hl, List.drop_of_length_le (by rw [hl]), Nat.sub_self, List.drop_zero, List.nil_append]
            rw [hdp, merkleCv_singleton]
          · have halt : a < q := by omega
            have hrem_pos : 1 ≤ q - a := by omega
            set r := (q - a).log2 with hr
            have hr_lo : 2 ^ r ≤ q - a := by rw [hr]; exact Nat.log2_self_le (by omega)
            have hr_hi : q - a < 2 ^ (r + 1) := by rw [hr]; exact Nat.lt_log2_self
            have hlo_p : 2 ^ r < (pairLeaves.drop a).length := by
              rw [List.length_drop, hpl_len]; omega
            have hhi_p : (pairLeaves.drop a).length ≤ 2 ^ (r + 1) := by
              rw [List.length_drop, hpl_len]; omega
            have hlo_l : 2 ^ (r + 1) < (leaves.drop (2 * a)).length := by
              rw [List.length_drop, hlen, Nat.pow_succ]; omega
            have hhi_l : (leaves.drop (2 * a)).length ≤ 2 ^ (r + 2) := by
              rw [List.length_drop, hlen, pow_add2]; omega
            rw [merkleCv_split th (leaves := pairLeaves.drop a) (r := r) hlo_p hhi_p,
                merkleCv_split th (leaves := leaves.drop (2 * a)) (r := r + 1) hlo_l hhi_l]
            have hpos_r := Nat.two_pow_pos r
            have htake_eq : merkleCv th ((pairLeaves.drop a).take (2 ^ r)) =
                merkleCv th ((leaves.drop (2 * a)).take (2 ^ (r + 1))) := by
              -- Both are complete binary trees of `2^r` pairs = `2^(r+1)` leaves!
              have hsub_gen : ∀ (d start : Nat), start + 2 ^ d ≤ q →
                  merkleCv th ((pairLeaves.drop start).take (2 ^ d)) =
                  merkleCv th ((leaves.drop (2 * start)).take (2 ^ (d + 1))) := by
                intro d
                induction d with
                | zero =>
                  intro start hst
                  simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one] at hst ⊢
                  have htk : (pairLeaves.drop start).take 1 = [pairLeaves[start]'(by omega)] := by
                    apply List.ext_getElem
                    · simp [hpl_len]; omega
                    · intro j hj1 hj2; have hj0 : j = 0 := by simp at hj2; omega
                      subst hj0; simp
                  rw [htk, merkleCv_singleton]
                  simp only [pairLeaves, List.getElem_append_left (by simp; omega : start < ((List.range q).map _).length),
                             List.getElem_map, List.getElem_range]
                | succ d' ihs =>
                  intro start hst
                  have hlen1 : ((pairLeaves.drop start).take (2 ^ (d' + 1))).length = 2 ^ (d' + 1) := by
                    rw [List.length_take, List.length_drop, hpl_len]; omega
                  have hlen2 : ((leaves.drop (2 * start)).take (2 ^ (d' + 2))).length = 2 ^ (d' + 2) := by
                    rw [List.length_take, List.length_drop, hlen, pow_add2]; omega
                  have hp' := Nat.two_pow_pos d'
                  have hp1 := Nat.two_pow_pos (d' + 1)
                  rw [merkleCv_split th (leaves := (pairLeaves.drop start).take (2 ^ (d' + 1))) (r := d')
                        (by rw [hlen1, Nat.pow_succ]; omega) (by rw [hlen1]),
                      merkleCv_split th (leaves := (leaves.drop (2 * start)).take (2 ^ (d' + 2))) (r := d' + 1)
                        (by rw [hlen2, pow_add2]; omega) (by rw [hlen2])]
                  rw [List.take_take, Nat.min_eq_left (by rw [Nat.pow_succ]; omega),
                      List.drop_take, List.drop_drop, show 2 ^ (d' + 1) - 2 ^ d' = 2 ^ d' by rw [Nat.pow_succ]; omega,
                      List.take_take, Nat.min_eq_left (by rw [pow_add2]; omega),
                      List.drop_take, List.drop_drop, show 2 ^ (d' + 2) - 2 ^ (d' + 1) = 2 ^ (d' + 1) by rw [pow_add2]; omega]
                  rw [show 2 * start + 2 ^ (d' + 1) = 2 * (start + 2 ^ d') by rw [Nat.pow_succ]; omega]
                  rw [ihs start (by rw [Nat.pow_succ] at hst; omega),
                      ihs (start + 2 ^ d') (by rw [Nat.pow_succ] at hst; omega)]
              exact hsub_gen r a (by omega)
            rw [htake_eq, List.drop_drop, List.drop_drop,
                show 2 * a + 2 ^ (r + 1) = 2 * (a + 2 ^ r) by rw [Nat.pow_succ]; omega]
            rw [ihd (q - (a + 2 ^ r)) (by omega) (a + 2 ^ r) (by omega) rfl]
      have hsm_q : StackMatches th (baseLevel + 1) pairLeaves stack (chunksOf q) := by
        have hlen_le : (chunksOf q).length ≤ (chunksOf m).length := by
          by_cases he : m % 2 = 0
          · have hcm : chunksOf m = (chunksOf q).map fun p => (p.1 + 1, p.2) := by
              conv => lhs; rw [show m = 2 * q by omega]; rw [chunksOf_even]
            rw [hcm, List.length_map]
          · have hcm : chunksOf m = (chunksOf q).map (fun p => (p.1 + 1, p.2)) ++ [(0, 2 * q)] := by
              conv => lhs; rw [show m = 2 * q + 1 by omega]; rw [chunksOf_odd, chunksOf_even]
            rw [hcm]; simp
        refine ⟨le_trans hlen_le hsm.1, ?_⟩
        intro j hj
        have hj_m : j < (chunksOf m).length := lt_of_lt_of_le hj hlen_le
        have hsp := hsm.2 j hj_m
        have hgm : (chunksOf m)[j]'hj_m = (((chunksOf q)[j]'hj).1 + 1, ((chunksOf q)[j]'hj).2) := by
          by_cases he : m % 2 = 0
          · have hcm : chunksOf m = (chunksOf q).map fun p => (p.1 + 1, p.2) := by
              conv => lhs; rw [show m = 2 * q by omega]; rw [chunksOf_even]
            simp [hcm]
          · have hcm : chunksOf m = (chunksOf q).map (fun p => (p.1 + 1, p.2)) ++ [(0, 2 * q)] := by
              conv => lhs; rw [show m = 2 * q + 1 by omega]; rw [chunksOf_odd, chunksOf_even]
            simp [hcm, List.getElem_append_left (by simp; exact hj : j < ((chunksOf q).map _).length)]
        rw [hgm] at hsp
        dsimp only at hsp ⊢
        have hdk := chunksOf_bound q j hj
        have hsub := hpl_sub ((chunksOf q)[j]'hj).1 ((chunksOf q)[j]'hj).2 hdk
        rw [show baseLevel + 1 + ((chunksOf q)[j]'hj).1 = baseLevel + (((chunksOf q)[j]'hj).1 + 1) by omega]
        exact ⟨hsp.1, hsp.2.1, by rw [hsp.2.2, hsub]⟩
      by_cases he : m % 2 = 0
      · have hm_eq : m = 2 * q := by omega
        have hlen_eq : (chunksOf m).length = (chunksOf q).length := by
          conv => lhs; rw [hm_eq, chunksOf_even, List.length_map]
        obtain ⟨final, hrf, hff, hfl, hfb⟩ :=
          ih q (by omega) (baseLevel + 1) pairLeaves stack last len (by omega) hpl_len (by omega) hsm_q
            (by rw [hfc, hm_eq, mul_pow_succ_t])
            (by rw [← hll, hm_eq, Nat.mul_assoc, Nat.mul_assoc, mul_pow_succ_t])
            (by rw [hcv, hm_eq]; exact (hpl_drop q (le_refl _)).symm)
        refine ⟨final, by rw [hlen_eq]; exact hrf, ?_, ?_, ?_⟩
        · rw [hff, show baseLevel + 1 + q.log2 = baseLevel + m.log2 by omega]
        · rw [← hfl, show baseLevel + 1 + q.log2 = baseLevel + m.log2 by omega]
        · rw [hfb, hpl_drop (2 ^ q.log2) (Nat.log2_self_le (by omega))]
          congr 2; rw [← hlog, Nat.pow_succ, Nat.mul_comm]
      · have hm_eq : m = 2 * q + 1 := by omega
        have hcm : chunksOf m = (chunksOf q).map (fun p => (p.1 + 1, p.2)) ++ [(0, 2 * q)] := by
          conv => lhs; rw [hm_eq, chunksOf_odd, chunksOf_even]
        have hlen_eq : (chunksOf m).length = (chunksOf q).length + 1 := by rw [hcm]; simp
        have hleft_spec := hsm.2 ((chunksOf q).length) (by rw [hlen_eq]; omega)
        have hgl : (chunksOf m)[(chunksOf q).length]'(by rw [hlen_eq]; omega) = (0, 2 * q) := by
          simp [hcm]
        rw [hgl] at hleft_spec
        set left := stack[(chunksOf q).length]'(by have := hsm.1; omega)
        have hroom_u64 : 1024 * 2 ^ baseLevel + last.len.val < 2 ^ 64 := by
          have hlb := len.hBounds; rw [UScalarTy.U64_numBits_eq] at hlb
          have h1 : 1024 * 1 ≤ 1024 * m := Nat.mul_le_mul_left 1024 (by omega)
          have h2 : 1024 * 2 ^ baseLevel ≤ 1024 * m * 2 ^ baseLevel := by
            simpa [Nat.mul_one] using Nat.mul_le_mul_right (2 ^ baseLevel) h1
          omega
        obtain ⟨_, hc0⟩ := runtime_consistent
        obtain ⟨joined, _, hj_fc, hj_len, hj_bytes⟩ :=
          hc0.last_parent_cv_exact th left last baseLevel q hleft_spec.1 hleft_spec.2.1
            (by rw [hfc, hm_eq]) hroom_u64
        have hj_mcv : (bytes joined.value.val).data.toList = merkleCv th (pairLeaves.drop q) := by
          rw [hj_bytes, hpl_drop q (le_refl _)]
          have hlen2 : (leaves.drop (2 * q)).length = 2 := by rw [List.length_drop, hlen]; omega
          rw [merkleCv_split th (leaves := leaves.drop (2 * q)) (r := 0) (by rw [hlen2]; decide) (by rw [hlen2]; decide)]
          have hL : (leaves.drop (2 * q)).take (2 ^ 0) = (leaves.drop (2 * q * 2 ^ 0)).take (2 ^ 0) := by simp
          have hR : (leaves.drop (2 * q)).drop (2 ^ 0) = leaves.drop m := by
            simp only [Nat.pow_zero, List.drop_drop, hm_eq]
          rw [hL, hR, ← hleft_spec.2.2, ← hcv]; rfl
        obtain ⟨final, hrf, hff, hfl, hfb⟩ :=
          ih q (by omega) (baseLevel + 1) pairLeaves stack joined len (by omega) hpl_len (by omega) hsm_q
            (by rw [hj_fc, mul_pow_succ_t])
            (by rw [hj_len, ← hll, hm_eq, Nat.mul_assoc, Nat.mul_assoc, mul_pow_succ_t,
                    Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]; omega)
            hj_mcv
        have hsplit_drop : (stack.take (chunksOf m).length).drop 1 =
            ((stack.take (chunksOf q).length).drop 1) ++ [left] := by
          have hpos_q := chunksOf_len_pos q (by omega)
          rw [hlen_eq]
          apply List.ext_getElem
          · simp [List.length_take]; have := hsm.1; omega
          · intro j hj1 hj2
            have hj_lt : j < (chunksOf q).length := by
              simp [List.length_take] at hj1; have := hsm.1; omega
            simp only [List.getElem_drop, List.getElem_take]
            by_cases hjl : j < (chunksOf q).length - 1
            · rw [List.getElem_append_left (by simp [List.length_take]; have := hsm.1; omega)]
              simp only [List.getElem_drop, List.getElem_take]
            · rw [List.getElem_append_right (by simp [List.length_take]; have := hsm.1; omega)]
              have hsub : j - ((stack.take (chunksOf q).length).drop 1).length = 0 := by
                simp [List.length_take]; have := hsm.1; omega
              simp only [hsub, List.getElem_singleton, left]; congr 1; omega
        refine ⟨final, ?_, ?_, ?_, ?_⟩
        · rw [hsplit_drop]
          exact RightFold.snoc hleft_spec.1 hleft_spec.2.1
            (by simp only [Nat.add_zero]; rw [hfc, hm_eq]) hroom_u64
            hj_fc hj_len hj_bytes hrf
        · rw [hff, show baseLevel + 1 + q.log2 = baseLevel + m.log2 by omega]
        · rw [← hfl, show baseLevel + 1 + q.log2 = baseLevel + m.log2 by omega]
        · rw [hfb, hpl_drop (2 ^ q.log2) (Nat.log2_self_le (by omega))]
          congr 2; rw [← hlog, Nat.pow_succ, Nat.mul_comm]

private theorem fold_multi_cvs_loop_ind [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (th : CoreTree) (baseLevel : Nat) (whole : Slice CoreCv) (leaves : List (List UInt8))
    (hw64 : whole.val.length < 64)
    (hbl : baseLevel + whole.val.length.log2 ≤ 53)
    (hleaves : leaves.length = whole.val.length + 1)
    (hwhole_spec : ∀ j (hj : j < whole.val.length),
      ValidPlace baseLevel j ∧
      (whole.val[j]'hj).place.val = placeNat baseLevel j ∧
      (bytes (whole.val[j]'hj).value.val).data.toList = leaves[j]'(by omega)) :
    ∀ (rem : Nat) (cnt : Usize) (stack : Std.Array CoreCv 6#usize) (used : Usize),
      cnt.val + rem = whole.val.length →
      (cnt.val = 0 → used.val = 0) →
      (0 < cnt.val → used.val = (chunksOf (cnt.val - 1)).length + 1 ∧
        StackMatches th baseLevel leaves stack.val (chunksOf (cnt.val - 1) ++ [(0, cnt.val - 1)])) →
      ∃ (stack' : Std.Array CoreCv 6#usize) (used' : Usize),
        pipeline.fold_multi_cvs_loop ⟨⟨whole, cnt.val⟩, cnt⟩ th stack used = ok (stack', used') ∧
        (whole.val.length = 0 → used'.val = 0) ∧
        (0 < whole.val.length → used'.val = (chunksOf (whole.val.length - 1)).length + 1 ∧
          StackMatches th baseLevel leaves stack'.val
            (chunksOf (whole.val.length - 1) ++ [(0, whole.val.length - 1)])) := by
  intro rem
  induction rem with
  | zero =>
    intro cnt stack used hcr h0 hpos
    have hge : ¬ cnt.val < whole.val.length := by omega
    have hge_l : ¬ cnt.val < whole.len.val := by change ¬ cnt.val < whole.val.length; exact hge
    have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter CoreCv) ⟨⟨whole, cnt.val⟩, cnt⟩ =
        ok (none, ⟨⟨whole, cnt.val⟩, cnt⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      have hs : core.slice.iter.IteratorSliceIter.next ⟨whole, cnt.val⟩ =
          ok (none, ⟨whole, cnt.val⟩) := by
        simp only [core.slice.iter.IteratorSliceIter.next]
        rw [dite_eq_right hge_l]
      simp only [hs, bind_ok]; rfl
    refine ⟨stack, used, ?_, fun hw0 => h0 (by omega), fun hwp => by
      have hc : cnt.val = whole.val.length := by omega
      simpa [hc] using hpos (by omega)⟩
    unfold pipeline.fold_multi_cvs_loop
    rw [loop.eq_1]
    simp only [pipeline.fold_multi_cvs_loop.body, hnext, bind_ok, uncurry_apply_pair]
  | succ rem' ih =>
    intro cnt stack used hcr h0 hpos
    have hlt : cnt.val < whole.val.length := by omega
    have hlt_l : cnt.val < whole.len.val := by change cnt.val < whole.val.length; exact hlt
    have hmax := usize_max_ge
    obtain ⟨cnt1, ⟨hc1_ok, _⟩, hc1_v⟩ :=
      add_usize_both cnt 1#usize (by change cnt.val + 1 ≤ UScalar.max .Usize; omega)
    have hc1_nat : cnt1.val = cnt.val + 1 := by simpa using hc1_v
    have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter CoreCv) ⟨⟨whole, cnt.val⟩, cnt⟩ =
        ok (some (cnt, whole.val[cnt.val]'hlt), ⟨⟨whole, cnt.val + 1⟩, cnt1⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      have hs : core.slice.iter.IteratorSliceIter.next ⟨whole, cnt.val⟩ =
          ok (some (whole.val[cnt.val]'hlt), ⟨whole, cnt.val + 1⟩) := by
        simp only [core.slice.iter.IteratorSliceIter.next]
        rw [dite_eq_left hlt_l]; rfl
      simp only [hs, hc1_ok, bind_ok]; rfl
    have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hpc_cnt : popcount64 (UScalar.cast .U64 cnt) = (chunksOf cnt.val).length := by
      have hfin := chunksOf_len_lt64 ⟨cnt.val, by omega⟩
      have heq : UScalar.cast .U64 cnt = UScalar.ofNatCore cnt.val (by rw [UScalarTy.U64_numBits_eq]; omega) :=
        UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, hcnt_u64])
      rw [heq, ← hfin]
    have hco_le5 : (chunksOf cnt.val).length ≤ 5 := chunksOf_len_le5 ⟨cnt.val, by omega⟩
    have hs_len6 : (Std.Array.to_slice stack).val.length = 6 := by
      rw [Std.Array.to_slice, Slice.from_val]; exact stack.property
    -- Step 1: `merge_pieces` settles `stack` down to `chunksOf cnt` (length `n ≤ 5`).
    have hmerge_step : ∃ (n : Usize) (s1 : Slice CoreCv),
        pipeline.merge_pieces th (Std.Array.to_slice stack) used (UScalar.cast .U64 cnt) = ok (n, s1) ∧
        n.val = (chunksOf cnt.val).length ∧
        s1.val.length = 6 ∧
        StackMatches th baseLevel leaves s1.val (chunksOf cnt.val) := by
      by_cases hc0 : cnt.val = 0
      · have hu0 : used.val = 0 := h0 hc0
        have hnoop := merge_pieces_noop th (Std.Array.to_slice stack) used (UScalar.cast .U64 cnt) (by omega)
        refine ⟨used, Std.Array.to_slice stack, hnoop, by rw [hc0, chunksOf_zero]; exact hu0, hs_len6, ?_⟩
        rw [hc0, chunksOf_zero]; exact ⟨Nat.zero_le _, fun _ hj => by simp at hj⟩
      · obtain ⟨hu_eq, hsm_prev⟩ := hpos (by omega)
        have hbl_c : baseLevel + cnt.val.log2 ≤ 53 := by
          have := log2_le_of_le (by omega : cnt.val ≤ whole.val.length)
          omega
        have hv_prev : ValidPlace baseLevel (cnt.val - 1) := (hwhole_spec (cnt.val - 1) (by omega)).1
        obtain ⟨n, s1, hm, hn_v, hslen, hsm_c⟩ :=
          merge_pieces_settle hc th (cnt.val - 1) baseLevel leaves (Std.Array.to_slice stack) used
            (UScalar.cast .U64 cnt) (by rw [hcnt_u64]; omega) (by omega) (by omega)
            (by simpa [show cnt.val - 1 + 1 = cnt.val by omega] using hbl_c)
            hv_prev hu_eq (by simpa [Std.Array.to_slice, Slice.from_val] using hsm_prev)
        exact ⟨n, s1, hm, by simpa [show cnt.val - 1 + 1 = cnt.val by omega] using hn_v,
               by rw [hslen, hs_len6], by simpa [show cnt.val - 1 + 1 = cnt.val by omega] using hsm_c⟩
    obtain ⟨n, s1, hmerge, hn_v, hs1_len, hsm_c⟩ := hmerge_step
    have hn_lt6 : n.val < s1.val.length := by omega
    let s2 : Slice CoreCv := Slice.from (s1.val.set n.val (whole.val[cnt.val]'hlt))
      (by rw [List.length_set]; exact s1.property)
    have hupd : Slice.update s1 n (whole.val[cnt.val]'hlt) = ok s2 := by
      simp only [Slice.update, List.getElem?_eq_getElem hn_lt6, s2]
    obtain ⟨used1, ⟨hu1_ok, hu1_w⟩, hu1_v⟩ :=
      add_usize_both n 1#usize (by change n.val + 1 ≤ UScalar.max .Usize; omega)
    have hu1_lift : Std.lift (Std.Usize.wrapping_add n 1#usize) = ok used1 := congrArg ok hu1_w
    have hpush : pipeline.push_piece th (Std.Array.to_slice stack) used (UScalar.cast .U64 cnt)
        (whole.val[cnt.val]'hlt) = ok (s2, used1) := by
      simp only [pipeline.push_piece, hmerge, uncurry_apply_pair, hupd,
                 And.intro hu1_ok hu1_lift, bind_ok]
    let stack1 : Std.Array CoreCv 6#usize := Std.Array.from_slice stack s2
    have hstack1_val : stack1.val = s2.val := by
      simp only [stack1, Std.Array.from_slice]
      have hlen_eq : s2.val.length = (6#usize).val := by
        simp only [s2, Slice.from_val, List.length_set, hs1_len]; rfl
      rw [dite_eq_left hlen_eq, Std.Array.from_val]
    have hsm_next : StackMatches th baseLevel leaves stack1.val (chunksOf cnt.val ++ [(0, cnt.val)]) := by
      rw [hstack1_val]
      refine ⟨by simp [s2, Slice.from_val, List.length_set, hs1_len]; omega, ?_⟩
      intro j hj
      simp only [s2, Slice.from_val]
      by_cases hjc : j < (chunksOf cnt.val).length
      · have hne : n.val ≠ j := by omega
        simp only [List.getElem_append_left hjc, List.getElem_set_ne hne]
        exact hsm_c.2 j hjc
      · have hjeq : j = (chunksOf cnt.val).length := by simp at hj; omega
        subst hjeq
        have hspec_at : (chunksOf cnt.val ++ [(0, cnt.val)])[(chunksOf cnt.val).length]'hj = (0, cnt.val) := by
          simp
        rw [hspec_at]
        simp only [← hn_v, List.getElem_set_self, Nat.add_zero]
        have hws := hwhole_spec cnt.val hlt
        refine ⟨hws.1, hws.2.1, ?_⟩
        have htk1 : (leaves.drop (cnt.val * 2 ^ 0)).take (2 ^ 0) = [leaves[cnt.val]'(by omega)] := by
          simp only [Nat.pow_zero, Nat.mul_one]
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            have hk0 : k = 0 := by simp at hk2; omega
            subst hk0; simp
        rw [htk1, merkleCv_singleton]; exact hws.2.2
    obtain ⟨stack', used', hloop', hdone0, hdonep⟩ :=
      ih cnt1 stack1 used1 (by omega) (fun hc => by omega)
        (fun _ => ⟨by rw [show cnt1.val - 1 = cnt.val by omega]; change used1.val = n.val + 1 at hu1_v; omega,
                   by simpa [show cnt1.val - 1 = cnt.val by omega] using hsm_next⟩)
    have hbody : pipeline.fold_multi_cvs_loop.body th ⟨⟨whole, cnt.val⟩, cnt⟩ stack used =
        ok (.cont (⟨⟨whole, cnt1.val⟩, cnt1⟩, stack1, used1)) := by
      simp only [pipeline.fold_multi_cvs_loop.body, hnext, Std.Array.to_slice_mut,
                 Std.lift, hpush, bind_ok, uncurry_apply_pair, hc1_nat, stack1]
    refine ⟨stack', used', ?_, hdone0, hdonep⟩
    unfold pipeline.fold_multi_cvs_loop
    rw [loop.eq_1]
    simp only [hbody, bind_ok]
    exact hloop'

/-- **Theorem (`ThreadsVerify.fold_multi_cvs_c2sp`):** End-to-end C2SP Merkle-root
    verification of unmodified `blake3_servil::pipeline::fold_multi_cvs`!
    For EVERY `1 ≤ whole.len < 64` valid equal-height subtree CVs at level
    `baseLevel` (`baseLevel + whole.len.log2 ≤ 53`) and right-edge `last`,
    the 6-slot stack `[Cv::unset(); 6]` never overflows and `fold_multi_cvs`
    succeeds in BOTH `dev` and `release`, returning the **exact C2SP
    `Blake3.output` root digest** `merkleRoot th leaves`! -/
theorem fold_multi_cvs_c2sp [rt : ThreadsRuntime] (hc : ThreadsContract rt)
    (th : CoreTree) (baseLevel : Nat) (whole : Slice CoreCv) (last : CoreLastCv) (len : U64)
    (hw_pos : 1 ≤ whole.val.length) (hw_lt64 : whole.val.length < 64)
    (hbl : baseLevel + whole.val.length.log2 ≤ 53)
    (hwhole : ∀ j (hj : j < whole.val.length),
      ValidPlace baseLevel j ∧ (whole.val[j]'hj).place.val = placeNat baseLevel j)
    (hlast_fc : last.first_chunk.val = whole.val.length * 2 ^ baseLevel)
    (hlast_len : 1024 * whole.val.length * 2 ^ baseLevel + last.len.val = len.val) :
    let leaves : List (List UInt8) :=
      (whole.val.map fun c => (bytes c.value.val).data.toList) ++
        [(bytes last.value.val).data.toList]
    ∃ h : CoreHash,
      pipeline.fold_multi_cvs th whole last len = ok h ∧
      bytes h.val = merkleRoot th leaves := by
  intro leaves
  have hleaves_len : leaves.length = whole.val.length + 1 := by simp [leaves]
  have hws : ∀ j (hj : j < whole.val.length),
      ValidPlace baseLevel j ∧ (whole.val[j]'hj).place.val = placeNat baseLevel j ∧
      (bytes (whole.val[j]'hj).value.val).data.toList = leaves[j]'(by omega) := by
    intro j hj
    refine ⟨(hwhole j hj).1, (hwhole j hj).2, ?_⟩
    simp only [leaves, List.getElem_append_left (by simp; exact hj : j < (whole.val.map _).length),
               List.getElem_map]
  let c0 : CoreCv := ⟨Std.Array.repeat 32#usize 0#u8, 0#u64⟩
  let stack0 : Std.Array CoreCv 6#usize := Std.Array.repeat 6#usize c0
  obtain ⟨stack1, used1, hloop, _, hdone⟩ :=
    fold_multi_cvs_loop_ind hc th baseLevel whole leaves hw_lt64 hbl hleaves_len hws
      whole.val.length 0#usize stack0 0#usize (by change 0 + _ = _; omega)
      (fun _ => rfl) (fun h => by change 0 < 0 at h; omega)
  obtain ⟨hused1, hsm1⟩ := hdone hw_pos
  have hlen_cast : (UScalar.cast .U64 (Slice.len whole)).val = whole.val.length := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    change whole.val.length % 2 ^ 64 = whole.val.length
    exact Nat.mod_eq_of_lt (by omega)
  -- `finish_pieces` starts by settling `stack1` down to `chunksOf whole.len`!
  obtain ⟨used2, s2, hmerge2, hused2, hs2_len, hsm2⟩ :=
    merge_pieces_settle hc th (whole.val.length - 1) baseLevel leaves (Std.Array.to_slice stack1) used1
      (UScalar.cast .U64 (Slice.len whole)) (by rw [hlen_cast]; omega) (by omega) (by omega)
      (by simpa [show whole.val.length - 1 + 1 = whole.val.length by omega] using hbl)
      (hwhole (whole.val.length - 1) (by omega)).1 hused1
      (by simpa [Std.Array.to_slice, Slice.from_val] using hsm1)
  rw [show whole.val.length - 1 + 1 = whole.val.length by omega] at hused2 hsm2
  have hs2_len6 : s2.val.length = 6 := by rw [hs2_len, Std.Array.to_slice, Slice.from_val]; exact stack1.property
  have hpos_co := chunksOf_len_pos whole.val.length hw_pos
  have hlast_mcv : (bytes last.value.val).data.toList = merkleCv th (leaves.drop whole.val.length) := by
    have hdp : leaves.drop whole.val.length = [(bytes last.value.val).data.toList] := by
      simp only [leaves]
      have hl : (whole.val.map fun c => (bytes c.value.val).data.toList).length = whole.val.length := by simp
      rw [List.drop_append, hl, List.drop_of_length_le (by omega), Nat.sub_self, List.drop_zero, List.nil_append]
    rw [hdp, merkleCv_singleton]
  obtain ⟨final, hrf, hff, hfl, hfb⟩ :=
    chunksOf_rightFold th whole.val.length baseLevel leaves s2.val last len hw_pos hleaves_len hbl hsm2
      hlast_fc hlast_len hlast_mcv
  -- Build `finish_pieces` evaluation directly from `hmerge2` + `finish_loop_ind` + `root_hash_exact`!
  have hle_s2 : used2.val ≤ s2.val.length := by rw [hused2]; exact hsm2.1
  let pref : Slice CoreCv := Slice.from (s2.val.take used2.val)
    (by rw [List.length_take]; exact le_trans (Nat.min_le_right ..) s2.property)
  have hslice_list : List.slice 0 used2.val s2.val = s2.val.take used2.val := by simp [List.slice]
  have hslice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice CoreCv) s2 { «end» := used2 } = ok pref := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
               hle_s2, ↓reduceIte, hslice_list, pref]
  have hpref_cons : pref.val = (s2.val[0]'(by omega)) :: (s2.val.take used2.val).drop 1 := by
    rw [Slice.from_val]
    cases ht : s2.val.take used2.val with
    | nil =>
      have : (s2.val.take used2.val).length = 0 := by rw [ht]; rfl
      rw [List.length_take] at this; omega
    | cons x xs =>
      have hx : x = s2.val[0]'(by omega) := by
        have h0 : (s2.val.take used2.val)[0]'(by rw [List.length_take]; omega) = x := by simp [ht]
        rw [List.getElem_take] at h0; exact h0.symm
      rw [hx]; simp
  let rest : Slice CoreCv := Slice.from ((s2.val.take used2.val).drop 1)
    (by rw [List.length_drop, List.length_take]; exact le_trans (Nat.sub_le ..) (le_trans (Nat.min_le_right ..) s2.property))
  have hsplit : core.slice.Slice.split_first pref = ok (some (s2.val[0]'(by omega), rest)) := by
    unfold core.slice.Slice.split_first
    split
    · rename_i heq; rw [hpref_cons] at heq; cases heq
    · rename_i x xs heq
      rw [hpref_cons] at heq; injection heq with hx hxs; subst hx; subst hxs; rfl
  obtain ⟨out, hout_ok, hout_fc, hout_len, hout_bytes⟩ :=
    finish_loop_ind hc th (by simpa [hused2] using hrf) rest (Slice.from_val _ _)
  have hout_eq : out = final := by
    cases out with | mk v1 f1 l1 => cases final with | mk v2 f2 l2 =>
    have hv := bytes_list_inj v1 v2 hout_bytes
    subst hv; subst hout_fc; subst hout_len; rfl
  rw [hout_eq] at hout_ok
  have h0_spec := hsm2.2 0 hpos_co
  rw [chunksOf_head whole.val.length hw_pos] at h0_spec
  obtain ⟨h, hh_ok, hh_c2sp⟩ :=
    hc.root_hash_exact th (s2.val[0]'(by omega)) final (baseLevel + whole.val.length.log2) len
      h0_spec.1 h0_spec.2.1 hff hfl
  have hlc : Blake3.leftCount leaves.length = 2 ^ whole.val.length.log2 := by
    apply leftCount_eq_pow2
    · rw [hleaves_len]; have := Nat.log2_self_le (n := whole.val.length) (by omega); omega
    · rw [hleaves_len]; have := Nat.lt_log2_self (n := whole.val.length); omega
  have hfin : pipeline.finish_pieces th (Std.Array.to_slice stack1) used1
      (UScalar.cast .U64 (Slice.len whole)) last len = ok (h, s2) := by
    simp only [pipeline.finish_pieces, hmerge2, uncurry_apply_pair, hslice, hsplit,
               core.option.Option.expect, ofOption, core.slice.Slice.iter,
               core.iter.traits.iterator.Iterator.rev.trait_default,
               core.iter.traits.iterator.Iterator.rev.default,
               hout_ok, blake3_servil_core.throughput.TreeHasher.root_hash, hh_ok, bind_ok]
  refine ⟨h, ?_, ?_⟩
  · have hloop0 : pipeline.fold_multi_cvs_loop ⟨⟨whole, 0⟩, 0#usize⟩ th stack0 0#usize = ok (stack1, used1) := hloop
    simp only [pipeline.fold_multi_cvs, blake3_servil_core.throughput.Cv.unset,
               core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
               core.iter.traits.iterator.Iterator.enumerate.default,
               bind_ok, Std.lift, Std.Array.to_slice_mut]
    change (do let (s1, u1) ← pipeline.fold_multi_cvs_loop ⟨⟨whole, 0⟩, 0#usize⟩ th stack0 0#usize
               let (r, _) ← pipeline.finish_pieces th (Std.Array.to_slice s1) u1
                 (UScalar.cast .U64 (Slice.len whole)) last len
               ok r) = ok h
    rw [hloop0]; simp only [bind_ok, uncurry_apply_pair, hfin]
  · unfold merkleRoot
    rw [hh_c2sp, hlc]
    change c2spRootList th (bytes (s2.val[0]'(by omega)).value.val).data.toList
      (bytes final.value.val).data.toList = _
    rw [h0_spec.2.2, hfb]
    simp only [Nat.zero_mul, List.drop_zero]

/-- **Theorem (`ThreadsVerify.fold_multi_cvs_empty_refused`):** Calling
    `pipeline::fold_multi_cvs` on an empty `whole` slice fails closed with `panic`. -/
theorem fold_multi_cvs_empty_refused [ThreadsRuntime] (th : CoreTree)
    (whole : Slice CoreCv) (hempty : whole.val = []) (last : CoreLastCv) (len : U64) :
    pipeline.fold_multi_cvs th whole last len = fail .panic := by
  let c0 : CoreCv := ⟨Std.Array.repeat 32#usize 0#u8, 0#u64⟩
  let stack0 : Std.Array CoreCv 6#usize := Std.Array.repeat 6#usize c0
  have hge_l : ¬ 0 < whole.len.val := by change ¬ 0 < whole.val.length; rw [hempty]; simp
  have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter CoreCv) ⟨⟨whole, 0⟩, 0#usize⟩ =
      ok (none, ⟨⟨whole, 0⟩, 0#usize⟩) := by
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next
    have hs : core.slice.iter.IteratorSliceIter.next ⟨whole, 0⟩ =
        ok (none, ⟨whole, 0⟩) := by
      simp only [core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_right hge_l]
    simp only [hs, bind_ok]; rfl
  have hloop : pipeline.fold_multi_cvs_loop ⟨⟨whole, 0⟩, 0#usize⟩ th stack0 0#usize = ok (stack0, 0#usize) := by
    unfold pipeline.fold_multi_cvs_loop; rw [loop.eq_1]
    simp only [pipeline.fold_multi_cvs_loop.body, hnext, bind_ok, uncurry_apply_pair]
  have hfin := finish_pieces_empty_refused th (Std.Array.to_slice stack0)
    (UScalar.cast .U64 (Slice.len whole)) last len
  simp only [pipeline.fold_multi_cvs, blake3_servil_core.throughput.Cv.unset,
             core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
             core.iter.traits.iterator.Iterator.enumerate.default,
             bind_ok, Std.lift, Std.Array.to_slice_mut]
  change (do let (s1, u1) ← pipeline.fold_multi_cvs_loop ⟨⟨whole, 0⟩, 0#usize⟩ th stack0 0#usize
             let (r, _) ← pipeline.finish_pieces th (Std.Array.to_slice s1) u1
               (UScalar.cast .U64 (Slice.len whole)) last len
             ok r) = fail .panic
  rw [hloop]; simp only [bind_ok, uncurry_apply_pair, hfin, bind_fail]

end ThreadsVerify
