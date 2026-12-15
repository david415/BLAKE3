import OwnedAndPacked

/-! End-to-end proofs for `threads/src/wrappers.rs` (`OutputReader::read`,
    `Hasher::{new, update, finalize, finalize_xof, write, flush}`)
    and `threads/src/io.rs` (`io::{fill, stream_heap, copy_wide}`) across both
    `dev` and `release`. -/
open Aeneas Aeneas.Std Result threads_std Checked
namespace StdioVerify

private theorem usize_to_u64_val (x : Usize) : (UScalar.cast .U64 x : U64).val = x.val := by
  have hlt : x.val < 2 ^ 64 := by
    have hb := x.hBounds
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] at hb <;> omega
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hlt]

private theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide

private theorem cmp_min_u64 (a b : U64) :
    ∃ m : U64, core.cmp.min core.cmp.OrdU64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold core.cmp.min core.cmp.OrdU64 core.cmp.impls.OrdU64.min
  by_cases h : b.val < a.val
  · refine ⟨b, ?_, by omega⟩; simp [h]
  · refine ⟨a, ?_, by omega⟩; simp [h]

private theorem try_from_u64_ok (x : U64) (h : x.val ≤ UScalar.max .Usize) :
    ∃ y : Usize,
      Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Ok y) ∧
      y.val = x.val := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  have hlt : x.val < 2 ^ UScalarTy.Usize.numBits := by
    have := Nat.two_pow_pos UScalarTy.Usize.numBits; rw [UScalar.max] at h; omega
  refine ⟨UScalar.cast .Usize x, by simp [h], ?_⟩
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]

private theorem try_from_u64_err (x : U64) (h : UScalar.max .Usize < x.val) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x = ok (.Err ()) := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  have hnle : ¬ (x.val ≤ UScalar.max .Usize) := by omega
  simp [hnle]

private theorem list_slice_zero_eq_take {α : Type _} (l : List α) (n : Nat) :
    l.slice 0 n = l.take n := by
  unfold List.slice; simp

private theorem list_setSlice_zero_eq {α : Type _} (l r : List α) (h : r.length ≤ l.length) :
    l.setSlice! 0 r = r ++ l.drop r.length := by
  apply List.ext_getElem
  · rw [List.length_setSlice!, List.length_append, List.length_drop]; omega
  · intro i hi1 hi2
    rw [List.length_setSlice!] at hi1
    by_cases hlt : i < r.length
    · rw [List.getElem_setSlice!_middle l r 0 i ⟨Nat.zero_le _, by omega, hi1⟩,
          List.getElem_append_left hlt]
      congr 1
    · rw [List.getElem_setSlice!_suffix l r 0 i ⟨by omega, hi1⟩,
          List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega

/-- **Theorem (`StdioVerify.output_reader_read_exact`):** `std::io::Read` for
    `OutputReader` never panics, reads `len = min(buf.len, 2^64 - 1 - pos)`
    bytes of the exact C2SP XOF stream into `buf[..len]`, preserves `buf[len..]`
    untouched, and advances `pos` by `len`. -/
theorem output_reader_read_exact [rt : StdioRuntime] (hc : StdioContract rt)
    (r : wrappers.OutputReader) (buf : Slice U8) :
    let n := min buf.val.length (2 ^ 64 - 1 - r.pos.val)
    ∃ (len : Usize) (r' : wrappers.OutputReader) (buf' : Slice U8),
      wrappers.OutputReader.Insts.AllocIoReadRead.read r buf = ok (.Ok len, r', buf') ∧
      len.val = n ∧
      r'.stream = r.stream ∧
      r'.pos.val = r.pos.val + n ∧
      buf'.val = (List.range n).map (fun i => u8of (r.stream (r.pos.val + i))) ++ buf.val.drop n := by
  intro n
  have hpos_le : r.pos.val ≤ core.num.U64.MAX.val := by
    rw [u64_max_val]; have hb := r.pos.hBounds; rw [UScalarTy.U64_numBits_eq] at hb; omega
  obtain ⟨rem, hrem, hremv⟩ := sub_u64_both core.num.U64.MAX r.pos hpos_le
  have hrem_eq : rem.val = 2 ^ 64 - 1 - r.pos.val := by rw [hremv, u64_max_val]
  obtain ⟨m, hm, hmv⟩ := cmp_min_u64 (UScalar.cast .U64 (Slice.len buf)) rem
  have hm_eq : m.val = n := by rw [hmv, usize_to_u64_val, hrem_eq]; rfl
  have hm_le_buf : m.val ≤ buf.val.length := by rw [hm_eq]; exact Nat.min_le_left _ _
  have hm_le_max : m.val ≤ UScalar.max .Usize := by
    have hp := buf.property; rw [Usize.max, Usize.numBits] at hp; rw [UScalar.max]; omega
  obtain ⟨len, hlen, hlenv⟩ := try_from_u64_ok m hm_le_max
  have hlen_eq : len.val = n := by rw [hlenv, hm_eq]
  obtain ⟨⟨s, back⟩, hs, hsv, hslen, hback⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := len } buf (by rw [hlen_eq]; exact Nat.min_le_left _ _))
  have hs_len : s.val.length = n := by rw [← hlen_eq]; exact hslen
  have hpos_lt : r.pos.val < 2 ^ 64 := by
    have hb := r.pos.hBounds; rw [UScalarTy.U64_numBits_eq] at hb; exact hb
  have hfit : r.pos.val + s.val.length < 2 ^ 64 := by rw [hs_len]; omega
  obtain ⟨r', s', hfill, hstr, hpos', hs'v⟩ := hc.xof_fill_exact r s hfit
  have hres_exp : core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      (core.result.Result.Ok len) (threads_std.toStr "bounded by buf.len()") = ok len := rfl
  refine ⟨len, r', back s', ?_, hlen_eq, hstr, by rw [hpos', hs_len], ?_⟩
  · unfold wrappers.OutputReader.Insts.AllocIoReadRead.read
           wrappers.OutputReader.remaining wrappers.OutputReader.position
           wrappers.OutputReader.fill
           blake3_servil_core.OutputReader.position blake3_servil_core.OutputReader.fill
    have hm_ord : core.cmp.impls.OrdU64.min (UScalar.cast .U64 (Slice.len buf)) rem = m := by
      simpa [core.cmp.min, core.cmp.OrdU64] using hm
    simp [Std.lift, hc.xof_position_exact, hrem, hm_ord, hlen, hres_exp,
          Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs, hfill]
  · rw [hback s', list_setSlice_zero_eq _ _ (by rw [hs'v, List.length_map, List.length_range, hs_len]; exact Nat.min_le_left _ _),
        hs'v, hs_len, List.length_map, List.length_range]

/-- **Theorem (`StdioVerify.output_reader_read_eof_zero`):** At cursor
    `u64::MAX`, `OutputReader::read` returns `Ok 0` and leaves `buf` and cursor
    unchanged. -/
theorem output_reader_read_eof_zero [rt : StdioRuntime] (hc : StdioContract rt)
    (r : wrappers.OutputReader) (buf : Slice U8) (heof : r.pos = core.num.U64.MAX) :
    ∃ (r' : wrappers.OutputReader) (buf' : Slice U8),
      wrappers.OutputReader.Insts.AllocIoReadRead.read r buf = ok (.Ok 0#usize, r', buf') ∧
      r'.pos = core.num.U64.MAX ∧ buf'.val = buf.val := by
  obtain ⟨len, r', buf', hread, hlenv, _, hpos', hbuf'⟩ := output_reader_read_exact hc r buf
  have hn0 : min buf.val.length (2 ^ 64 - 1 - r.pos.val) = 0 := by rw [heof, u64_max_val]; omega
  have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by rw [hlenv, hn0]; rfl)
  have hpos_eq : r'.pos = core.num.U64.MAX := UScalar.eq_of_val_eq (by rw [hpos', hn0, heof]; omega)
  refine ⟨r', buf', by rw [hlen0] at hread; exact hread, hpos_eq, ?_⟩
  rw [hbuf', hn0]; simp

/-- **Theorem (`StdioVerify.hasher_new_update_finalize_c2sp`):** `blake3-servil`'s
    `Hasher::{new, update, finalize}` pipeline matches C2SP `Blake3.blake3`
    across all four `Mode` variants. -/
theorem hasher_new_update_finalize_c2sp [rt : StdioRuntime] (hc : StdioContract rt)
    (mode : blake3_servil_core.Mode) (hint : Option U64) (input : Slice U8) :
    ∃ (h0 h1 : wrappers.Hasher) (back : wrappers.Hasher → wrappers.Hasher)
      (out : blake3_servil_core.Hash),
      wrappers.Hasher.new mode hint = ok h0 ∧
      wrappers.Hasher.update h0 input = ok (h1, back) ∧
      wrappers.Hasher.finalize (back h1) = ok out ∧
      bytes out.val = Blake3.blake3 (modeKey mode) (modeFlags mode) (bytes input.val) 32 := by
  obtain ⟨h0, hh0, hk, hf, hab, _, hp0⟩ := hc.hasher_new_exact mode hint
  have hroom : (h0.absorbed ++ input.val).length < 2 ^ 64 := by
    rw [hab, List.nil_append]
    have hb := (UScalar.cast .U64 (Slice.len input) : U64).hBounds
    rw [UScalarTy.U64_numBits_eq, usize_to_u64_val, Slice.len_val] at hb
    exact hb
  obtain ⟨h1, ub, hh1, hback⟩ := hc.hasher_update_ok h0 input hp0 hroom
  have hupd_eq : ub h1 = { h0 with absorbed := input.val } := by rw [hback, hab, List.nil_append]
  have hp1 : (ub h1).poisoned = false := by rw [hupd_eq]; exact hp0
  obtain ⟨out, hout, hbytes⟩ := hc.hasher_finalize_exact (ub h1) hp1
  refine ⟨h0, ub h1, fun s => s, out, ?_, ?_, ?_, ?_⟩
  · unfold wrappers.Hasher.new blake3_servil_core.incremental.Hasher.new; simp [hh0]
  · unfold wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update; simp [hh1]
  · unfold wrappers.Hasher.finalize blake3_servil_core.incremental.Hasher.finalize; exact hout
  · rw [hbytes, hupd_eq, hk, hf]

/-- **Theorem (`StdioVerify.hasher_write_exact`):** `std::io::Write::write` for
    `Hasher` absorbs the entire `input` slice and returns `Ok input.len` (never
    short-writes). -/
theorem hasher_write_exact [rt : StdioRuntime] (hc : StdioContract rt)
    (h : wrappers.Hasher) (input : Slice U8) (hp : h.poisoned = false)
    (hroom : (h.absorbed ++ input.val).length < 2 ^ 64) :
    ∃ h' : wrappers.Hasher,
      wrappers.Hasher.Insts.CoreIoWriteWrite.write h input = ok (.Ok (Slice.len input), h') ∧
      h' = { h with absorbed := h.absorbed ++ input.val } := by
  obtain ⟨h1, ub, hh1, hback⟩ := hc.hasher_update_ok h input hp hroom
  refine ⟨ub h1, ?_, hback⟩
  unfold wrappers.Hasher.Insts.CoreIoWriteWrite.write wrappers.Hasher.update
         blake3_servil_core.incremental.Hasher.update
  simp [hh1]

/-- **Theorem (`StdioVerify.hasher_flush_noop`):** `std::io::Write::flush` for
    `Hasher` succeeds with `Ok ()` without mutating the hasher. -/
theorem hasher_flush_noop [StdioRuntime] (h : wrappers.Hasher) :
    wrappers.Hasher.Insts.CoreIoWriteWrite.flush h = ok (.Ok (), h) := rfl

private theorem list_setSlice_tail_eq {α : Type _} (buf pfx : List α) (f : Nat)
    (hf : f ≤ buf.length) (hp : pfx.length ≤ buf.length - f) :
    buf.setSlice! f (pfx ++ buf.drop (f + pfx.length)) =
      buf.take f ++ pfx ++ buf.drop (f + pfx.length) := by
  set r := pfx ++ buf.drop (f + pfx.length)
  have hrlen : r.length = buf.length - f := by
    simp only [r, List.length_append, List.length_drop]; omega
  apply List.ext_getElem
  · rw [List.length_setSlice!, List.length_append, List.length_append,
        List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    rw [List.length_setSlice!] at hi1
    by_cases h1 : i < f
    · rw [List.getElem_setSlice!_prefix buf r f i ⟨h1, hi1⟩,
          List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_setSlice!_middle buf r f i ⟨by omega, by omega, hi1⟩]
      by_cases h2 : i < f + pfx.length
      · have hr_get : r[i - f]'(by omega) = pfx[i - f]'(by omega) := by
          simp only [r]; rw [List.getElem_append_left (by omega)]
        rw [hr_get, List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      · have hr_get : r[i - f]'(by omega) = (buf.drop (f + pfx.length))[i - (f + pfx.length)]'(by simp; omega) := by
          simp only [r]; rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hr_get, List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega

private theorem list_setSlice_drop_self {α : Type _} (buf : List α) (f : Nat) (_hf : f ≤ buf.length) :
    buf.setSlice! f (buf.drop f) = buf := List.setSlice!_drop buf f

private theorem fill_loop_done [StdioRuntime] {R : Type _} {inst : alloc.io.read.Read R}
    {r : R} {buf : Slice U8} {filled : Usize}
    {out : Usize × core.result.Result Unit core.io.error.Error × R × Slice U8}
    (h : io.fill_loop.body inst r buf filled = ok (ControlFlow.done out)) :
    io.fill_loop inst r buf filled = ok out := by
  unfold io.fill_loop; rw [loop.eq_1]; simp [h]

private theorem fill_loop_cont [StdioRuntime] {R : Type _} {inst : alloc.io.read.Read R}
    {r r' : R} {buf buf' : Slice U8} {filled filled' : Usize}
    (h : io.fill_loop.body inst r buf filled = ok (ControlFlow.cont (r', buf', filled'))) :
    io.fill_loop inst r buf filled = io.fill_loop inst r' buf' filled' := by
  unfold io.fill_loop; rw [loop.eq_1]; simp [h]

private theorem fill_loop_fail [StdioRuntime] {R : Type _} {inst : alloc.io.read.Read R}
    {r : R} {buf : Slice U8} {filled : Usize} {e : Aeneas.Std.Error}
    (h : io.fill_loop.body inst r buf filled = fail e) :
    io.fill_loop inst r buf filled = fail e := by
  unfold io.fill_loop; rw [loop.eq_1]; simp [h]

/-- Inductive specification of `io::fill_loop` over any `ReadModel` reader:
    skips every `Interrupted`, writes the next bytes into `buf[filled..n]`,
    preserves `buf[..filled]` and `buf[n..]`, and returns exact remaining stream. -/
theorem io_fill_loop_spec [StdioRuntime] {R : Type _} (inst : alloc.io.read.Read R)
    (m : Nat) :
    ∀ (steps : List ReadStep) (_hm : stepsMeasure steps ≤ m)
      (r : R) (buf : Slice U8) (filled : Usize),
      ReadModel inst r steps →
      filled.val ≤ buf.val.length →
      ∃ (n : Usize) (res : core.result.Result Unit core.io.error.Error)
        (r' : R) (buf' : Slice U8) (rest : List ReadStep),
        io.fill_loop inst r buf filled = ok (n, res, r', buf') ∧
        filled.val ≤ n.val ∧ n.val ≤ buf.val.length ∧
        buf'.val.length = buf.val.length ∧
        buf'.val.take filled.val = buf.val.take filled.val ∧
        buf'.val.drop n.val = buf.val.drop n.val ∧
        (buf'.val.drop filled.val).take (n.val - filled.val) ++ streamBytes rest = streamBytes steps ∧
        (res = .Ok () → ReadModel inst r' rest) ∧
        stepsMeasure rest ≤ stepsMeasure steps ∧
        ((res = .Ok () ∧ n.val = buf.val.length ∧ streamOutcome rest = streamOutcome steps ∧
          (filled.val < buf.val.length → stepsMeasure rest < stepsMeasure steps)) ∨
         (res = .Ok () ∧ n.val < buf.val.length ∧ rest = [] ∧ streamOutcome steps = .Ok ()) ∨
         (∃ e : core.io.error.Error, res = .Err e ∧ rest = [] ∧ streamOutcome steps = .Err e)) := by
  induction m with
  | zero =>
    intro steps hm r buf filled hrm hle
    have hs0 : steps = [] := by
      cases steps with
      | nil => rfl
      | cons s _ => cases s <;> simp [stepsMeasure, ReadStep.measure] at hm
    subst hs0
    by_cases hlt : filled < Slice.len buf
    · have hltv : filled.val < buf.val.length := (UScalar.lt_equiv ..).mp hlt
      obtain ⟨⟨s, back⟩, hs, hsv, hslen, hback⟩ := Checked.succeeds
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
          { start := filled } buf hle)
      have hslen' : s.val.length = buf.val.length - filled.val := hslen
      have hspos : 0 < s.val.length := by rw [hslen']; omega
      have hr0 := (by unfold ReadModel at hrm; exact hrm : ∀ s, 0 < s.val.length → _) s hspos
      refine ⟨filled, .Ok (), r, back s, [], ?_, le_refl _, hle, ?_, ?_, ?_, ?_,
              fun _ => hrm, le_refl _, Or.inr (Or.inl ⟨rfl, hltv, rfl, rfl⟩)⟩
      · apply fill_loop_done
        unfold io.fill_loop.body
        simp [hlt, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, hr0]
      · rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
      · rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
      · rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
      · simp [streamBytes]
    · have heq : filled.val = buf.val.length := by
        have : ¬ (filled.val < buf.val.length) := fun h => hlt ((UScalar.lt_equiv ..).mpr h)
        omega
      refine ⟨filled, .Ok (), r, buf, [], ?_, le_refl _, hle, rfl, rfl, rfl, by simp [streamBytes],
              fun _ => hrm, le_refl _, Or.inl ⟨rfl, heq, rfl, fun h => absurd heq (by omega)⟩⟩
      apply fill_loop_done
      unfold io.fill_loop.body
      simp [hlt]
  | succ m' ih =>
    intro steps hm r buf filled hrm hle
    by_cases hlt : filled < Slice.len buf
    · have hltv : filled.val < buf.val.length := (UScalar.lt_equiv ..).mp hlt
      obtain ⟨⟨s, back⟩, hs, hsv, hslen, hback⟩ := Checked.succeeds
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
          { start := filled } buf hle)
      have hslen' : s.val.length = buf.val.length - filled.val := hslen
      have hspos : 0 < s.val.length := by rw [hslen']; omega
      cases steps with
      | nil =>
        have hr0 := (by unfold ReadModel at hrm; exact hrm : ∀ s, 0 < s.val.length → _) s hspos
        refine ⟨filled, .Ok (), r, back s, [], ?_, le_refl _, hle, ?_, ?_, ?_, by simp [streamBytes],
                fun _ => hrm, le_refl _, Or.inr (Or.inl ⟨rfl, hltv, rfl, rfl⟩)⟩
        · apply fill_loop_done
          unfold io.fill_loop.body
          simp [hlt, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, hr0]
        · rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
        · rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
        · rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
      | cons st rest =>
        cases st with
        | interrupted e =>
          unfold ReadModel at hrm; rcases hrm with ⟨he, hread⟩
          obtain ⟨r1, hr1, hrm1⟩ := hread s hspos
          have hm1 : stepsMeasure rest ≤ m' := by
            unfold stepsMeasure at hm ⊢; simp [ReadStep.measure] at hm ⊢; omega
          have hbuf_eq : (back s).val = buf.val := by rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
          obtain ⟨n, res, r', buf', rest', hloop, hfn, hnb, hbl, htk, hdr, hsb, hrm', hms, hout⟩ :=
            ih rest hm1 r1 (back s) filled hrm1 (by rw [hbuf_eq]; exact hle)
          have hstep : io.fill_loop.body inst r buf filled = ok (.cont (r1, back s, filled)) := by
            unfold io.fill_loop.body
            simp [hlt, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, hr1,
                  core.io.error.Error.kind, he,
                  core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq]
          refine ⟨n, res, r', buf', rest', ?_, hfn, by rw [hbuf_eq] at hnb; exact hnb,
                  by rw [hbuf_eq] at hbl; exact hbl, by rw [hbuf_eq] at htk; exact htk,
                  by rw [hbuf_eq] at hdr; exact hdr, by simpa [streamBytes] using hsb,
                  hrm', by unfold stepsMeasure at hms ⊢; simp [ReadStep.measure] at hms ⊢; omega, ?_⟩
          · rw [fill_loop_cont hstep]; exact hloop
          · rw [hbuf_eq] at hout
            rcases hout with ⟨rfl, hne, ho, _⟩ | ⟨rfl, hlt', rfl, ho⟩ | ⟨e', rfl, rfl, ho⟩
            · exact Or.inl ⟨rfl, hne, by simpa [streamOutcome] using ho, fun _ => by
                unfold stepsMeasure at hms ⊢; simp [ReadStep.measure] at hms ⊢; omega⟩
            · exact Or.inr (Or.inl ⟨rfl, hlt', rfl, by simpa [streamOutcome] using ho⟩)
            · exact Or.inr (Or.inr ⟨e', rfl, rfl, by simpa [streamOutcome] using ho⟩)
        | err e =>
          unfold ReadModel at hrm; rcases hrm with ⟨he, hread⟩
          obtain ⟨r1, hr1, _⟩ := hread s hspos
          have hbuf_eq : (back s).val = buf.val := by rw [hback s, hsv, list_setSlice_drop_self _ _ hle]
          have hstep : io.fill_loop.body inst r buf filled =
              ok (.done (filled, .Err e, r1, back s)) := by
            unfold io.fill_loop.body
            simp [hlt, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, hr1,
                  core.io.error.Error.kind, he,
                  core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq]
          refine ⟨filled, .Err e, r1, back s, [], ?_, le_refl _, hle,
                  hbuf_eq ▸ rfl, hbuf_eq ▸ rfl, hbuf_eq ▸ rfl, by simp [streamBytes],
                  (fun h => by cases h), Nat.zero_le _,
                  Or.inr (Or.inr ⟨e, rfl, rfl, rfl⟩)⟩
          exact fill_loop_done hstep
        | chunk bs =>
          unfold ReadModel at hrm; rcases hrm with ⟨hne, hread⟩
          obtain ⟨⟨k, hk_pos, hk_le⟩, k_u, r1, s1, hr1, hkv, hs1v, hrm1⟩ := hread s hspos
          -- Reduce the subtype projections before rewriting the dependent buffer.
          change k_u.val = k at hkv
          change s1.val = bs.take k ++ s.val.drop k at hs1v
          have hk_bs : k ≤ bs.length := (le_min_iff.mp hk_le).1
          have hk_le_rem : k ≤ buf.val.length - filled.val := by
            rw [← hslen']; exact (le_min_iff.mp hk_le).2
          have hbuf1_val : (back s1).val =
              buf.val.take filled.val ++ bs.take k ++ buf.val.drop (filled.val + k) := by
            rw [hback s1, hs1v, hsv, List.drop_drop]
            have hp_len : (bs.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk_bs]
            have h := list_setSlice_tail_eq buf.val (bs.take k) filled.val hle (by rw [hp_len]; exact hk_le_rem)
            simpa [hp_len, Nat.add_comm] using h
          have hbuf1_len : (back s1).val.length = buf.val.length := by
            rw [hbuf1_val, List.length_append, List.length_append, List.length_take, List.length_take,
                List.length_drop]
            omega
          obtain ⟨rem_u, hrem_u, hrem_uv⟩ := sub_usize_both (Slice.len (back s1)) filled
            (by rw [Slice.len_val, Slice.length, hbuf1_len]; exact hle)
          have hk_le_u : k_u <= rem_u := (UScalar.le_equiv ..).mpr (by
            rw [hkv, hrem_uv, Slice.len_val, Slice.length, hbuf1_len]; exact hk_le_rem)
          have hsum_le : filled.val + k_u.val ≤ UScalar.max .Usize := by
            have hp := buf.property; rw [Usize.max, Usize.numBits] at hp; rw [UScalar.max]; omega
          obtain ⟨filled1, hf1, hf1v⟩ := add_usize_both filled k_u hsum_le
          have hf1_eq : filled1.val = filled.val + k := by rw [hf1v, hkv]
          have hk_nz : k_u.val ≠ 0 := by omega
          have hstep : io.fill_loop.body inst r buf filled = ok (.cont (r1, back s1, filled1)) := by
            unfold io.fill_loop.body
            cases hnv : k_u.val with
            | zero => exact absurd hnv hk_nz
            | succ m0 =>
              have hnot_lt : ¬ (rem_u.val ≤ m0) := by
                have := (UScalar.le_equiv ..).mp hk_le_u; omega
              simp [hlt, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, hr1, hnv,
                    hrem_u, hnot_lt, hf1]
          set next_steps := if k < bs.length then .chunk (bs.drop k) :: rest else rest
          have hmeas_lt : stepsMeasure next_steps < stepsMeasure (.chunk bs :: rest) := by
            unfold next_steps stepsMeasure
            by_cases hkb : k < bs.length
            · simp [hkb, ReadStep.measure]; omega
            · simp [hkb, ReadStep.measure]
          have hm1 : stepsMeasure next_steps ≤ m' := by omega
          obtain ⟨n, res, r', buf', rest', hloop, hfn, hnb, hbl, htk, hdr, hsb, hrm', hms, hout⟩ :=
            ih next_steps hm1 r1 (back s1) filled1 hrm1 (by rw [hbuf1_len, hf1_eq]; omega)
          have hstream_eq : bs.take k ++ streamBytes next_steps = streamBytes (.chunk bs :: rest) := by
            unfold next_steps
            by_cases hkb : k < bs.length
            · simp only [hkb, ↓reduceIte, streamBytes]
              rw [← List.append_assoc, List.take_append_drop]
            · have hge : bs.length ≤ k := by omega
              simp only [hkb, ↓reduceIte, streamBytes, List.take_of_length_le hge]
          have hout_eq : streamOutcome next_steps = streamOutcome (.chunk bs :: rest) := by
            unfold next_steps; split <;> rfl
          have htake_eq : buf'.val.take filled.val = buf.val.take filled.val := by
            have h1 : buf'.val.take filled.val = (buf'.val.take filled1.val).take filled.val := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [h1, htk, hbuf1_val, hf1_eq]
            have hlen1 : (buf.val.take filled.val).length = filled.val := by rw [List.length_take]; omega
            rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc,
                List.take_append_of_le_length (by rw [hlen1]),
                List.take_of_length_le (by rw [hlen1])]
          have hmid_eq : (buf'.val.drop filled.val).take (n.val - filled.val) =
              bs.take k ++ (buf'.val.drop filled1.val).take (n.val - filled1.val) := by
            have hlen_p : (buf.val.take filled.val).length = filled.val := by rw [List.length_take]; omega
            have hlen_k : (bs.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk_bs]
            have hdrop_k : (buf'.val.drop filled.val).take k = bs.take k := by
              have h1 : (buf'.val.take filled1.val).drop filled.val = bs.take k := by
                rw [htk, hbuf1_val, hf1_eq]
                have hlen2 : (buf.val.take filled.val ++ bs.take k).length = filled.val + k := by
                  rw [List.length_append, hlen_p, hlen_k]
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
                    List.drop_append_of_le_length (by omega),
                    List.drop_eq_nil_of_le (by omega), List.nil_append]
              rw [← h1, List.drop_take, hf1_eq, Nat.add_sub_cancel_left]
            have hsplit_take : (buf'.val.drop filled.val).take (n.val - filled.val) =
                (buf'.val.drop filled.val).take k ++
                ((buf'.val.drop filled.val).drop k).take (n.val - filled.val - k) := by
              have hsum : n.val - filled.val = k + (n.val - filled.val - k) := by omega
              conv_lhs => rw [hsum, List.take_add]
            rw [hsplit_take, hdrop_k, List.drop_drop, ← hf1_eq,
                show n.val - filled.val - k = n.val - filled1.val by omega]
          refine ⟨n, res, r', buf', rest', ?_, by omega, by rw [hbuf1_len] at hnb; exact hnb,
                  by rw [hbuf1_len] at hbl; exact hbl, htake_eq, ?_, ?_, hrm', by omega, ?_⟩
          · rw [fill_loop_cont hstep]; exact hloop
          · have hlen2 : (buf.val.take filled.val ++ bs.take k).length = filled.val + k := by
              rw [List.length_append, List.length_take, List.length_take]; omega
            rw [hdr, hbuf1_val, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                hlen2, List.drop_drop]
            congr 1; omega
          · rw [hmid_eq, List.append_assoc, hsb, hstream_eq]
          · rw [hbuf1_len] at hout
            rcases hout with ⟨rfl, hne, ho, _⟩ | ⟨rfl, hlt', rfl, ho⟩ | ⟨e', rfl, rfl, ho⟩
            · exact Or.inl ⟨rfl, hne, by rw [ho, hout_eq], fun _ => by omega⟩
            · exact Or.inr (Or.inl ⟨rfl, hlt', rfl, by rw [← hout_eq, ho]⟩)
            · exact Or.inr (Or.inr ⟨e', rfl, rfl, by rw [← hout_eq, ho]⟩)
    · have heq : filled.val = buf.val.length := by
        have : ¬ (filled.val < buf.val.length) := fun h => hlt ((UScalar.lt_equiv ..).mpr h)
        omega
      refine ⟨filled, .Ok (), r, buf, steps, ?_, le_refl _, hle, rfl, rfl, rfl, by simp,
              fun _ => hrm, le_refl _, Or.inl ⟨rfl, heq, rfl, fun h => absurd heq (by omega)⟩⟩
      apply fill_loop_done
      unfold io.fill_loop.body
      simp [hlt]

/-- **Theorem (`StdioVerify.io_fill_exact`):** `io::fill` skips every
    `Interrupted`, writes read bytes into `buf[0..n]`, preserves `buf[n..]`,
    and conserves every stream byte across EOF, full-buffer, and error exits. -/
theorem io_fill_exact [StdioRuntime] {R : Type _} (inst : alloc.io.read.Read R)
    (r : R) (buf : Slice U8) (steps : List ReadStep) (hrm : ReadModel inst r steps) :
    ∃ (n : Usize) (res : core.result.Result Unit core.io.error.Error)
      (r' : R) (buf' : Slice U8) (rest : List ReadStep),
      io.fill inst r buf = ok ((n, res), r', buf') ∧
      n.val ≤ buf.val.length ∧ buf'.val.length = buf.val.length ∧
      buf'.val.drop n.val = buf.val.drop n.val ∧
      buf'.val.take n.val ++ streamBytes rest = streamBytes steps ∧
      (res = .Ok () → ReadModel inst r' rest) ∧
      stepsMeasure rest ≤ stepsMeasure steps ∧
      ((res = .Ok () ∧ n.val = buf.val.length ∧ streamOutcome rest = streamOutcome steps ∧
        (0 < buf.val.length → stepsMeasure rest < stepsMeasure steps)) ∨
       (res = .Ok () ∧ n.val < buf.val.length ∧ rest = [] ∧ streamOutcome steps = .Ok ()) ∨
       (∃ e : core.io.error.Error, res = .Err e ∧ rest = [] ∧ streamOutcome steps = .Err e)) := by
  obtain ⟨n, res, r', buf', rest, hloop, _, hnb, hbl, _, hdr, hsb, hrm', hms, hout⟩ :=
    io_fill_loop_spec inst (stepsMeasure steps) steps (le_refl _) r buf 0#usize hrm (Nat.zero_le _)
  refine ⟨n, res, r', buf', rest, ?_, hnb, hbl, hdr, by simpa using hsb, hrm', hms, by simpa using hout⟩
  unfold io.fill; simp only [hloop, bind_ok]; rfl

/-- **Theorem (`StdioVerify.io_fill_refuses_lying_reader`):** If a `Read`
    implementation returns `Ok n` with `n > buf.len`, `io::fill` panics in both
    `dev` and `release` instead of indexing out of bounds. -/
theorem io_fill_refuses_lying_reader [StdioRuntime] {R : Type _} (inst : alloc.io.read.Read R)
    (r r1 : R) (buf s1 : Slice U8) (n : Usize)
    (hpos : 0 < buf.val.length) (hlie : buf.val.length < n.val)
    (hread : inst.read r buf = ok (.Ok n, r1, s1)) :
    io.fill inst r buf = fail .panic := by
  have hlt : (0#usize : Usize) < Slice.len buf := (UScalar.lt_equiv ..).mpr hpos
  obtain ⟨⟨s, back⟩, hs, hsv, _, hback⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := 0#usize } buf (Nat.zero_le _))
  have hs_eq : s = buf := Slice.ext s buf (by simpa using hsv)
  have hb1_len : (back s1).val.length = buf.val.length := by rw [hback s1, List.length_setSlice!]
  obtain ⟨rem, hrem, hremv⟩ := sub_usize_both (Slice.len (back s1)) 0#usize (Nat.zero_le _)
  have hrem_eq : rem.val = buf.val.length := by
    rw [hremv, Slice.len_val, Slice.length, hb1_len]; change _ - 0 = _; omega
  have hnz : n.val ≠ 0 := by omega
  have hstep : io.fill_loop.body inst r buf 0#usize = fail .panic := by
    unfold io.fill_loop.body
    cases hnv : n.val with
    | zero => exact absurd hnv hnz
    | succ m0 =>
      have hnot_lt : ¬ (m0 < rem.val) := by omega
      simp [hlt, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs, hs_eq, hread, hnv,
            hrem, hnot_lt, threads_std.core.fmt.rt.Argument.new_display, threads_std.core.fmt.Arguments.new]
  unfold io.fill
  rw [fill_loop_fail hstep, bind_fail]


private theorem medium_heap_const : io.MEDIUM_HEAP_LEN = ok 65536#usize := by
  unfold io.MEDIUM_HEAP_LEN
  have hle : (64#usize : Usize).val * (1024#usize : Usize).val ≤ UScalar.max .Usize := by
    have := usize_max_ge_2_32; change 64 * 1024 ≤ UScalar.max .Usize; omega
  obtain ⟨c, hc, hcv⟩ := mul_usize_both 64#usize 1024#usize hle
  have hceq : c = 65536#usize := UScalar.eq_of_val_eq (by simpa using hcv)
  rw [hceq] at hc; simp only [hc]

private theorem max_heap_const : io.MAX_HEAP_LEN = ok 1048576#usize := by
  unfold io.MAX_HEAP_LEN
  obtain ⟨c, hc, hcv, _⟩ := Checked.succeeds (Usize.ShiftLeft_IScalar_spec 1#usize 20#i32 (by decide) (by
    rcases System.Platform.numBits_eq with e | e <;> (rw [e]; decide)))
  have hceq : c = 1048576#usize := UScalar.eq_of_val_eq (by
    rw [hcv, Nat.shiftLeft_eq, Usize.size, Usize.numBits]
    rcases System.Platform.numBits_eq with e | e <;> (rw [UScalarTy.Usize_numBits_eq, e]; decide))
  rw [hc, hceq]

private theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases h : b.val < a.val <;> simp [h] <;> omega

private theorem stream_heap_loop_done [StdioRuntime] {R : Type _} {inst : alloc.io.read.Read R}
    {r : R} {buf : alloc.vec.Vec U8} {start : Usize} {h : wrappers.Hasher}
    {out : core.result.Result Unit core.io.error.Error × R × alloc.vec.Vec U8 × wrappers.Hasher}
    (hb : io.stream_heap_loop.body inst r buf start h = ok (ControlFlow.done out)) :
    io.stream_heap_loop inst r buf start h = ok out := by
  unfold io.stream_heap_loop; rw [loop.eq_1]; simp [hb]

private theorem stream_heap_loop_cont [StdioRuntime] {R : Type _} {inst : alloc.io.read.Read R}
    {r r' : R} {buf buf' : alloc.vec.Vec U8} {start start' : Usize} {h h' : wrappers.Hasher}
    (hb : io.stream_heap_loop.body inst r buf start h = ok (ControlFlow.cont (r', buf', start', h'))) :
    io.stream_heap_loop inst r buf start h = io.stream_heap_loop inst r' buf' start' h' := by
  unfold io.stream_heap_loop; rw [loop.eq_1]; simp [hb]

/-- Inductive specification of `io::stream_heap` over any `ReadModel` reader:
    hashes `buf[..start] ++ streamBytes steps` in exact order (even BEFORE
    returning `Err e`), grows the buffer progressively up to `MAX_HEAP_LEN`,
    and returns `streamOutcome steps`. -/
theorem io_stream_heap_loop_spec [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (m : Nat) :
    ∀ (steps : List ReadStep) (_hm : stepsMeasure steps ≤ m)
      (r : R) (buf : alloc.vec.Vec U8) (start : Usize) (h : wrappers.Hasher),
      ReadModel inst r steps →
      start.val < buf.val.length →
      buf.val.length ≤ 1048576 →
      h.poisoned = false →
      (h.absorbed ++ buf.val.take start.val ++ streamBytes steps).length < 2 ^ 64 →
      ∃ (r' : R) (buf' : alloc.vec.Vec U8) (h' : wrappers.Hasher),
        io.stream_heap_loop inst r buf start h = ok (streamOutcome steps, r', buf', h') ∧
        h' = { h with absorbed := h.absorbed ++ buf.val.take start.val ++ streamBytes steps } := by
  induction m with
  | zero =>
    intro steps hm r buf start h hrm hst hbl hp hroom
    have hs0 : steps = [] := by
      cases steps with
      | nil => rfl
      | cons s _ => cases s <;> simp [stepsMeasure, ReadStep.measure] at hm
    subst hs0
    obtain ⟨⟨s, back⟩, hvec_im, hsv, hslen, hback⟩ := Checked.succeeds
      (alloc.vec.Vec.index_mut_RangeFrom_spec buf { start } (Nat.le_of_lt hst))
    have hslen' : s.val.length = buf.val.length - start.val := hslen
    obtain ⟨filled, res, r1, s1, rest, hfill, hfl, hs1l, _, hsb, _, _, hout⟩ :=
      io_fill_exact inst r s [] hrm
    have hspos : 0 < s.val.length := by rw [hslen']; omega
    have hfl0 : filled.val = 0 := by
      rcases hout with ⟨_, _, _, hlt⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, h2⟩
      · exact absurd (hlt hspos) (by simp [stepsMeasure])
      · have htk : (s1.val.take filled.val).length = 0 := by
          have hlen := congrArg List.length hsb
          simp only [streamBytes, List.length_append, List.length_nil] at hlen; omega
        rw [List.length_take, hs1l, Nat.min_eq_left hfl] at htk; exact htk
      · simp [streamOutcome] at h2
    have hres_ok : res = .Ok () := by
      rcases hout with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, _, h2⟩
      · exact h1
      · exact h1
      · simp [streamOutcome] at h2
    have hsum_le : start.val + filled.val ≤ UScalar.max .Usize := by
      have := usize_max_ge_2_32; omega
    obtain ⟨n, hn, hnv⟩ := add_usize_both start filled hsum_le
    have hnv_eq : n.val = start.val := by rw [hnv, hfl0, Nat.add_zero]
    set buf1 : alloc.vec.Vec U8 := back s1
    have hbuf1_val : buf1.val = buf.val.setSlice! start.val s1.val := hback s1
    have hbuf1_len : buf1.val.length = buf.val.length := by rw [hbuf1_val, List.length_setSlice!]
    have hbuf1_take : buf1.val.take n.val = buf.val.take start.val := by
      rw [hnv_eq, hbuf1_val]
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, List.length_setSlice!]
      · intro i hi1 hi2
        rw [List.length_take, List.length_setSlice!] at hi1
        rw [List.getElem_take, List.getElem_take,
            List.getElem_setSlice!_prefix buf.val s1.val start.val i ⟨by omega, by omega⟩]
    obtain ⟨s2, hs2, hs2v, _⟩ := Checked.succeeds
      (alloc.vec.Vec.index_RangeTo_spec buf1 { «end» := n }
        (by change n.val ≤ buf1.val.length; rw [hbuf1_len, hnv_eq]; omega))
    have hs2_val : s2.val = buf.val.take start.val := by
      rw [hs2v, list_slice_zero_eq_take]; exact hbuf1_take
    obtain ⟨h1, ub, hupd, hback_h⟩ := hc.hasher_update_ok h s2 hp
      (by rw [hs2_val]; simpa only [streamBytes, List.append_nil] using hroom)
    have hnlt_v : n.val < (back s1).val.length := by
      change n.val < buf1.val.length; rw [hbuf1_len, hnv_eq]; exact hst
    refine ⟨r1, buf1, ub h1, ?_, by rw [hback_h, hs2_val]; simp [streamBytes]⟩
    apply stream_heap_loop_done
    unfold io.stream_heap_loop.body wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
    simp [buf1, hvec_im, hfill, hn, hs2, hupd, hres_ok, core.result.Result.Insts.CoreOpsTry.branch,
          massert, hnlt_v, streamOutcome]
  | succ m' ih =>
    intro steps hm r buf start h hrm hst hbl hp hroom
    obtain ⟨⟨s, back⟩, hvec_im, hsv, hslen, hback⟩ := Checked.succeeds
      (alloc.vec.Vec.index_mut_RangeFrom_spec buf { start } (Nat.le_of_lt hst))
    have hslen' : s.val.length = buf.val.length - start.val := hslen
    obtain ⟨filled, res, r1, s1, rest, hfill, hfl, hs1l, _, hsb, hrm1, _, hout⟩ :=
      io_fill_exact inst r s steps hrm
    have hspos : 0 < s.val.length := by rw [hslen']; omega
    have hsum_le : start.val + filled.val ≤ UScalar.max .Usize := by
      have := usize_max_ge_2_32; omega
    obtain ⟨n, hn, hnv⟩ := add_usize_both start filled hsum_le
    set buf1 : alloc.vec.Vec U8 := back s1
    have hbuf1_val : buf1.val = buf.val.setSlice! start.val s1.val := hback s1
    have hbuf1_len : buf1.val.length = buf.val.length := by rw [hbuf1_val, List.length_setSlice!]
    have hbuf1_take : buf1.val.take n.val = buf.val.take start.val ++ s1.val.take filled.val := by
      rw [hnv, hbuf1_val]
      apply List.ext_getElem
      · rw [List.length_take, List.length_setSlice!, List.length_append, List.length_take,
            List.length_take, hs1l]; omega
      · intro i hi1 hi2
        rw [List.length_take, List.length_setSlice!] at hi1
        rw [List.getElem_take]
        by_cases h1 : i < start.val
        · rw [List.getElem_setSlice!_prefix buf.val s1.val start.val i ⟨h1, by omega⟩,
              List.getElem_append_left (by simp; omega), List.getElem_take]
        · rw [List.getElem_setSlice!_middle buf.val s1.val start.val i
                ⟨by omega, by rw [hs1l, hslen']; omega, by omega⟩,
              List.getElem_append_right (by simp; omega), List.getElem_take]
          congr 1; simp; omega
    obtain ⟨s2, hs2, hs2v, _⟩ := Checked.succeeds
      (alloc.vec.Vec.index_RangeTo_spec buf1 { «end» := n }
        (by change n.val ≤ buf1.val.length; rw [hbuf1_len, hnv]; omega))
    have hs2_val : s2.val = buf.val.take start.val ++ s1.val.take filled.val := by
      rw [hs2v, list_slice_zero_eq_take]; exact hbuf1_take
    have htotal : (h.absorbed ++ s2.val ++ streamBytes rest).length < 2 ^ 64 := by
      simpa only [hs2_val, List.append_assoc, hsb] using hroom
    obtain ⟨h1, ub, hupd, hback_h⟩ := hc.hasher_update_ok h s2 hp
      (by rw [List.length_append] at htotal; omega)
    have hnext : ((ub h1).absorbed ++ streamBytes rest).length < 2 ^ 64 := by
      rw [hback_h]; exact htotal
    have hupd1 : ub h1 = { h with absorbed := h.absorbed ++ buf.val.take start.val ++ s1.val.take filled.val } := by
      rw [hback_h, hs2_val, List.append_assoc]
    rcases hout with ⟨rfl, hfull, hout_eq, hmlt⟩ | ⟨rfl, hshort, rfl, hout_ok⟩ | ⟨e, rfl, rfl, hout_err⟩
    · -- Full buffer (`filled = s.len`, so `n = buf.len`, `filled > 0`): grow if `< MAX_HEAP_LEN` and continue!
      have hfpos : 0 < filled.val := by rw [hfull]; exact hspos
      have hfgt0 : filled > 0#usize := (UScalar.lt_equiv ..).mpr hfpos
      have hneq : n.val = buf1.val.length := by rw [hnv, hfull, hslen', hbuf1_len]; omega
      have hnlt_v : ¬ (n.val < (back s1).val.length) := by change ¬ (n.val < buf1.val.length); omega
      have hm1 : stepsMeasure rest ≤ m' := by have := hmlt hspos; omega
      have hp1 : (ub h1).poisoned = false := by rw [hupd1]; exact hp
      by_cases hgrow : (back s1).val.length < 1048576
      · have hmul_le : (alloc.vec.Vec.len buf1).val * (4#usize : Usize).val ≤ UScalar.max .Usize := by
          have := usize_max_ge_2_32; change buf1.val.length * 4 ≤ UScalar.max .Usize; omega
        obtain ⟨b4, hb4, hb4v⟩ := mul_usize_both (alloc.vec.Vec.len buf1) 4#usize hmul_le
        set bnext := core.cmp.impls.OrdUsize.min b4 1048576#usize
        have hbnext_pos : 0 < bnext.val := by
          rw [ord_usize_min_val, hb4v]; change 0 < min (buf1.val.length * 4) 1048576; omega
        have hbnext_le : bnext.val ≤ 1048576 := by
          rw [ord_usize_min_val]; change min b4.val 1048576 ≤ 1048576; exact Nat.min_le_right _ _
        obtain ⟨buf2, hbuf2, hbuf2v⟩ := Checked.succeeds
          (alloc.vec.Vec.resize_spec core.clone.CloneU8 buf1 bnext 0#u8 rfl)
        have hbuf2l : buf2.val.length = bnext.val := by rw [hbuf2v, List.resize_length]
        obtain ⟨r', buf', h', hloop, hh'⟩ :=
          ih rest hm1 r1 buf2 0#usize (ub h1) (hrm1 rfl) (by rw [hbuf2l]; exact hbnext_pos)
            (by rw [hbuf2l]; exact hbnext_le) hp1 (by simpa using hnext)
        have hstep : io.stream_heap_loop.body inst r buf start h =
            ok (.cont (r1, buf2, 0#usize, ub h1)) := by
          unfold io.stream_heap_loop.body wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
          have hmul_b : alloc.vec.Vec.len (back s1) * 4#usize = ok b4 ∧
              (alloc.vec.Vec.len (back s1)).wrapping_mul 4#usize = b4 ∧ lift b4 = ok b4 := hb4
          have hres_b : alloc.vec.Vec.resize core.clone.CloneU8 (back s1)
              (core.cmp.impls.OrdUsize.min b4 1048576#usize) 0#u8 = ok buf2 := hbuf2
          simp [buf1, hvec_im, hfill, hn, hs2, hupd, core.result.Result.Insts.CoreOpsTry.branch,
                massert, hnlt_v, hfpos, max_heap_const, hgrow]
          rw [show Usize.ofNatCore (back s1).val.length _ = alloc.vec.Vec.len (back s1) from rfl]
          simp [hmul_b, Std.lift, hres_b]
        refine ⟨r', buf', h', ?_, ?_⟩
        · rw [stream_heap_loop_cont hstep, ← hout_eq]; exact hloop
        · rw [hh', hupd1, show (0#usize : Usize).val = 0 from rfl]
          simp only [List.take_zero, List.nil_append, List.append_assoc, hsb]
      · have hbuf1_pos : 0 < buf1.val.length := by rw [hbuf1_len]; omega
        obtain ⟨r', buf', h', hloop, hh'⟩ :=
          ih rest hm1 r1 buf1 0#usize (ub h1) (hrm1 rfl) hbuf1_pos
            (by rw [hbuf1_len]; exact hbl) hp1 (by simpa using hnext)
        have hstep : io.stream_heap_loop.body inst r buf start h =
            ok (.cont (r1, buf1, 0#usize, ub h1)) := by
          unfold io.stream_heap_loop.body wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
          simp [buf1, hvec_im, hfill, hn, hs2, hupd, core.result.Result.Insts.CoreOpsTry.branch,
                massert, hnlt_v, hfpos, max_heap_const, hgrow]
        refine ⟨r', buf', h', ?_, ?_⟩
        · rw [stream_heap_loop_cont hstep, ← hout_eq]; exact hloop
        · rw [hh', hupd1, show (0#usize : Usize).val = 0 from rfl]
          simp only [List.take_zero, List.nil_append, List.append_assoc, hsb]
    · -- Short read (`filled < s.len`, EOF): hash final bytes and return `Ok ()`!
      have hnlt_v : n.val < (back s1).val.length := by
        change n.val < buf1.val.length; rw [hnv, hbuf1_len]; rw [hslen'] at hshort; omega
      refine ⟨r1, buf1, ub h1, ?_, ?_⟩
      · apply stream_heap_loop_done
        unfold io.stream_heap_loop.body wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
        simp [buf1, hvec_im, hfill, hn, hs2, hupd, core.result.Result.Insts.CoreOpsTry.branch,
              massert, hnlt_v, hout_ok]
      · rw [hupd1]; simp only [streamBytes, List.append_nil] at hsb; rw [hsb]
    · -- Non-`Interrupted` error: hash all bytes read BEFORE returning `Err e`!
      refine ⟨r1, buf1, ub h1, ?_, ?_⟩
      · apply stream_heap_loop_done
        unfold io.stream_heap_loop.body wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
        simp [buf1, hvec_im, hfill, hn, hs2, hupd, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hout_err]
      · rw [hupd1]; simp only [streamBytes, List.append_nil] at hsb; rw [hsb]

/-- **Theorem (`StdioVerify.io_stream_heap_exact`):** For any nonempty heap
    buffer `buf` (`start < buf.len ≤ MAX_HEAP_LEN`) and any `ReadModel` reader,
    `io::stream_heap` hashes `buf[..start] ++ streamBytes steps` in exact order
    (even BEFORE propagating `Err e`) and returns `streamOutcome steps`. -/
theorem io_stream_heap_exact [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (r : R) (buf : alloc.vec.Vec U8)
    (start : Usize) (h : wrappers.Hasher) (steps : List ReadStep)
    (hrm : ReadModel inst r steps) (hst : start.val < buf.val.length)
    (hbl : buf.val.length ≤ 1048576) (hp : h.poisoned = false)
    (hroom : (h.absorbed ++ buf.val.take start.val ++ streamBytes steps).length < 2 ^ 64) :
    ∃ (r' : R) (buf' : alloc.vec.Vec U8) (h' : wrappers.Hasher),
      io.stream_heap inst r buf start h = ok (streamOutcome steps, r', buf', h') ∧
      h' = { h with absorbed := h.absorbed ++ buf.val.take start.val ++ streamBytes steps } :=
  io_stream_heap_loop_spec hc inst (stepsMeasure steps) steps (le_refl _) r buf start h hrm hst hbl hp hroom

/-- **Theorem (`StdioVerify.io_copy_wide_unhinted_exact`):** Without a heap
    capacity (`h.hint = none`), `io::copy_wide` uses the 8 KiB stack fast path or
    promotes to a 64 KiB heap buffer, conserving every byte of `streamBytes steps`
    in order before returning `streamOutcome steps`. -/
theorem io_copy_wide_unhinted_exact [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (r : R) (h : wrappers.Hasher)
    (steps : List ReadStep) (hrm : ReadModel inst r steps)
    (hnohint : h.hint = none) (hp : h.poisoned = false)
    (hroom : (h.absorbed ++ streamBytes steps).length < 2 ^ 64) :
    ∃ h' : wrappers.Hasher,
      io.copy_wide inst r h = ok (streamOutcome steps, h') ∧
      h' = { h with absorbed := h.absorbed ++ streamBytes steps } := by
  set small : Std.Array U8 8192#usize := Std.Array.repeat 8192#usize 0#u8
  obtain ⟨n, res, r1, s1, rest, hfill, hnl, hs1l, _, hsb, hrm1, _, hout⟩ :=
    io_fill_exact inst r small.to_slice steps hrm
  have hsmall_len : small.to_slice.val.length = 8192 := by
    simp [Array.to_slice, small.property]
  have hs1_len : s1.val.length = 8192 := by rw [hs1l, hsmall_len]
  set small1 : Std.Array U8 8192#usize := Array.from_slice small s1
  have hsmall1_val : small1.val = s1.val := Array.from_slice_val small s1 hs1_len
  have hsmall1_sl_val : small1.to_slice.val = s1.val := by
    simp [Array.to_slice, hsmall1_val]
  have hsmall1_sl_len : small1.to_slice.val.length = 8192 := by rw [hsmall1_sl_val, hs1_len]
  have hn_le_8192 : n.val ≤ 8192 := by rw [← hsmall_len]; exact hnl
  rcases hout with ⟨rfl, hfull, hout_eq, _⟩ | ⟨rfl, hshort, rfl, hout_ok⟩ | ⟨e, rfl, rfl, hout_err⟩
  · -- Full 8 KiB stack read with `Ok ()`: promote to 64 KiB heap buffer and call `stream_heap`!
    have hn_eq : n.val = 8192 := by rw [hfull, hsmall_len]
    have hnlt : ¬ (n < Slice.len small1.to_slice) := fun hlt => by
      have := (UScalar.lt_equiv ..).mp hlt
      rw [Slice.len_val, Slice.length, hsmall1_sl_len] at this; omega
    obtain ⟨v64, hv64, _, hv64_len⟩ := Checked.succeeds
      (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 65536#usize rfl)
    obtain ⟨⟨s3, back3⟩, hvec_im, _, hs3l, hback3⟩ := Checked.succeeds
      (alloc.vec.Vec.index_mut_RangeTo_spec v64 { «end» := n }
        (by change n.val ≤ v64.length; rw [hv64_len, hn_eq]; decide))
    have hcopy_eq : s3.val.length = small1.to_slice.val.length := by
      have hs3l' : s3.val.length = n.val := hs3l
      rw [hs3l', hn_eq, hsmall1_sl_len]
    obtain ⟨s5, hs5, hs5v⟩ := Checked.succeeds
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 small1.to_slice hcopy_eq)
    set buf1 : alloc.vec.Vec U8 := back3 s5
    have hbuf1_val : buf1.val = v64.val.setSlice! 0 s5.val := hback3 s5
    have hbuf1_len : buf1.val.length = 65536 := by rw [hbuf1_val, List.length_setSlice!]; exact hv64_len
    have hbuf1_take : buf1.val.take n.val = s1.val.take n.val := by
      rw [hbuf1_val, list_setSlice_zero_eq _ _ (by rw [hs5v, hsmall1_sl_len]; change 8192 ≤ v64.length; rw [hv64_len]; decide)]
      rw [hs5v, hsmall1_sl_val, List.take_append_of_le_length (by rw [hs1_len, hn_eq]),
          List.take_of_length_le (by rw [hs1_len, hn_eq])]
    obtain ⟨r', buf', h', hsh, hh'⟩ :=
      io_stream_heap_exact hc inst r1 buf1 n h rest (hrm1 rfl)
        (by rw [hbuf1_len, hn_eq]; decide) (by rw [hbuf1_len]; decide) hp
        (by rw [hbuf1_take, List.append_assoc, hsb]; exact hroom)
    refine ⟨h', ?_, ?_⟩
    · unfold io.copy_wide wrappers.Hasher.length_hint blake3_servil_core.__private.hasher_length_hint
      have hnlt_v : ¬ (n.val < 8192) := by omega
      simp [small, small1, buf1, hc.hasher_length_hint_exact, hnohint, Std.lift, Array.to_slice_mut,
            hfill, hnlt_v, core.result.Result.is_err, medium_heap_const, hv64,
            hvec_im, hs5, hsh, hout_eq]
    · rw [hh', hbuf1_take, List.append_assoc, hsb]
  · -- Short stack read (`n < 8192`, EOF): update directly and return `Ok ()`!
    have hnlt_v : n.val < 8192 := by rw [hsmall_len] at hshort; exact hshort
    obtain ⟨s3, hs3, hs3v, _⟩ := Checked.succeeds
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } small1.to_slice (by change n.val ≤ small1.to_slice.val.length; rw [hsmall1_sl_len]; exact hn_le_8192))
    have hs3_val : s3.val = s1.val.take n.val := by
      rw [hs3v, list_slice_zero_eq_take, hsmall1_sl_val]
    obtain ⟨h1, ub, hupd, hback_h⟩ := hc.hasher_update_ok h s3 hp
      (by simp only [streamBytes, List.append_nil] at hsb; rw [hs3_val, hsb]; exact hroom)
    refine ⟨ub h1, ?_, ?_⟩
    · unfold io.copy_wide wrappers.Hasher.length_hint blake3_servil_core.__private.hasher_length_hint
             wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
      simp [small, small1, hc.hasher_length_hint_exact, hnohint, Std.lift, Array.to_slice_mut,
            hfill, hnlt_v, core.array.Array.index, core.ops.index.IndexSlice,
            Slice.index_SliceIndexRangeToUsizeSliceInst, hs3, hupd, hout_ok]
    · rw [hback_h, hs3_val]; simp only [streamBytes, List.append_nil] at hsb; rw [hsb]
  · -- Stack read hit error `Err e`: hash all `n` bytes read BEFORE returning `Err e`!
    obtain ⟨s3, hs3, hs3v, _⟩ := Checked.succeeds
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } small1.to_slice (by change n.val ≤ small1.to_slice.val.length; rw [hsmall1_sl_len]; exact hn_le_8192))
    have hs3_val : s3.val = s1.val.take n.val := by
      rw [hs3v, list_slice_zero_eq_take, hsmall1_sl_val]
    obtain ⟨h1, ub, hupd, hback_h⟩ := hc.hasher_update_ok h s3 hp
      (by simp only [streamBytes, List.append_nil] at hsb; rw [hs3_val, hsb]; exact hroom)
    refine ⟨ub h1, ?_, ?_⟩
    · unfold io.copy_wide wrappers.Hasher.length_hint blake3_servil_core.__private.hasher_length_hint
             wrappers.Hasher.update blake3_servil_core.incremental.Hasher.update
      by_cases hnlt_v : n.val < 8192
      · simp [small, small1, hc.hasher_length_hint_exact, hnohint, Std.lift, Array.to_slice_mut,
              hfill, hnlt_v, core.array.Array.index, core.ops.index.IndexSlice,
              Slice.index_SliceIndexRangeToUsizeSliceInst, hs3, hupd, hout_err]
      · simp [small, small1, hc.hasher_length_hint_exact, hnohint, Std.lift, Array.to_slice_mut,
              hfill, hnlt_v, core.result.Result.is_err, core.array.Array.index,
              core.ops.index.IndexSlice, Slice.index_SliceIndexRangeToUsizeSliceInst,
              hs3, hupd, hout_err]
    · rw [hback_h, hs3_val]; simp only [streamBytes, List.append_nil] at hsb; rw [hsb]

/-- **Theorem (`StdioVerify.io_copy_wide_hinted_exact`):** With any positive
    heap capacity `h.hint = some cap` (`0 < cap`, including `cap > Usize.max`
    clamped safely to `MAX_HEAP_LEN`), `io::copy_wide` conserves every byte of
    `streamBytes steps` in order and returns `streamOutcome steps`. -/
theorem io_copy_wide_hinted_exact [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (r : R) (h : wrappers.Hasher)
    (cap : U64) (steps : List ReadStep) (hrm : ReadModel inst r steps)
    (hhint : h.hint = some cap) (hpos : 0 < cap.val) (hp : h.poisoned = false)
    (hroom : (h.absorbed ++ streamBytes steps).length < 2 ^ 64) :
    ∃ h' : wrappers.Hasher,
      io.copy_wide inst r h = ok (streamOutcome steps, h') ∧
      h' = { h with absorbed := h.absorbed ++ streamBytes steps } := by
  have hheap : ∀ v : alloc.vec.Vec U8,
      (h.absorbed ++ v.val.take (0#usize : Usize).val ++ streamBytes steps).length < 2 ^ 64 := by
    intro v; simpa using hroom
  by_cases hle : cap.val ≤ UScalar.max .Usize
  · obtain ⟨y, hy, hyv⟩ := try_from_u64_ok cap hle
    set cap1 := core.cmp.impls.OrdUsize.min y 1048576#usize
    have hcap1_pos : 0 < cap1.val := by
      rw [ord_usize_min_val, hyv]; change 0 < min cap.val 1048576; omega
    have hcap1_le : cap1.val ≤ 1048576 := by
      rw [ord_usize_min_val]; change min y.val 1048576 ≤ 1048576; exact Nat.min_le_right _ _
    obtain ⟨v, hv, _, hv_len⟩ := Checked.succeeds
      (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 cap1 rfl)
    have hv_len' : v.val.length = cap1.val := hv_len
    obtain ⟨_, _, h', hsh, hh'⟩ :=
      io_stream_heap_exact hc inst r v 0#usize h steps hrm
        (by rw [hv_len']; exact hcap1_pos) (by rw [hv_len']; exact hcap1_le) hp (hheap v)
    refine ⟨h', ?_, by simpa using hh'⟩
    unfold io.copy_wide wrappers.Hasher.length_hint blake3_servil_core.__private.hasher_length_hint
    simp [hc.hasher_length_hint_exact, hhint, hy, max_heap_const,
          core.result.Result.unwrap_or, Std.lift, cap1, hv, hsh]
  · have herr := try_from_u64_err cap (by omega)
    set cap1 := core.cmp.impls.OrdUsize.min 1048576#usize 1048576#usize
    have hcap1_pos : 0 < cap1.val := by rw [ord_usize_min_val]; decide
    have hcap1_le : cap1.val ≤ 1048576 := by rw [ord_usize_min_val]; decide
    obtain ⟨v, hv, _, hv_len⟩ := Checked.succeeds
      (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 cap1 rfl)
    have hv_len' : v.val.length = cap1.val := hv_len
    obtain ⟨_, _, h', hsh, hh'⟩ :=
      io_stream_heap_exact hc inst r v 0#usize h steps hrm
        (by rw [hv_len']; exact hcap1_pos) (by rw [hv_len']; exact hcap1_le) hp (hheap v)
    refine ⟨h', ?_, by simpa using hh'⟩
    unfold io.copy_wide wrappers.Hasher.length_hint blake3_servil_core.__private.hasher_length_hint
    simp [hc.hasher_length_hint_exact, hhint, herr, max_heap_const,
          core.result.Result.unwrap_or, Std.lift, cap1, hv, hsh]

/-- **Theorem (`StdioVerify.hasher_finalize_xof_c2sp`):** `blake3-servil`'s
    `Hasher::finalize_xof` produces an `OutputReader` at cursor 0 whose stream
    matches C2SP `Blake3.blake3` at every byte offset. -/
theorem hasher_finalize_xof_c2sp [rt : StdioRuntime] (hc : StdioContract rt)
    (h : wrappers.Hasher) (hp : h.poisoned = false) :
    ∃ r : wrappers.OutputReader,
      wrappers.Hasher.finalize_xof h = ok r ∧
      r.pos = 0#u64 ∧
      ∀ i : Nat, r.stream i =
        (Blake3.blake3 (cvWords h.key) (u8ToWord h.flags) (bytes h.absorbed) (i + 1)).get! i := by
  obtain ⟨r, hr, hpos, hstr⟩ := hc.hasher_finalize_xof_exact h hp
  refine ⟨r, ?_, hpos, hstr⟩
  unfold wrappers.Hasher.finalize_xof wrappers.OutputReader.from_core
         blake3_servil_core.incremental.Hasher.finalize_xof
  simp [hr]

private theorem copy_wide_exact [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (h : wrappers.Hasher) (r : R)
    (steps : List ReadStep) (hrm : ReadModel inst r steps)
    (hp : h.poisoned = false) (hhint_ok : ∀ c : U64, h.hint = some c → 0 < c.val)
    (hroom : (h.absorbed ++ streamBytes steps).length < 2 ^ 64) :
    io.copy_wide inst r h = ok (streamOutcome steps,
      { h with absorbed := h.absorbed ++ streamBytes steps }) := by
  cases hh : h.hint with
  | none =>
    obtain ⟨_, run, rfl⟩ := io_copy_wide_unhinted_exact hc inst r h steps hrm hh hp hroom
    simpa only [hh] using run
  | some c =>
    obtain ⟨_, run, rfl⟩ := io_copy_wide_hinted_exact hc inst r h c steps hrm hh (hhint_ok c hh) hp hroom
    simpa only [hh] using run

/-- **Theorem (`StdioVerify.io_copy_wide_c2sp_compose`):** End-to-end
    `io::copy_wide` followed by `Hasher::finalize` (for both unhinted 8 KiB→64 KiB→1 MiB
    progressive streaming and hinted heap streaming) produces the exact C2SP
    `Blake3.blake3` digest over `h.absorbed ++ streamBytes steps`. -/
theorem io_copy_wide_c2sp_compose [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (h : wrappers.Hasher) (r : R)
    (steps : List ReadStep) (hrm : ReadModel inst r steps)
    (hp : h.poisoned = false) (hhint_ok : ∀ c : U64, h.hint = some c → 0 < c.val)
    (hroom : (h.absorbed ++ streamBytes steps).length < 2 ^ 64)
    (hok : streamOutcome steps = .Ok ()) :
    ∃ (h' : wrappers.Hasher) (out : blake3_servil_core.Hash),
      io.copy_wide inst r h = ok (.Ok (), h') ∧
      wrappers.Hasher.finalize h' = ok out ∧
      bytes out.val = Blake3.blake3 (cvWords h.key) (u8ToWord h.flags)
        (bytes (h.absorbed ++ streamBytes steps)) 32 := by
  have run := copy_wide_exact hc inst h r steps hrm hp hhint_ok hroom
  rw [hok] at run
  let saved := { h with absorbed := h.absorbed ++ streamBytes steps }
  obtain ⟨out, hout, digest⟩ := hc.hasher_finalize_exact saved hp
  exact ⟨saved, out, run, hout, digest⟩

/-- If the initial empty core update fails (for example on a poisoned state),
    the public wrapper propagates that failure, for any reader and input state.
    The core's decision to fail is a premise, not part of the wrapper proof. -/
theorem hasher_update_reader_precheck [rt : StdioRuntime]
    {R : Type _} (inst : alloc.io.read.Read R) (h : wrappers.Hasher) (r : R)
    (e : Aeneas.Std.Error)
    (stop : rt.hasher_update h (Std.Array.to_slice (Std.Array.empty U8)) = fail e) :
    wrappers.Hasher.update_reader inst h r = fail e := by
  simp only [wrappers.Hasher.update_reader, blake3_servil_core.incremental.Hasher.update,
    Std.lift, bind_ok, stop, bind_fail]

/-- After `update_reader`, the hasher contains exactly the bytes delivered,
    including bytes preceding a terminal I/O error. Returning `&mut Self` on
    success also writes later changes through to the original hasher. -/
theorem hasher_update_reader_c2sp [rt : StdioRuntime] (hc : StdioContract rt)
    {R : Type _} (inst : alloc.io.read.Read R) (h : wrappers.Hasher) (r : R)
    (steps : List ReadStep) (hrm : ReadModel inst r steps)
    (hp : h.poisoned = false) (hhint_ok : ∀ c : U64, h.hint = some c → 0 < c.val)
    (hroom : (h.absorbed ++ streamBytes steps).length < 2 ^ 64) :
    let saved := { h with absorbed := h.absorbed ++ streamBytes steps }
    ∃ (res : core.result.Result wrappers.Hasher core.io.error.Error)
      (back : core.result.Result wrappers.Hasher core.io.error.Error → wrappers.Hasher)
      (out : blake3_servil_core.Hash),
      wrappers.Hasher.update_reader inst h r = ok (res, back) ∧
      (match streamOutcome steps with
       | .Ok _ => res = .Ok saved ∧ ∀ changed, back (.Ok changed) = changed
       | .Err e => res = .Err e) ∧
      back res = saved ∧ wrappers.Hasher.finalize (back res) = ok out ∧
      bytes out.val = Blake3.blake3 (cvWords h.key) (u8ToWord h.flags)
        (bytes (h.absorbed ++ streamBytes steps)) 32 := by
  intro saved
  let empty := Std.Array.to_slice (Std.Array.empty U8)
  have he : empty.val = [] := rfl
  obtain ⟨h0, back, initial, same⟩ := hc.hasher_update_ok h empty hp (by
    rw [he, List.append_nil]; rw [List.length_append] at hroom; omega)
  dsimp only [empty] at initial
  rw [he, List.append_nil] at same
  have unchanged : back h0 = h := same
  have run := copy_wide_exact hc inst h r steps hrm hp hhint_ok hroom
  obtain ⟨out, hout, digest⟩ := hc.hasher_finalize_exact saved hp
  simp only [wrappers.Hasher.update_reader, blake3_servil_core.incremental.Hasher.update,
    Std.lift, bind_ok, initial, uncurry_apply_pair, unchanged, run]
  cases streamOutcome steps with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine ⟨.Ok saved, (fun x => match x with | .Ok h' => h' | _ => saved),
      out, ?_, ⟨rfl, fun _ => rfl⟩, rfl, hout, digest⟩
    rfl
  | Err e =>
    have residual : fromResidualBorrow wrappers.Hasher (core.convert.FromSame core.io.error.Error)
        (.Err e) = ok (.Err e, ()) := by
      simp [fromResidualBorrow, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual, bind_ok, uncurry_apply_pair]
    refine ⟨.Err e, fun _ => saved, out, ?_, rfl, rfl, hout, digest⟩
    rfl

end StdioVerify
