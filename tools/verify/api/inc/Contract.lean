import Api.Funs
import Blake3
import Checked

/-! C2SP BLAKE3 contract (`IncContract`) and constructive witness
    (`runtime_consistent`) for the `blake3-servil-core` public `Hasher` and
    `HasherCore` lifecycle proof suite (`tools/verify/api/inc/`). -/
open Aeneas Aeneas.Std Result inc_api Checked
namespace IncVerify

abbrev A := Aeneas.Std.Array
abbrev S := Aeneas.Std.Slice

def byte (x : U8) : UInt8 := .ofBitVec x.bv
def u8of (b : UInt8) : U8 := ⟨b.toBitVec⟩
def bytes (xs : List U8) : ByteArray := ⟨(xs.map byte).toArray⟩

@[simp] theorem byte_u8of (b : UInt8) : byte (u8of b) = b := rfl
@[simp] theorem u8of_byte (x : U8) : u8of (byte x) = x := by cases x; rfl

theorem map_byte_u8of (l : List UInt8) : (l.map u8of).map byte = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, byte_u8of, ih]

def cvWords (k : A U32 8#usize) : Vector Blake3.Word 8 :=
  ⟨(k.val.map fun w => UInt32.ofBitVec w.bv).toArray, by simp [k.property]⟩

def flagWord (f : U8) : Blake3.Word := UInt32.ofBitVec (f.bv.zeroExtend 32)

/-- Exact C2SP `Blake3.blake3` `n`-byte XOF output for domain `(key, flags)` and message `msg`. -/
def c2spXof (key : A U32 8#usize) (flags : U8) (msg : List U8) (n : Nat) : List UInt8 :=
  (Blake3.blake3 (cvWords key) (flagWord flags) (bytes msg) n).data.toList

/-- Exact C2SP `Blake3.blake3` 32-byte digest. -/
def c2spHash (key : A U32 8#usize) (flags : U8) (msg : List U8) : List UInt8 :=
  c2spXof key flags msg 32

theorem c2spHash_length (key : A U32 8#usize) (flags : U8) (msg : List U8) :
    (c2spHash key flags msg).length = 32 := by
  unfold c2spHash c2spXof Blake3.blake3 Blake3.output Blake3.bytesLE
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero,
             List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
             List.append_nil, ByteArray.data_extract, Array.toList_extract,
             List.extract_eq_take_drop, List.toList_toArray, Nat.sub_zero, List.drop_zero,
             List.length_take, List.length_flatMap]
  have hsum : ∀ xs : List Blake3.Word,
      (xs.map fun w : Blake3.Word => [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8].length).sum =
      4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons w t ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      change 4 + 4 * t.length = 4 * (t.length + 1); omega
  rw [hsum, Vector.length_toList]; decide

theorem usize_numBits_ge32 : 32 ≤ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; omega

theorem usize_max_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; omega

theorem usize_lt_u64 (x : Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rw [UScalarTy.Usize_numBits_eq] at h
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32] at h; omega
  · rw [h64] at h; omega

theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem wrapMul {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem add_u64_both (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ c : U64, (a + b = ok c ∧ Std.U64.wrapping_add a b = c) ∧ c.val = a.val + b.val := by
  have h' : a.val + b.val ≤ UScalar.max .U64 := by
    rw [UScalar.max, UScalarTy.U64_numBits_eq]; omega
  obtain ⟨c, hc_ok, hc_v⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h')
  exact ⟨c, ⟨hc_ok, wrapAdd a b c hc_v⟩, hc_v⟩

theorem sub_u64_both (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, (a - b = ok c ∧ Std.U64.wrapping_sub a b = c) ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc_ok, hc_v, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hc_ok, Checked.wrapSub a b c h hc_v⟩, hc_v⟩

theorem mul_u64_both (a b : U64) (h : a.val * b.val < 2 ^ 64) :
    ∃ c : U64, (a * b = ok c ∧ Std.U64.wrapping_mul a b = c) ∧ c.val = a.val * b.val := by
  have h' : a.val * b.val ≤ UScalar.max .U64 := by
    rw [UScalar.max, UScalarTy.U64_numBits_eq]; omega
  obtain ⟨c, hc_ok, hc_v⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h')
  exact ⟨c, ⟨hc_ok, wrapMul a b c hc_v⟩, hc_v⟩

/-- Abstract well-formedness invariant for `HasherCore`:
    the chunk state matches `domain` and holds `≤ 1024` bytes, the CV stack holds
    `1024 * chunk_state.counter` whole-chunk bytes, and total length `< 2^64`. -/
structure CoreWF (c : incremental.HasherCore) : Prop where
  key_eq : c.chunk_state.key = c.domain.key
  flags_eq : c.chunk_state.flags = c.domain.flags
  buf_le : c.chunk_state.buf.length ≤ 1024
  data_len : c.cv_stack.data.length = 1024 * c.chunk_state.counter.val
  total_lt : 1024 * c.chunk_state.counter.val + c.chunk_state.buf.length < 2 ^ 64

/-- Total bytes currently accumulated inside a `HasherCore`. -/
def coreBytes (c : incremental.HasherCore) : List U8 :=
  c.cv_stack.data ++ c.chunk_state.buf

/-- Abstract well-formedness invariant for `Hasher`:
    well-formed core, stage length `≤ 16384`, and combined length `< 2^64`. -/
structure HasherWF (h : incremental.Hasher) : Prop where
  core_wf : CoreWF h.core
  stage_le : h.stage.buf.length ≤ 16384
  total_lt : (coreBytes h.core).length + h.stage.buf.length < 2 ^ 64

/-- Total bytes currently accumulated inside a `Hasher` (`core ++ stage`). -/
def hasherBytes (h : incremental.Hasher) : List U8 :=
  coreBytes h.core ++ h.stage.buf

/-- Exact XOF stream of an `OutputReader` at length `n`. -/
def readerXof (r : OutputReader) (n : Nat) : List UInt8 :=
  c2spXof r.output.key r.output.flags r.output.msg n

/-- **Boundary contract (`IncContract`):** Captures the exact guarantees of the
    opaque `CvStack`, `ChunkState`, `Stage`, `hasher::{feed, final_node, above}`,
    one-shot kernel, and `#465` poison check beneath `incremental::Hasher`. -/
structure IncContract (rt : IncRuntime) : Prop where
  cvstack_clone_exact : ∀ s, rt.cvstack_clone s = ok s
  cvstack_new_exact : rt.cvstack_new = ok ⟨[], []⟩
  cvstack_clear_exact : ∀ s, rt.cvstack_clear s = ok ⟨[], []⟩
  cvstack_push_exact : ∀ s cv, rt.cvstack_push s cv = ok ⟨s.entries ++ [cv], s.data⟩
  cvstack_merge_exact : ∀ s k target,
    ∃ s', rt.cvstack_merge s k target = ok s' ∧
      s'.data = s.data ∧
      s'.entries.length = min s.entries.length target.val ∧
      (s.entries.length ≤ target.val → s'.entries = s.entries)
  chunk_clone_exact : ∀ ch, rt.chunk_clone ch = ok ch
  chunk_new_exact : ∀ k ctr f p, rt.chunk_new k ctr f p = ok ⟨k, ctr, f, p, []⟩
  chunk_cv_fresh : ∀ ch, ch.counter.val = 0 → ch.buf = [] → rt.chunk_cv ch = ok ch.key
  chunk_counter_exact : ∀ ch, rt.chunk_counter ch = ok ch.counter
  chunk_platform_exact : ∀ ch, rt.chunk_platform ch = ok ch.platform
  chunk_count_exact : ∀ ch, ch.buf.length ≤ 1024 →
    ∃ n : Usize, rt.chunk_count ch = ok n ∧ n.val = ch.buf.length
  chunk_advance_exact : ∀ ch n, ch.counter.val + n.val < 2 ^ 64 →
    ∃ ch', rt.chunk_advance ch n = ok ch' ∧
      ch'.key = ch.key ∧ ch'.flags = ch.flags ∧ ch'.platform = ch.platform ∧
      ch'.buf = ch.buf ∧ ch'.counter.val = ch.counter.val + n.val
  stage_new_exact : rt.stage_new = ok ⟨[]⟩
  stage_clear_exact : ∀ st, rt.stage_clear st = ok ⟨[]⟩
  stage_len_exact : ∀ st, st.buf.length ≤ 16384 →
    ∃ n : Usize, rt.stage_len st = ok n ∧ n.val = st.buf.length
  stage_is_empty_exact : ∀ st, rt.stage_is_empty st = ok st.buf.isEmpty
  stage_as_bytes_exact : ∀ st, st.buf.length ≤ 16384 →
    ∃ sl : S U8, rt.stage_as_bytes st = ok sl ∧ sl.val = st.buf
  kernels_on_exact : ∀ d ch p pl, rt.kernels_on d ch p pl = ok ⟨d.key, d.flags, p⟩
  core_kernels_exact : ∀ c, rt.core_kernels c = ok ⟨c.domain.key, c.domain.flags, c.chunk_state.platform⟩
  assert_not_poisoned_exact : ∀ h,
    (h.state = 512#u16 → rt.assert_not_poisoned h = fail .panic) ∧
    (h.state ≠ 512#u16 → rt.assert_not_poisoned h = ok ())
  hint_buffer_cap_total : ∀ hc, ∃ o : Option Usize, rt.hint_buffer_cap hc = ok o
  prefetch_cold_total : ∀ n p b, rt.prefetch_cold n p b = ok ()
  -- Exact C2SP semantics of `hasher::{feed, final_node, above}`:
  hasher_feed_exact : ∀ k ch st initial inp,
    ch.key = k.key → ch.flags = k.flags → ch.counter = initial →
    ch.buf = [] → st.data = [] →
    ∃ ch1 st1, rt.hasher_feed k ch st initial inp = ok (ch1, st1) ∧
      ch1.key = k.key ∧ ch1.flags = k.flags ∧
      st1.data ++ ch1.buf = inp.val
  hasher_final_node_exact : ∀ k ch st,
    ch.key = k.key → ch.flags = k.flags →
    rt.hasher_final_node k ch st = ok ⟨k.key, k.flags, st.data ++ ch.buf⟩
  hasher_above_exact : ∀ k st (ctr : U64) target node,
    st.data.length = 1024 * ctr.val →
    target.val = popcount64 ctr →
    node.key = k.key → node.flags = k.flags →
    rt.hasher_above k st target node = ok ⟨k.key, k.flags, st.data ++ node.msg⟩
  core_update_pooled_exact : ∀ c inp pl,
    CoreWF c → (coreBytes c).length + inp.val.length < 2 ^ 64 →
    ∃ c', rt.core_update_pooled c inp pl = ok (c', fun x => x) ∧
      CoreWF c' ∧ c'.domain = c.domain ∧
      c'.chunk_state.platform = c.chunk_state.platform ∧
      coreBytes c' = coreBytes c ++ inp.val
  gather_part_exact : ∀ h inp pl hold,
    HasherWF h → h.state ≠ 512#u16 → (hasherBytes h).length + inp.val.length < 2 ^ 64 →
    ∃ rem h' consumed, rt.gather_part h inp pl hold = ok (rem, h') ∧
      inp.val = consumed ++ rem.val ∧
      (hold = false → rem.val = []) ∧
      HasherWF h' ∧ h'.core.domain = h.core.domain ∧
      h'.core.chunk_state.platform = h.core.chunk_state.platform ∧
      h'.state = h.state ∧
      hasherBytes h' = hasherBytes h ++ consumed
  output_root_hash_exact : ∀ o,
    ∃ h : inc_api.Hash, rt.output_root_hash o = ok h ∧
      h.val.map byte = c2spHash o.key o.flags o.msg
  hash_serial_from_exact : ∀ p inp key flags is_root_only,
    ∃ h : inc_api.Hash, rt.hash_serial_from p inp key flags is_root_only = ok h ∧
      h.val.map byte = c2spHash key flags inp.val
  output_reader_new_exact : ∀ o, rt.output_reader_new o = ok ⟨o⟩

/-- Constructive witness proving `IncContract` is non-vacuously satisfiable. -/
@[instance_reducible]
def exampleRuntime : IncRuntime where
  cvstack_clone s := ok s
  cvstack_new := ok ⟨[], []⟩
  cvstack_clear _ := ok ⟨[], []⟩
  cvstack_push s cv := ok ⟨s.entries ++ [cv], s.data⟩
  cvstack_merge s _ target := ok ⟨s.entries.take target.val, s.data⟩
  chunk_clone ch := ok ch
  chunk_new k ctr f p := ok ⟨k, ctr, f, p, []⟩
  chunk_cv ch := ok ch.key
  chunk_counter ch := ok ch.counter
  chunk_platform ch := ok ch.platform
  chunk_count ch :=
    if h : ch.buf.length ≤ Usize.max then
      ok (UScalar.ofNatCore ch.buf.length (by
        rw [Usize.max, Usize.numBits] at h
        rw [UScalarTy.Usize_numBits_eq] at h ⊢
        have := Nat.two_pow_pos System.Platform.numBits; omega))
    else fail .panic
  chunk_advance ch n :=
    if h : ch.counter.val + n.val < 2 ^ 64 then
      let ctr' := UScalar.ofNatCore (ch.counter.val + n.val) (by rw [UScalarTy.U64_numBits_eq]; exact h)
      ok { ch with counter := ctr' }
    else fail .panic
  stage_new := ok ⟨[]⟩
  stage_clear _ := ok ⟨[]⟩
  stage_len st :=
    if h : st.buf.length ≤ Usize.max then
      ok (UScalar.ofNatCore st.buf.length (by
        rw [Usize.max, Usize.numBits] at h
        rw [UScalarTy.Usize_numBits_eq] at h ⊢
        have := Nat.two_pow_pos System.Platform.numBits; omega))
    else fail .panic
  stage_is_empty st := ok st.buf.isEmpty
  stage_as_bytes st :=
    if h : st.buf.length ≤ Usize.max then ok (Slice.from st.buf h) else fail .panic
  kernels_on d _ p _ := ok ⟨d.key, d.flags, p⟩
  core_kernels c := ok ⟨c.domain.key, c.domain.flags, c.chunk_state.platform⟩
  assert_not_poisoned h := if h.state = 512#u16 then fail .panic else ok ()
  hint_buffer_cap _ := ok none
  prefetch_cold _ _ _ := ok ()
  hasher_feed k ch st _ inp := ok ({ ch with key := k.key, flags := k.flags, buf := [] },
    { st with data := inp.val })
  hasher_final_node k ch st := ok ⟨k.key, k.flags, st.data ++ ch.buf⟩
  hasher_above k st _ node := ok ⟨k.key, k.flags, st.data ++ node.msg⟩
  core_update_pooled c inp _ :=
    let all := coreBytes c ++ inp.val
    let chunks := all.length / 1024
    if h : chunks < 2 ^ 64 then
      let c' : incremental.HasherCore :=
        { domain := c.domain,
          chunk_state := ⟨c.domain.key,
            UScalar.ofNatCore chunks (by rw [UScalarTy.U64_numBits_eq]; exact h),
            c.domain.flags, c.chunk_state.platform, all.drop (1024 * chunks)⟩,
          cv_stack := ⟨c.cv_stack.entries, all.take (1024 * chunks)⟩ }
      ok (c', fun x => x)
    else fail .panic
  gather_part h inp _ _ :=
    let all := hasherBytes h ++ inp.val
    let chunks := all.length / 1024
    if hc : chunks < 2 ^ 64 then
      let c' : incremental.HasherCore :=
        { domain := h.core.domain,
          chunk_state := ⟨h.core.domain.key,
            UScalar.ofNatCore chunks (by rw [UScalarTy.U64_numBits_eq]; exact hc),
            h.core.domain.flags, h.core.chunk_state.platform, all.drop (1024 * chunks)⟩,
          cv_stack := ⟨h.core.cv_stack.entries, all.take (1024 * chunks)⟩ }
      ok (Slice.from [] (Nat.zero_le _), { h with core := c', stage := ⟨[]⟩ })
    else fail .panic
  output_root_hash o :=
    ok (.from ((c2spHash o.key o.flags o.msg).map u8of)
          (by rw [List.length_map, c2spHash_length]; rfl))
  hash_serial_from _ inp key flags _ :=
    ok (.from ((c2spHash key flags inp.val).map u8of)
          (by rw [List.length_map, c2spHash_length]; rfl))
  output_reader_new o := ok ⟨o⟩

/-- **Theorem (`IncVerify.runtime_consistent`):** `IncContract` is non-vacuously
    satisfiable (constructively witnessed by `exampleRuntime`). -/
theorem runtime_consistent : ∃ rt : IncRuntime, IncContract rt := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by
    have := usize_max_ge; rw [UScalar.max, UScalarTy.Usize_numBits_eq] at this
    rw [Usize.max, Usize.numBits]; exact this
  refine ⟨exampleRuntime,
    ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_,
     fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
     ?_, ?_, rfl, fun _ => rfl, ?_, fun _ => rfl, ?_, fun _ _ _ _ => rfl, fun _ => rfl,
     ?_, fun _ => ⟨none, rfl⟩, fun _ _ _ => rfl,
     ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
     ?_, ?_, ?_, ?_, fun _ => rfl⟩⟩
  · intro s _ target
    refine ⟨_, rfl, rfl, by simp [Nat.min_comm], fun hle => List.take_of_length_le hle⟩
  · intro ch hle
    have h1 : ch.buf.length ≤ Usize.max := by omega
    refine ⟨_, by change (if h : _ then _ else _) = _; rw [dite_eq_left h1],
            by rw [UScalar.ofNatCore_val_eq]⟩
  · intro ch n hlt
    let ctr' := UScalar.ofNatCore (ch.counter.val + n.val) (by rw [UScalarTy.U64_numBits_eq]; exact hlt)
    refine ⟨{ ch with counter := ctr' }, by change (if h : _ then _ else _) = _; rw [dite_eq_left hlt],
            rfl, rfl, rfl, rfl, by rw [UScalar.ofNatCore_val_eq]⟩
  · intro st hle
    have h1 : st.buf.length ≤ Usize.max := by omega
    refine ⟨_, by change (if h : _ then _ else _) = _; rw [dite_eq_left h1],
            by rw [UScalar.ofNatCore_val_eq]⟩
  · intro st hle
    have h1 : st.buf.length ≤ Usize.max := by omega
    refine ⟨_, by change (if h : _ then _ else _) = _; rw [dite_eq_left h1], Slice.from_val _ _⟩
  · intro h
    refine ⟨fun heq => by change (if h.state = 512#u16 then _ else _) = _; simp [heq],
            fun hne => by change (if h.state = 512#u16 then _ else _) = _; simp [hne]⟩
  · intro k ch st initial inp _ _ _ _ _
    exact ⟨_, _, rfl, rfl, rfl, by simp⟩
  · intro c inp _ hwf hlt
    set all := coreBytes c ++ inp.val
    have hall_lt : all.length < 2 ^ 64 := by simp [all]; exact hlt
    have hch_lt : all.length / 1024 < 2 ^ 64 := by omega
    let c' : incremental.HasherCore :=
      { domain := c.domain,
        chunk_state := ⟨c.domain.key,
          UScalar.ofNatCore (all.length / 1024) (by rw [UScalarTy.U64_numBits_eq]; exact hch_lt),
          c.domain.flags, c.chunk_state.platform, all.drop (1024 * (all.length / 1024))⟩,
        cv_stack := ⟨c.cv_stack.entries, all.take (1024 * (all.length / 1024))⟩ }
    refine ⟨c', by change (if h : _ then _ else _) = _; rw [dite_eq_left hch_lt],
            ⟨rfl, rfl, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
    · rw [List.length_drop]; omega
    · rw [List.length_take, UScalar.ofNatCore_val_eq]; omega
    · rw [UScalar.ofNatCore_val_eq, List.length_drop]; omega
    · unfold coreBytes; exact List.take_append_drop _ _
  · intro h inp _ _ hwf _ hlt
    set all := hasherBytes h ++ inp.val
    have hall_lt : all.length < 2 ^ 64 := by simp [all]; exact hlt
    have hch_lt : all.length / 1024 < 2 ^ 64 := by omega
    let c' : incremental.HasherCore :=
      { domain := h.core.domain,
        chunk_state := ⟨h.core.domain.key,
          UScalar.ofNatCore (all.length / 1024) (by rw [UScalarTy.U64_numBits_eq]; exact hch_lt),
          h.core.domain.flags, h.core.chunk_state.platform, all.drop (1024 * (all.length / 1024))⟩,
        cv_stack := ⟨h.core.cv_stack.entries, all.take (1024 * (all.length / 1024))⟩ }
    refine ⟨Slice.from [] (Nat.zero_le _), { h with core := c', stage := ⟨[]⟩ }, inp.val,
            by change (if h : _ then _ else _) = _; rw [dite_eq_left hch_lt],
            by simp [Slice.from_val], fun _ => by simp [Slice.from_val],
            ⟨⟨rfl, rfl, ?_, ?_, ?_⟩, by simp, ?_⟩, rfl, rfl, rfl, ?_⟩
    · rw [List.length_drop]; omega
    · rw [List.length_take, UScalar.ofNatCore_val_eq]; omega
    · rw [UScalar.ofNatCore_val_eq, List.length_drop]; omega
    · unfold coreBytes; rw [List.take_append_drop]; simp; exact hall_lt
    · unfold hasherBytes coreBytes; rw [List.take_append_drop]; simp [all, hasherBytes, coreBytes, List.append_assoc]
  · intro o; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _
  · intro _ inp key flags _; refine ⟨_, rfl, ?_⟩; rw [Std.Array.from_val]; exact map_byte_u8of _

end IncVerify
