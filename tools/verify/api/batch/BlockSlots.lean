import Checked
import Api.Funs

/-! Zero-runtime-axiom proofs for `src/block.rs` (`blocks_per`,
    `batch_slot_bytes`, `Batch::{from_blocks, message_len, len, is_empty, blocks}`,
    `Part::from_checked_slots` `#458`, and `Prepared::part`) across both `dev`
    and `release` profiles. -/
open Aeneas Aeneas.Std Result batch_api Checked
namespace BatchVerify

theorem block_len_eq : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
theorem chunk_len_eq : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl

theorem wrapMul {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a + b = ok c ∧ Std.Usize.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapAdd a b c hv, rfl⟩, hv⟩

theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a * b = ok c ∧ Std.Usize.wrapping_mul a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val * b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapMul a b c hv, rfl⟩, hv⟩

theorem usize_max_ge_2_32 : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max]
  rcases System.Platform.numBits_eq with e | e
  · rw [UScalarTy.Usize_numBits_eq, e]
  · rw [UScalarTy.Usize_numBits_eq, e]; decide

/-- Exact whole-block count per message of `n` bytes (`max(1, ceil(n / 64))`). -/
def blocksPerNat (n : Nat) : Nat := max 1 ((n + 63) / 64)

/-- Exact byte stride per whole-block message slot (`64 * blocksPerNat n`). -/
def slotLenNat (n : Nat) : Nat := 64 * blocksPerNat n

/-- Tightly packed sub-block layout predicate (`(len = 16 ∨ len = 32) ∧ slot = len`). -/
abbrev packedProp (len slot : Nat) : Prop := (len = 16 ∨ len = 32) ∧ slot = len

theorem div_ceil_64 (x : Usize) :
    ∃ z : Usize, core.num.Usize.div_ceil x 64#usize = ok z ∧ z.val = (x.val + 63) / 64 := by
  obtain ⟨z, hz, hle, hlt⟩ := Checked.succeeds
    (core.num.Usize.div_ceil.spec_bounds x 64#usize (by decide))
  refine ⟨z, hz, ?_⟩
  change x.val ≤ z.val * 64 at hle
  change z.val * 64 < x.val + 64 at hlt
  omega

theorem ord_usize_max_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdUsize.max
  by_cases h : b.val < a.val
  · simp [h]; omega
  · simp [h]; omega

theorem expect_some {α : Type _} (x : α) (s : Str) :
    core.option.Option.expect (some x) s = ok x := rfl

theorem expect_none {α : Type _} (s : Str) :
    core.option.Option.expect (none : Option α) s = fail .panic := rfl

/-- **Theorem (`BatchVerify.blocks_per_exact`):** For every `message_len : Usize`,
    `block::blocks_per` succeeds without overflow and returns `max 1 ((len + 63) / 64)`. -/
theorem blocks_per_exact (len : Usize) :
    ∃ out : Usize, block.blocks_per len = ok out ∧ out.val = blocksPerNat len.val := by
  obtain ⟨q, hq, hqv⟩ := div_ceil_64 len
  refine ⟨core.cmp.impls.OrdUsize.max q 1#usize, ?_, ?_⟩
  · unfold block.blocks_per
    simp only [block_len_eq, hq, bind_ok]
  · rw [ord_usize_max_val, hqv]; change max ((len.val + 63) / 64) 1 = max 1 ((len.val + 63) / 64); omega

theorem checked_next_multiple_64_ok (len : Usize) (h : len.val ≤ UScalar.max .Usize - 63) :
    ∃ m : Usize, core.num.Usize.checked_next_multiple_of len 64#usize = ok (some m) ∧
      m.val = 64 * ((len.val + 63) / 64) := by
  have h64 : (64#usize : Usize).val = 64 := rfl
  have hpos := Nat.two_pow_pos UScalarTy.Usize.numBits
  have hfit : len.val + (if len.val % 64 = 0 then 0 else 64 - len.val % 64) ≤ UScalar.max .Usize := by
    split <;> omega
  refine ⟨UScalar.ofNatCore (len.val + (if len.val % 64 = 0 then 0 else 64 - len.val % 64))
      (by rw [UScalar.max] at hfit; omega), ?_, ?_⟩
  · unfold core.num.Usize.checked_next_multiple_of
    simp only [h64, show (64 : Nat) ≠ 0 by decide, ↓reduceIte, hfit, ↓reduceDIte]
  · rw [UScalar.ofNatCore_val_eq]
    split <;> omega

theorem checked_next_multiple_64_overflow (len : Usize) (h : UScalar.max .Usize - 63 < len.val) :
    core.num.Usize.checked_next_multiple_of len 64#usize = ok none := by
  have h64 : (64#usize : Usize).val = 64 := rfl
  have hmax_mod : (UScalar.max .Usize + 1) % 64 = 0 := by
    rw [UScalar.max]
    rcases System.Platform.numBits_eq with e | e <;> (rw [UScalarTy.Usize_numBits_eq, e]; decide)
  have hlb := len.hBounds
  have hle_max : len.val ≤ UScalar.max .Usize := by rw [UScalar.max]; omega
  have hrem_nz : len.val % 64 ≠ 0 := by omega
  have hnofit : ¬ (len.val + (if len.val % 64 = 0 then 0 else 64 - len.val % 64) ≤ UScalar.max .Usize) := by
    simp only [hrem_nz, ↓reduceIte]; omega
  unfold core.num.Usize.checked_next_multiple_of
  simp only [h64, show (64 : Nat) ≠ 0 by decide, ↓reduceIte, hnofit, ↓reduceDIte]

/-- **Theorem (`BatchVerify.batch_slot_bytes_exact`):** For `message_len ≤ Usize.max - 63`
    and `blocks_len` a whole multiple of `blocksPerNat message_len`,
    `block::batch_slot_bytes` returns `slotLenNat message_len`. -/
theorem batch_slot_bytes_exact (blocks_len message_len : Usize)
    (hfit : message_len.val ≤ UScalar.max .Usize - 63)
    (hdiv : blocks_len.val % blocksPerNat message_len.val = 0) :
    ∃ slot : Usize, block.batch_slot_bytes blocks_len message_len = ok slot ∧
      slot.val = slotLenNat message_len.val := by
  obtain ⟨m, hm, hmv⟩ := checked_next_multiple_64_ok message_len hfit
  have hslot_val : (core.cmp.impls.OrdUsize.max m 64#usize).val = slotLenNat message_len.val := by
    rw [ord_usize_max_val, hmv]
    unfold slotLenNat blocksPerNat
    change max (64 * ((message_len.val + 63) / 64)) 64 = 64 * max 1 ((message_len.val + 63) / 64)
    omega
  obtain ⟨per, hper, hperv⟩ := UScalar.div_spec (core.cmp.impls.OrdUsize.max m 64#usize)
    (by decide : (64#usize : Usize).val ≠ 0)
  have hper_val : per.val = blocksPerNat message_len.val := by
    rw [hperv, hslot_val]; unfold slotLenNat; change 64 * blocksPerNat message_len.val / 64 = _; omega
  have hper_pos : per.val ≠ 0 := by rw [hper_val]; unfold blocksPerNat; omega
  obtain ⟨rem, hrem, hremv⟩ := Checked.succeeds (UScalar.rem_spec (x := blocks_len) (y := per) hper_pos)
  have hrem0 : rem = 0#usize := UScalar.eq_of_val_eq (by rw [hremv, hper_val, hdiv]; rfl)
  refine ⟨core.cmp.impls.OrdUsize.max m 64#usize, ?_, hslot_val⟩
  unfold block.batch_slot_bytes
  simp only [block_len_eq, hm, bind_ok, expect_some, Std.lift, hper, hrem, hrem0, ↓reduceIte]

/-- **Theorem (`BatchVerify.batch_slot_bytes_refuses_overflow`):** When
    `message_len > Usize.max - 63`, `block::batch_slot_bytes` panics instead of
    wrapping the slot length. -/
theorem batch_slot_bytes_refuses_overflow (blocks_len message_len : Usize)
    (hover : UScalar.max .Usize - 63 < message_len.val) :
    block.batch_slot_bytes blocks_len message_len = fail .panic := by
  have hm := checked_next_multiple_64_overflow message_len hover
  unfold block.batch_slot_bytes
  simp only [block_len_eq, hm, bind_ok, expect_none, bind_fail]

/-- **Theorem (`BatchVerify.batch_slot_bytes_refuses_partial`):** When
    `blocks_len` does not hold a whole number of `blocksPerNat message_len`
    messages, `block::batch_slot_bytes` panics. -/
theorem batch_slot_bytes_refuses_partial (blocks_len message_len : Usize)
    (hfit : message_len.val ≤ UScalar.max .Usize - 63)
    (hbad : blocks_len.val % blocksPerNat message_len.val ≠ 0) :
    block.batch_slot_bytes blocks_len message_len = fail .panic := by
  obtain ⟨m, hm, hmv⟩ := checked_next_multiple_64_ok message_len hfit
  have hslot_val : (core.cmp.impls.OrdUsize.max m 64#usize).val = slotLenNat message_len.val := by
    rw [ord_usize_max_val, hmv]
    unfold slotLenNat blocksPerNat
    change max (64 * ((message_len.val + 63) / 64)) 64 = 64 * max 1 ((message_len.val + 63) / 64)
    omega
  obtain ⟨per, hper, hperv⟩ := UScalar.div_spec (core.cmp.impls.OrdUsize.max m 64#usize)
    (by decide : (64#usize : Usize).val ≠ 0)
  have hper_val : per.val = blocksPerNat message_len.val := by
    rw [hperv, hslot_val]; unfold slotLenNat; change 64 * blocksPerNat message_len.val / 64 = _; omega
  have hper_pos : per.val ≠ 0 := by rw [hper_val]; unfold blocksPerNat; omega
  obtain ⟨rem, hrem, hremv⟩ := Checked.succeeds (UScalar.rem_spec (x := blocks_len) (y := per) hper_pos)
  have hrem_ne : rem ≠ 0#usize := fun e => hbad (by rw [← hper_val, ← hremv, e]; rfl)
  unfold block.batch_slot_bytes
  simp only [block_len_eq, hm, bind_ok, expect_some, Std.lift, hper, hrem, hrem_ne, ↓reduceIte,
             batch_api.core.fmt.rt.Argument.new_display, batch_api.core.fmt.Arguments.new]

/-- **Theorem (`BatchVerify.batch_from_blocks_valid`):** When `message_len` is
    a multiple of 64 and `blocks.len` is a whole multiple of `blocksPerNat message_len`,
    `Batch::from_blocks` borrows `blocks` with zero copy. -/
theorem batch_from_blocks_valid (blocks : Slice block.Block) (message_len : Usize)
    (hmod : message_len.val % 64 = 0)
    (hdiv : blocks.val.length % blocksPerNat message_len.val = 0) :
    block.Batch.from_blocks blocks message_len = ok { blocks, message_len } := by
  have hmax_mod : (UScalar.max .Usize + 1) % 64 = 0 := by
    rw [UScalar.max]
    rcases System.Platform.numBits_eq with e | e <;> (rw [UScalarTy.Usize_numBits_eq, e]; decide)
  have hle_max : message_len.val ≤ UScalar.max .Usize := by
    have hb := message_len.hBounds; rw [UScalar.max]; omega
  have hfit : message_len.val ≤ UScalar.max .Usize - 63 := by omega
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.rem_spec (x := message_len) (y := 64#usize) (by decide))
  have hr0 : r = 0#usize := UScalar.eq_of_val_eq (by rw [hrv]; change message_len.val % 64 = 0; exact hmod)
  obtain ⟨slot, hslot, _⟩ := batch_slot_bytes_exact (Slice.len blocks) message_len hfit
    (by simpa [Slice.len_val] using hdiv)
  unfold block.Batch.from_blocks
  simp only [block_len_eq, hr, bind_ok, hr0, ↓reduceIte, hslot]

/-- **Theorem (`BatchVerify.batch_from_blocks_refuses_unaligned`):**
    `Batch::from_blocks` panics on any `message_len` not divisible by 64. -/
theorem batch_from_blocks_refuses_unaligned (blocks : Slice block.Block) (message_len : Usize)
    (hbad : message_len.val % 64 ≠ 0) :
    block.Batch.from_blocks blocks message_len = fail .panic := by
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.rem_spec (x := message_len) (y := 64#usize) (by decide))
  have hrne : r ≠ 0#usize := fun e => by
    have hv := congrArg UScalar.val e
    rw [hrv] at hv; exact hbad hv
  unfold block.Batch.from_blocks
  simp only [block_len_eq, hr, bind_ok, hrne, ↓reduceIte,
             batch_api.core.fmt.rt.Argument.new_display, batch_api.core.fmt.Arguments.new]

/-- **Theorem (`BatchVerify.batch_accessors_exact`):** `Batch::{message_len, len,
    is_empty, blocks}` return exact field/count views and never divide by zero. -/
theorem batch_accessors_exact (b : block.Batch) :
    block.Batch.impl.message_len b = ok b.message_len ∧
    block.Batch.impl.blocks b = ok b.blocks ∧
    block.Batch.is_empty b = ok (decide (b.blocks.val = [])) ∧
    ∃ n : Usize, block.Batch.len b = ok n ∧
      n.val = b.blocks.val.length / blocksPerNat b.message_len.val := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold block.Batch.is_empty core.slice.Slice.is_empty
    simp [Slice.length]
  · obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact b.message_len
    have hbp_pos : bp.val ≠ 0 := by rw [hbpv]; unfold blocksPerNat; omega
    obtain ⟨n, hn, hnv⟩ := UScalar.div_spec (Slice.len b.blocks) hbp_pos
    refine ⟨n, ?_, ?_⟩
    · unfold block.Batch.len
      simp only [hbp, bind_ok, hn]
    · rw [hnv, hbpv]; rfl

/-- **Theorem (`BatchVerify.part_from_checked_slots_valid`):** (`BLAKE3 #458`)
    For `message_len ≤ Usize.max - 63`, valid slot layout (whole-block stride or
    packed 16/32 B), and whole-slot `bytes`, `Part::from_checked_slots` succeeds
    in both `dev` and `release`. -/
theorem part_from_checked_slots_valid (bytes : Slice U8) (message_len slot : Usize)
    (hfit : message_len.val ≤ UScalar.max .Usize - 63)
    (hlayout : slot.val = slotLenNat message_len.val ∨ packedProp message_len.val slot.val)
    (hdiv : bytes.val.length % slot.val = 0) :
    block.Part.from_checked_slots bytes message_len slot = ok { bytes, message_len, slot } := by
  obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact message_len
  have hmul_le : bp.val * (64#usize : Usize).val ≤ UScalar.max .Usize := by
    rw [hbpv]; unfold blocksPerNat; have := usize_max_ge_2_32
    change max 1 ((message_len.val + 63) / 64) * 64 ≤ UScalar.max .Usize; omega
  obtain ⟨sb, hsb, hsbv⟩ := mul_usize_both bp 64#usize hmul_le
  have hsb_eq : sb.val = slotLenNat message_len.val := by
    rw [hsbv, hbpv]; unfold slotLenNat; change blocksPerNat message_len.val * 64 = 64 * _; omega
  have hcm : Usize.checked_mul bp 64#usize = some sb := by
    unfold Usize.checked_mul core.num.checked_mul_UScalar
    change Option.ofResult (bp * 64#usize) = some sb
    rw [hsb.1]; rfl
  have hslot_pos : 0 < slot.val := by
    rcases hlayout with h | ⟨h16 | h32, hs⟩
    · rw [h]; unfold slotLenNat blocksPerNat; omega
    · omega
    · omega
  have hgt0 : slot > 0#usize := (UScalar.lt_equiv ..).mpr hslot_pos
  obtain ⟨rem, hrem, hremv⟩ := Checked.succeeds
    (UScalar.rem_spec (x := Slice.len bytes) (y := slot) (by omega))
  have hrem0 : rem = 0#usize := UScalar.eq_of_val_eq (by rw [hremv]; exact hdiv)
  unfold block.Part.from_checked_slots
  simp only [hbp, bind_ok, block_len_eq, hcm, Std.lift]
  rcases hlayout with hwhole | ⟨h16 | h32, hs⟩
  · have hseq : sb = slot := UScalar.eq_of_val_eq (by rw [hwhole, hsb_eq])
    have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
        (some sb) (some slot) = ok true := by
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hseq]
    simp only [heq, bind_ok, ↓reduceIte, massert, hgt0, hrem, hrem0]
  · have hne : sb ≠ slot := fun e => by
      have hv := congrArg UScalar.val e
      rw [hs, hsb_eq, h16] at hv; unfold slotLenNat blocksPerNat at hv; omega
    have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
        (some sb) (some slot) = ok false := by
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
    have hsm : slot = message_len := UScalar.eq_of_val_eq hs
    rw [heq]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left hsm, h16]
    simp only [bind_ok, massert, hgt0, ↓reduceIte, hrem, hrem0]
  · have hne : sb ≠ slot := fun e => by
      have hv := congrArg UScalar.val e
      rw [hs, hsb_eq, h32] at hv; unfold slotLenNat blocksPerNat at hv; omega
    have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
        (some sb) (some slot) = ok false := by
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
    have hsm : slot = message_len := UScalar.eq_of_val_eq hs
    rw [heq]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left hsm, h32]
    simp only [bind_ok, massert, hgt0, ↓reduceIte, hrem, hrem0]

/-- **Theorem (`BatchVerify.part_from_checked_slots_refuses`):** (`BLAKE3 #458`)
    For `message_len ≤ Usize.max - 63`, `Part::from_checked_slots` refuses zero
    slot, invalid layout, or non-whole-slot `bytes` with `assertionFailure`. -/
theorem part_from_checked_slots_refuses (bytes : Slice U8) (message_len slot : Usize)
    (hfit : message_len.val ≤ UScalar.max .Usize - 63)
    (hbad : slot.val = 0 ∨
      (slot.val ≠ slotLenNat message_len.val ∧ ¬ packedProp message_len.val slot.val) ∨
      (0 < slot.val ∧ bytes.val.length % slot.val ≠ 0)) :
    block.Part.from_checked_slots bytes message_len slot = fail .assertionFailure := by
  obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact message_len
  have hmul_le : bp.val * (64#usize : Usize).val ≤ UScalar.max .Usize := by
    rw [hbpv]; unfold blocksPerNat; have := usize_max_ge_2_32
    change max 1 ((message_len.val + 63) / 64) * 64 ≤ UScalar.max .Usize; omega
  obtain ⟨sb, hsb, hsbv⟩ := mul_usize_both bp 64#usize hmul_le
  have hsb_eq : sb.val = slotLenNat message_len.val := by
    rw [hsbv, hbpv]; unfold slotLenNat; change blocksPerNat message_len.val * 64 = 64 * _; omega
  have hcm : Usize.checked_mul bp 64#usize = some sb := by
    unfold Usize.checked_mul core.num.checked_mul_UScalar
    change Option.ofResult (bp * 64#usize) = some sb
    rw [hsb.1]; rfl
  unfold block.Part.from_checked_slots
  simp only [hbp, bind_ok, block_len_eq, hcm, Std.lift]
  by_cases hs0 : slot.val = 0
  · have hngt : ¬ (slot > 0#usize) := by
      intro h; have := (UScalar.lt_equiv ..).mp h; change 0 < slot.val at this; omega
    have hne : sb ≠ slot := fun e => by
      have hv := congrArg UScalar.val e
      rw [hs0, hsb_eq] at hv; unfold slotLenNat blocksPerNat at hv; omega
    have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
        (some sb) (some slot) = ok false := by
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
    simp only [heq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases hsm : slot = message_len
    · have hm0 : message_len.val = 0 := by rw [← hsm, hs0]
      rw [ite_eq_left hsm, hm0]
      simp only [bind_ok, massert, hngt, ↓reduceIte, bind_fail]
    · rw [ite_eq_right hsm]
      simp only [bind_ok, massert, hngt, ↓reduceIte, bind_fail]
  · have hgt0 : slot > 0#usize := (UScalar.lt_equiv ..).mpr (by change 0 < slot.val; omega)
    by_cases hlay : slot.val = slotLenNat message_len.val ∨ packedProp message_len.val slot.val
    · have hmod_nz : bytes.val.length % slot.val ≠ 0 := by
        rcases hbad with h | ⟨h1, h2⟩ | ⟨_, h⟩
        · exact absurd h hs0
        · rcases hlay with ha | hb <;> contradiction
        · exact h
      obtain ⟨rem, hrem, hremv⟩ := Checked.succeeds
        (UScalar.rem_spec (x := Slice.len bytes) (y := slot) (by omega))
      have hrem_ne : rem ≠ 0#usize := fun e => by
        have hv := congrArg UScalar.val e
        rw [hremv] at hv; exact hmod_nz hv
      rcases hlay with hwhole | ⟨h16 | h32, hs⟩
      · have hseq : sb = slot := UScalar.eq_of_val_eq (by rw [hwhole, hsb_eq])
        have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
            (some sb) (some slot) = ok true := by
          simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hseq]
        simp only [heq, bind_ok, ↓reduceIte, massert, hgt0, hrem, hrem_ne, bind_fail]
      · have hne : sb ≠ slot := fun e => by
          have hv := congrArg UScalar.val e
          rw [hs, hsb_eq, h16] at hv; unfold slotLenNat blocksPerNat at hv; omega
        have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
            (some sb) (some slot) = ok false := by
          simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
        have hsm : slot = message_len := UScalar.eq_of_val_eq hs
        rw [heq]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hsm, h16]
        simp only [bind_ok, massert, hgt0, ↓reduceIte, hrem, hrem_ne, bind_fail]
      · have hne : sb ≠ slot := fun e => by
          have hv := congrArg UScalar.val e
          rw [hs, hsb_eq, h32] at hv; unfold slotLenNat blocksPerNat at hv; omega
        have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
            (some sb) (some slot) = ok false := by
          simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
        have hsm : slot = message_len := UScalar.eq_of_val_eq hs
        rw [heq]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left hsm, h32]
        simp only [bind_ok, massert, hgt0, ↓reduceIte, hrem, hrem_ne, bind_fail]
    · have hne : sb ≠ slot := fun e => hlay (Or.inl (by rw [← e, hsb_eq]))
      have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
          (some sb) (some slot) = ok false := by
        simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hne]
      simp only [heq, bind_ok, Bool.false_eq_true, ↓reduceIte]
      by_cases hsm : slot = message_len
      · have hnot16 : message_len.val ≠ 16 := fun h => hlay (Or.inr ⟨Or.inl h, congrArg UScalar.val hsm⟩)
        have hnot32 : message_len.val ≠ 32 := fun h => hlay (Or.inr ⟨Or.inr h, congrArg UScalar.val hsm⟩)
        rw [ite_eq_left hsm]
        split
        · exact absurd ‹_› hnot16
        · exact absurd ‹_› hnot32
        · simp only [bind_ok, massert, hgt0, ↓reduceIte, Bool.false_eq_true, bind_fail]
      · rw [ite_eq_right hsm]
        simp only [bind_ok, massert, hgt0, ↓reduceIte, Bool.false_eq_true, bind_fail]

/-- **Theorem (`BatchVerify.part_from_checked_slots_refuses_overflow`):** When
    `message_len > Usize.max - 63`, `blocks_per(message_len).checked_mul(64)`
    returns `none` and `Part::from_checked_slots` refuses every `slot` with
    `assertionFailure` in both `dev` and `release` (never wrapping). -/
theorem part_from_checked_slots_refuses_overflow (bytes : Slice U8) (message_len slot : Usize)
    (hover : UScalar.max .Usize - 63 < message_len.val) :
    block.Part.from_checked_slots bytes message_len slot = fail .assertionFailure := by
  obtain ⟨bp, hbp, hbpv⟩ := blocks_per_exact message_len
  have hmax_mod : (UScalar.max .Usize + 1) % 64 = 0 := by
    rw [UScalar.max]
    rcases System.Platform.numBits_eq with e | e <;> (rw [UScalarTy.Usize_numBits_eq, e]; decide)
  have hcm : Usize.checked_mul bp 64#usize = none := by
    have hspec := Usize.checked_mul_bv_spec bp 64#usize
    cases h : Usize.checked_mul bp 64#usize with
    | none => rfl
    | some z =>
      rw [h] at hspec
      have hz : z.val < 2 ^ UScalarTy.Usize.numBits := z.hBounds
      have hzv : z.val = bp.val * 64 := hspec.2.1
      have hbp_eq : bp.val = max 1 ((message_len.val + 63) / 64) := hbpv
      rw [UScalar.max] at hover hmax_mod
      omega
  have heq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      none (some slot) = ok false := rfl
  have hge := usize_max_ge_2_32
  have hnot16 : message_len.val ≠ 16 := by omega
  have hnot32 : message_len.val ≠ 32 := by omega
  unfold block.Part.from_checked_slots
  simp only [hbp, bind_ok, block_len_eq, hcm, Std.lift, heq, Bool.false_eq_true, ↓reduceIte,
             ite_self]
  by_cases hs0 : slot > 0#usize
  · simp only [massert, hs0, ↓reduceIte, bind_ok, bind_fail]
  · simp only [massert, hs0, ↓reduceIte, bind_fail]

/-- **Theorem (`BatchVerify.prepared_part_exact`):** For any `Prepared` batch
    with `slot > 0` and `start ≤ end_ ≤ bytes.len / slot`, `Prepared::part`
    slices `[start * slot .. end_ * slot]` without overflow or OOB access in
    both `dev` and `release`. -/
theorem prepared_part_exact {S : Type _} (inst : block.Prepared S) (self : S)
    (b : Slice U8) (msg_len slot start end_ : Usize)
    (hslot : inst.slot self = ok slot) (hbytes : inst.bytes self = ok b)
    (hml : inst.message_len self = ok msg_len)
    (hpos : 0 < slot.val) (hord : start.val ≤ end_.val)
    (hin : end_.val ≤ b.val.length / slot.val) :
    ∃ p : block.Part,
      block.Prepared.part.default inst self { start, «end» := end_ } = ok p ∧
      p.bytes.val = b.val.slice (start.val * slot.val) (end_.val * slot.val) ∧
      p.message_len = msg_len ∧ p.slot = slot := by
  have hle1 : start <= end_ := (UScalar.le_equiv ..).mpr hord
  obtain ⟨cap, hcap, hcapv⟩ := UScalar.div_spec (Slice.len b) (by omega : slot.val ≠ 0)
  have hcap_eq : cap.val = b.val.length / slot.val := hcapv
  have hle2 : end_ <= cap := (UScalar.le_equiv ..).mpr (by rw [hcap_eq]; exact hin)
  have hmul_end_le : end_.val * slot.val ≤ b.val.length := by
    have h1 := Nat.mul_le_mul_right slot.val hin
    exact le_trans h1 (Nat.div_mul_le_self b.val.length slot.val)
  have hblen_le : b.val.length ≤ UScalar.max .Usize := by
    have h := b.property; rw [UScalar.max, Usize.max, Usize.numBits] at *; exact h
  obtain ⟨i2, hi2, hi2v⟩ := mul_usize_both start slot
    (le_trans (Nat.mul_le_mul_right slot.val hord) (le_trans hmul_end_le hblen_le))
  obtain ⟨i3, hi3, hi3v⟩ := mul_usize_both end_ slot (le_trans hmul_end_le hblen_le)
  have hi23 : i2.val ≤ i3.val := by rw [hi2v, hi3v]; exact Nat.mul_le_mul_right slot.val hord
  have hi3b : i3.val ≤ b.length := by rw [hi3v]; exact hmul_end_le
  obtain ⟨s1, hs1, hs1v, _⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := i2, «end» := i3 } b (by exact hi23) (by exact hi3b))
  refine ⟨{ bytes := s1, message_len := msg_len, slot }, ?_, by rw [hs1v, hi2v, hi3v], rfl, rfl⟩
  unfold block.Prepared.part.default
  simp only [hslot, bind_ok, hle1, ↓reduceIte, hbytes, hcap, hle2, hi2, hi3,
             Slice.index_SliceIndexRangeUsizeSliceInst, hs1, hml]

/-- **Theorem (`BatchVerify.prepared_part_refuses_inverted`):** `Prepared::part`
    panics whenever `end_ < start`. -/
theorem prepared_part_refuses_inverted {S : Type _} (inst : block.Prepared S) (self : S)
    (slot start end_ : Usize) (hslot : inst.slot self = ok slot) (hbad : end_.val < start.val) :
    block.Prepared.part.default inst self { start, «end» := end_ } = fail .panic := by
  have hnle : ¬ (start <= end_) := by
    intro h; have := (UScalar.le_equiv ..).mp h; omega
  unfold block.Prepared.part.default
  simp only [hslot, bind_ok, hnle, ↓reduceIte,
             batch_api.core.fmt.rt.Argument.new_debug, batch_api.core.fmt.Arguments.new]

/-- **Theorem (`BatchVerify.prepared_part_refuses_oob`):** `Prepared::part`
    panics whenever `end_ > bytes.len / slot`. -/
theorem prepared_part_refuses_oob {S : Type _} (inst : block.Prepared S) (self : S)
    (b : Slice U8) (slot start end_ : Usize)
    (hslot : inst.slot self = ok slot) (hbytes : inst.bytes self = ok b)
    (hpos : 0 < slot.val) (hord : start.val ≤ end_.val)
    (hoob : b.val.length / slot.val < end_.val) :
    block.Prepared.part.default inst self { start, «end» := end_ } = fail .panic := by
  have hle1 : start <= end_ := (UScalar.le_equiv ..).mpr hord
  obtain ⟨cap, hcap, hcapv⟩ := UScalar.div_spec (Slice.len b) (by omega : slot.val ≠ 0)
  have hcap_eq : cap.val = b.val.length / slot.val := hcapv
  have hnle2 : ¬ (end_ <= cap) := by
    intro h; have := (UScalar.le_equiv ..).mp h; rw [hcap_eq] at this; omega
  unfold block.Prepared.part.default
  simp only [hslot, bind_ok, hle1, ↓reduceIte, hbytes, hcap, hnle2,
             batch_api.core.fmt.rt.Argument.new_debug, batch_api.core.fmt.Arguments.new]

end BatchVerify
