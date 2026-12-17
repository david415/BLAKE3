import ManySlots

/-! Top-level claims manifest for `tools/verify/api/batch/` (27 zero-runtime-axiom
    statements across 15 unmodified `blake3-servil-core` `block.rs` & `many.rs`
    roots, zero `src/` edits). -/
open BatchVerify

#print axioms BatchVerify.blocks_per_exact
#print axioms BatchVerify.batch_slot_bytes_exact
#print axioms BatchVerify.batch_slot_bytes_refuses_overflow
#print axioms BatchVerify.batch_slot_bytes_refuses_partial
#print axioms BatchVerify.batch_from_blocks_valid
#print axioms BatchVerify.batch_from_blocks_refuses_unaligned
#print axioms BatchVerify.batch_accessors_exact
#print axioms BatchVerify.part_from_checked_slots_valid
#print axioms BatchVerify.part_from_checked_slots_refuses
#print axioms BatchVerify.part_from_checked_slots_refuses_overflow
#print axioms BatchVerify.prepared_part_exact
#print axioms BatchVerify.prepared_part_refuses_inverted
#print axioms BatchVerify.prepared_part_refuses_oob
#print axioms BatchVerify.slot_len_exact
#print axioms BatchVerify.slot_len_refuses_overflow
#print axioms BatchVerify.packed_exact
#print axioms BatchVerify.assert_slots_valid
#print axioms BatchVerify.assert_slots_refuses_bad_slot
#print axioms BatchVerify.assert_slots_refuses_wrong_len
#print axioms BatchVerify.chunked_exact
#print axioms BatchVerify.sme2_chunked_min_exact
#print axioms BatchVerify.sme2_sized_zero_false
#print axioms BatchVerify.sme2_sized_packed
#print axioms BatchVerify.sme2_sized_one_block
#print axioms BatchVerify.sme2_sized_single_chunk
#print axioms BatchVerify.sme2_sized_chunked
#print axioms BatchVerify.sme2_sized_long
