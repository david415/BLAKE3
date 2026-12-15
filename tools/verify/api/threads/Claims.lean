import Lanes
import Wire
import Fold

/-! Top-level claims manifest for `tools/verify/api/threads/` (20 public statements
    across 18 unmodified `blake3-servil` (`threads/`) roots, zero `src/` edits). -/
open ThreadsVerify

#print axioms ThreadsVerify.runtime_consistent
#print axioms ThreadsVerify.mode_parts_whole_roundtrip
#print axioms ThreadsVerify.mode_whole_missing_key_refused
#print axioms ThreadsVerify.next_piece_len_exact
#print axioms ThreadsVerify.next_piece_len_zero_threads_refused
#print axioms ThreadsVerify.index_ring_is_empty_exact
#print axioms ThreadsVerify.index_ring_front_exact
#print axioms ThreadsVerify.index_ring_push_back_exact
#print axioms ThreadsVerify.index_ring_push_back_full_refused
#print axioms ThreadsVerify.index_ring_pop_front_exact
#print axioms ThreadsVerify.index_ring_fifo_roundtrip
#print axioms ThreadsVerify.room_refword_disjoint
#print axioms ThreadsVerify.action_exec_roundtrip
#print axioms ThreadsVerify.slot_tier_exact
#print axioms ThreadsVerify.park_split_exact
#print axioms ThreadsVerify.output_reader_from_core_exact
#print axioms ThreadsVerify.output_reader_position_remaining_exact
#print axioms ThreadsVerify.output_reader_set_position_exact
#print axioms ThreadsVerify.output_reader_fill_c2sp
#print axioms ThreadsVerify.merge_pieces_noop
#print axioms ThreadsVerify.merge_pieces_exact
#print axioms ThreadsVerify.push_piece_exact
#print axioms ThreadsVerify.finish_pieces_c2sp
#print axioms ThreadsVerify.finish_pieces_empty_refused
#print axioms ThreadsVerify.fold_multi_cvs_c2sp
#print axioms ThreadsVerify.fold_multi_cvs_empty_refused
