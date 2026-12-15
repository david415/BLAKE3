import Contract
import HashApi
import State
import StackFill

#print axioms HasherVerify.runtime_consistent
#print axioms HasherVerify.hash_bytes_roundtrip
#print axioms HasherVerify.hash_from_slice_ok
#print axioms HasherVerify.hash_from_slice_err
#print axioms HasherVerify.convenience_hash_c2sp
#print axioms HasherVerify.hint_code_from_hint_exact
#print axioms HasherVerify.hasher_state_decode_encode
#print axioms HasherVerify.hasher_state_from_hint_ready
#print axioms HasherVerify.check_input_room_ok
#print axioms HasherVerify.check_input_room_overflow
#print axioms HasherVerify.mark_finishing_exact
#print axioms HasherVerify.clear_finishing_exact
#print axioms HasherVerify.domain_is_plain_exact
#print axioms HasherVerify.hasher_core_count_exact
#print axioms HasherVerify.hasher_count_exact
#print axioms HasherVerify.is_plain_single_chunk_staged_exact
#print axioms HasherVerify.hasher_ones_exact
#print axioms HasherVerify.hasher_push_exact
#print axioms HasherVerify.hasher_fill_empty_noop
#print axioms HasherVerify.hasher_fill_partial_no_rollover
#print axioms HasherVerify.hasher_fill_rollover_exact
