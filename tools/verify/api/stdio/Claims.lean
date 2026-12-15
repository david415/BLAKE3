import WrappersAndIo

/-! Top-level claims manifest for `tools/verify/api/stdio/` (25 public statements
    across unmodified `blake3-servil` `threads/src/{block,io,wrappers}.rs`, zero
    `src/` or `threads/src/` edits). -/
open StdioVerify

#print axioms StdioVerify.runtime_consistent
#print axioms StdioVerify.capped_reader_model
#print axioms StdioVerify.owned_batch_new_exact
#print axioms StdioVerify.owned_batch_new_refuses_slot_overflow
#print axioms StdioVerify.owned_batch_new_refuses_mul_overflow
#print axioms StdioVerify.owned_batch_accessors_exact
#print axioms StdioVerify.owned_batch_blocks_mut_valid
#print axioms StdioVerify.owned_batch_blocks_mut_refuses
#print axioms StdioVerify.packed_fits_exact
#print axioms StdioVerify.packed_new_exact
#print axioms StdioVerify.packed_new_refuses_overflow
#print axioms StdioVerify.output_reader_read_exact
#print axioms StdioVerify.output_reader_read_eof_zero
#print axioms StdioVerify.hasher_new_update_finalize_c2sp
#print axioms StdioVerify.hasher_finalize_xof_c2sp
#print axioms StdioVerify.hasher_write_exact
#print axioms StdioVerify.hasher_flush_noop
#print axioms StdioVerify.io_fill_exact
#print axioms StdioVerify.io_fill_refuses_lying_reader
#print axioms StdioVerify.io_stream_heap_exact
#print axioms StdioVerify.io_copy_wide_unhinted_exact
#print axioms StdioVerify.io_copy_wide_hinted_exact
#print axioms StdioVerify.io_copy_wide_c2sp_compose
#print axioms StdioVerify.hasher_update_reader_precheck
#print axioms StdioVerify.hasher_update_reader_c2sp
