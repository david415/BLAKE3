import RootAndApi

/-! Top-level claims manifest for `tools/verify/api/tree/` (29 public statements
    across 15 unmodified `blake3-servil-core` `TreeHasher` & `convenience::hash_xof`
    roots, zero `src/` edits). -/
open TreeVerify

#print axioms TreeVerify.runtime_consistent
#print axioms TreeVerify.left_len_c2sp
#print axioms TreeVerify.left_len_bounds
#print axioms TreeVerify.left_len_refuses
#print axioms TreeVerify.last_max_zero
#print axioms TreeVerify.last_max_pos
#print axioms TreeVerify.last_max_refuses
#print axioms TreeVerify.tree_hasher_new_c2sp
#print axioms TreeVerify.tree_hasher_on_this_core_exact
#print axioms TreeVerify.tree_hasher_platform_dispatch
#print axioms TreeVerify.tree_hasher_turn_threshold
#print axioms TreeVerify.tree_hasher_hash_c2sp
#print axioms TreeVerify.subtree_cv_c2sp
#print axioms TreeVerify.subtree_cv_refuses_bad_len
#print axioms TreeVerify.subtree_cv_under_pins_core
#print axioms TreeVerify.subtree_cv_under_c2sp
#print axioms TreeVerify.subtree_halves_c2sp
#print axioms TreeVerify.subtree_halves_refuses_level_zero
#print axioms TreeVerify.last_cv_c2sp
#print axioms TreeVerify.last_cv_refuses_empty
#print axioms TreeVerify.last_cv_refuses_oversized
#print axioms TreeVerify.root_children_valid
#print axioms TreeVerify.root_children_refuses_unset
#print axioms TreeVerify.root_children_refuses_nonzero_index
#print axioms TreeVerify.root_children_refuses_chunk_mismatch
#print axioms TreeVerify.root_children_refuses_len_mismatch
#print axioms TreeVerify.root_hash_c2sp
#print axioms TreeVerify.root_hash_refuses_truncation
#print axioms TreeVerify.hash_xof_c2sp
