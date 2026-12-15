import CtDesc
import DomainMode
import TreeAlgebra

/-! Top-level claims manifest for `tools/verify/api/extra/` (27 public statements
    across 22 unmodified `blake3-servil-core` roots, zero `src/` edits). -/
open ExtraVerify

#print axioms ExtraVerify.runtime_consistent
#print axioms ExtraVerify.eq_slice_32_wrong_len
#print axioms ExtraVerify.eq_slice_32_exact
#print axioms ExtraVerify.context_key_roundtrip
#print axioms ExtraVerify.hash_as_slice_exact
#print axioms ExtraVerify.hex_hash_as_bytes_exact
#print axioms ExtraVerify.input_new_zero_pad
#print axioms ExtraVerify.context_key_c2sp
#print axioms ExtraVerify.domain_plain_c2sp
#print axioms ExtraVerify.domain_from_mode_plain
#print axioms ExtraVerify.domain_from_mode_keyed
#print axioms ExtraVerify.domain_from_mode_derive_key
#print axioms ExtraVerify.domain_from_mode_derive_key_with
#print axioms ExtraVerify.tree_hasher_of_domain_exact
#print axioms ExtraVerify.level_of_exact
#print axioms ExtraVerify.level_of_refuses
#print axioms ExtraVerify.place_exact
#print axioms ExtraVerify.place_invalid
#print axioms ExtraVerify.subtree_place_exact
#print axioms ExtraVerify.subtree_place_refuses_bad_len
#print axioms ExtraVerify.half_places_exact
#print axioms ExtraVerify.cv_accessors_exact
#print axioms ExtraVerify.last_cv_accessors_exact
#print axioms ExtraVerify.halves_bytes_exact
#print axioms ExtraVerify.halves_bytes_refuses
#print axioms ExtraVerify.last_parent_cv_c2sp
#print axioms ExtraVerify.last_parent_cv_refuses_non_siblings
