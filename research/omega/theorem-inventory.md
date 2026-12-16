# Theorem inventory

| Obligation | Evidence category | Status |
|---|---|---|
| checked_add_u64: all u64 operands, Some iff mathematical sum representable, returned value equals sum | Verus direct source-body proof | PROOF_PENDING |
| checked_add_i64: all i64 operands, Some iff mathematical sum representable, returned value equals sum | Verus direct source-body proof | PROOF_PENDING |
| ordered_read_substitution, load/tape/emit substitution | Existing Lean query model | MODEL_VERIFIED at prior strict source only |
| rup_implication, checked_unsat, executable_checker_unsat | Existing Lean calculus/checker | MODEL_VERIFIED at prior strict source only; Rust checker refinement open |
| all central Omega theorems | production refinement/composition | NOT_STARTED |

No new theorem is claimed verified before actual positive and mutation logs. Existing Lean proofs are not production implementation refinement.
