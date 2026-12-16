# Theorem inventory

| Obligation | Evidence category | Status |
|---|---|---|
| checked_add_u64: all u64 operands, Some iff mathematical sum representable, returned value equals sum | Verus direct source-body proof | IMPLEMENTATION_VERIFIED at bacd8ced |
| checked_add_i64: all i64 operands, Some iff mathematical sum representable, returned value equals sum | Verus direct source-body proof | IMPLEMENTATION_VERIFIED at bacd8ced |
| ordered_read_substitution, load/tape/emit substitution | Existing Lean query model | MODEL_VERIFIED at prior strict source only |
| rup_implication, checked_unsat, executable_checker_unsat | Existing Lean calculus/checker | MODEL_VERIFIED at prior strict source only; Rust checker refinement open |
| all central Omega theorems | production refinement/composition | NOT_STARTED |

Actual logs from job 153420741185 show 2 verified, 0 errors and both deliberate mutations rejected by postcondition failures. Existing Lean proofs are not production implementation refinement.

## Expanded proof submission

Four optimized and four reference production helpers (signed/unsigned ADD and SUB) submitted with identical mathematical result/overflow contracts, no preconditions. Run 49798230883, job 153423246210: 4+4 verified, zero errors; all eight mutated bodies rejected by postcondition. Strict regression job 153423246770 succeeded. Source acacbae3867a5e6bd4d44637d53d5be0455f19a3. Reference primitive checked-operation contracts are residual vstd trust.
