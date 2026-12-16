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

## Typed scalar arithmetic and dispatch

typed scalar arithmetic helper and operation dispatch bodies, with overflow/zero divisor classification. Signed division/remainder use vstd rust_div/rust_rem; mathematical range/Lean linkage and typed guest Instr/Value/state adapters OPEN.

At dfed7674d3cfb06100383dd08489fbfee72a257e, each engine verified ten scalar functions (ADD/SUB/MUL/DIV/REM × signed/unsigned) and two typed dispatch functions; Verus also verified derived Clone. Both positive runs: 13 verified, 0 errors. All 24 semantic body mutations rejected. Run 49805674330, jobs 153449013817/153449014232/153449014231 all passed. Widening multiplication bounds discharged with checked vstd lemmas; previous failed proof log preserved. No additional application-specific axioms.

## Production execution metadata and fault adapters

At bf641bf2510ea5f3aca3f3874ebddfa1d81955d9 (run 49808479085) the reference finish/fixed_fault and optimized select_pc/advance/fixed_fault functions passed deductive contracts and five independent wrong-body mutations. Positive counts 4 and 5 including two derived Clone functions each; 5 new production bodies. Total production functions verified 29, mutations rejected 29. Total helpers reject zero fuel and step overflow; preserve intrinsic fault/halt/assertion precedence, terminal PC, and exact step/fuel update. Actual state/ordered event application and caller invariants are not proved. Strict and Lean regression passed.

## Composed scalar increment

18 scalar instruction forms across both production engines; instruction decoder, scalar typed evaluation, arithmetic, metadata and register-write decision. Parametric datatype projection, actual state and ordered event application, validation and exact-number fallbacks remain open.
Run 49811522388 at 774110f7d5816933ebd2ca134da366c8e503c5af: optimized 38 and reference 36 verified, zero errors (59 actual bodies, 14 derived Clone obligations, one bit-vector query); 59/59 body mutations rejected; strict and Lean regression green. Proof translation parameterizes actual Instr/Value declarations over opaque payloads and widens generated enum visibility only; executable source bodies unchanged. No whole-state or exact-number refinement claim. Matched Aeneas early-return blocker preserved in evidence. Remaining full instruction effects and caller invariants open.
