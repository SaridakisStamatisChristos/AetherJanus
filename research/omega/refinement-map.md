# Initial refinement map

| Production location | Boundary | Status |
|---|---|---|
| janus-ir src/lib.rs, assembly.rs, decode.rs | validation, typed IR, encoding | Open |
| janus-ref src/lib.rs | checked operations, reference transition and resource guards | Open |
| janus-exact src/lib.rs | BigInt, rational, work/bit limits | Open |
| janus-store src/lib.rs | Arc persistent trie and materialization | Open |
| janus-history src/lib.rs, persistent.rs, persistent/archive.rs | ancestry, edits, archives | Open |
| janus-vm src/lib.rs, fixed_width.rs | independent VM, signed/unsigned ADD helper bodies | Proof submitted; callsite refinement open |
| janus-vm src/reuse.rs, causality.rs | VFR and dependence | Open |
| janus-vm src/inverse.rs, search.rs, certificates.rs, symbolic.rs | enumeration, search, SMT and certificates | Open |
| janus-cert src/lib.rs, symbolic_proof.rs, symbolic_proof/bitvector.rs | independent verification, CNF and RUP | Open |
| janus-cli, native Python and Python adapter | host/serialization boundary | Open |

Initial inventory is not a full per-function audit. Existing historical formal models remain untouched.

Structural inventory fetched from all 23 production/native Rust source files at the baseline. Observed boundaries: Arc/BTreeMap/BTreeSet storage and aliasing, exact num_bigint/num_integer contracts, AtomicBool/thread parallel cancellation, serde/sha2 canonical encoding, RUP i32 literals and budget accounting, symbolic circuit sharing, native PyO3/CLI I/O. Per-function semantic/feature compatibility audit remains open.

Both actual fixed_width.rs files now contain machine-verified typed arithmetic dispatch and signed/unsigned ADD/SUB/MUL/DIV/REM. Reference uses checked primitives; optimized uses independent operators. Actual janus-ref Instr mapping and both Value/Fault adapters are not deductively verified. The extraction probe targets the whole actual janus-ref and janus-vm library crates, not only isolated scalar snippets; any unsupported constructs/opaque definitions remain recorded.

Reference finish/fixed_fault and optimized select_pc/advance/fixed_fault modules now verified at bf641bf2510ea5f3aca3f3874ebddfa1d81955d9. The ref step and optimized evaluate/apply invoke them; call tokens checked but invocation invariants, stored metadata and event correspondence remain unproved. Charon structured body evidence for reference fixed_op and arithmetic observed on previous source. No Aeneas theorem or instruction selection refinement yet.

## Composed scalar increment

18 scalar instruction forms across both production engines; instruction decoder, scalar typed evaluation, arithmetic, metadata and register-write decision. Parametric datatype projection, actual state and ordered event application, validation and exact-number fallbacks remain open.
Run 49811522388 at 774110f7d5816933ebd2ca134da366c8e503c5af: optimized 38 and reference 36 verified, zero errors (59 actual bodies, 14 derived Clone obligations, one bit-vector query); 59/59 body mutations rejected; strict and Lean regression green. Proof translation parameterizes actual Instr/Value declarations over opaque payloads and widens generated enum visibility only; executable source bodies unchanged. No whole-state or exact-number refinement claim. Matched Aeneas early-return blocker preserved in evidence. Remaining full instruction effects and caller invariants open.
