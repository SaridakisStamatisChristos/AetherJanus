# AetherJanus Omega — Master Mechanical Verification Directive v1.0

User-authorized research program, 2026-12-16. This is a repository working transcription of the directive and tracks all sixty obligations. Preserve production semantics and historical evidence. No merge, license change, or release without explicit authorization.

Base bf09182437fe3226a785ecbea724be876e3f258e; strict qualification 4b71e7f947d397d7c88b28316c39dd8ad956cb1c (run 49788258386). Research branch research/omega-mechanical-verification.

Mission: machine-checked correspondence between actual production Rust and complete formal guest semantics, with explicit TCB. Abstract models, bounded checks, differential tests and manually reconstructed pseudocode are not implementation refinement. Preserve public behavior, formats, certificates and prior science. Prefer CPU-only. Investigate Lean, Charon/Aeneas, Verus and Kani; pin tools and checksums; choose coherent verification architecture.

## M1 — Verification infrastructure
- M1.1 — Audit Rust implementation and verification compatibility
- M1.2 — Define trusted computing base, assumptions and boundaries
- M1.3 — Reproducible Charon/Aeneas/Lean or equivalent extraction
- M1.4 — Verify representative production arithmetic end to end
- M1.5 — Versioned verification CI, proof manifests and coverage

## M2 — Complete formal guest semantics
- M2.1 — Complete typed value system
- M2.2 — Registers, heap, tape, output and execution state
- M2.3 — Every guest instruction
- M2.4 — Faults, fuel, resource limits and atomicity
- M2.5 — Determinism, type preservation and progress-or-fault

## M3 — Fixed-width arithmetic verification
- M3.1 — Boolean operations and typed comparisons
- M3.2 — Signed and unsigned addition and subtraction
- M3.3 — Multiplication, division and remainder
- M3.4 — Shifts, bitwise operations and overflow handling
- M3.5 — Full fixed-width production/semantics correspondence

## M4 — Exact arithmetic verification
- M4.1 — Arbitrary-precision integer representation
- M4.2 — Integer arithmetic and resource bounds
- M4.3 — Rational normalization, GCD and canonical representation
- M4.4 — Rational arithmetic, comparisons and independent paths
- M4.5 — Third-party exact arithmetic verified replacements or justified contracts

## M5 — Reference interpreter refinement
- M5.1 — Extract or directly verify reference dispatch
- M5.2 — Register and control-flow refinement
- M5.3 — Memory, tape and output refinement
- M5.4 — Fault atomicity, fuel accounting and host limits
- M5.5 — Complete reference-interpreter refinement theorem

## M6 — Persistent storage verification
- M6.1 — Trie structure and representation invariants
- M6.2 — Lookup, insertion, deletion and path copying
- M6.3 — Immutable sharing, sparse defaults and accounting
- M6.4 — State patches and materialization correspondence
- M6.5 — Observational equivalence with reference snapshots

## M7 — History and counterfactual verification
- M7.1 — History nodes and parent relationships
- M7.2 — Atomic interventions and typed edits
- M7.3 — Fork isolation, seek, undo and replay
- M7.4 — Reachability, garbage collection and collision handling
- M7.5 — History integrity and counterfactual branch correctness

## M8 — Optimized VM and VFR refinement
- M8.1 — Production ordered-read and write-effect tracking
- M8.2 — Complete footprint construction
- M8.3 — Reuse admissibility, dynamic addresses and resource guards
- M8.4 — Segment expansion, relative patches and cache policies
- M8.5 — Optimized execution equivalence

## M9 — Inverse search verification
- M9.1 — Finite domains, cost and canonical rank
- M9.2 — Mixed-radix enumeration and candidate reconstruction
- M9.3 — Branch-and-bound pruning and optimality
- M9.4 — Parallel partitioning, cancellation and deterministic reduction
- M9.5 — Soundness and completeness under explicit assumptions

## M10 — Symbolic compiler and proof verification
- M10.1 — Boolean and fixed-width circuit semantics
- M10.2 — Tseitin CNF, gate sharing and finite-support synthesis
- M10.3 — Bounded symbolic transition equivalence for every supported instruction
- M10.4 — Rust RUP checker correspondence with formal calculus
- M10.5 — Full infeasibility and optimality certificate soundness; investigate exact-number symbolic proofs

## M11 — Canonical formats and archive verification
- M11.1 — Typed canonical program and value encodings
- M11.2 — State, event and history serialization
- M11.3 — Parser safety, canonical decoding and hostile-input rejection
- M11.4 — Archive reconstruction, integrity and certificate binding
- M11.5 — Round-trip correctness and accepted-certificate semantic integrity

## M12 — Whole-system theorem composition
- M12.1 — Compose reference, storage and history
- M12.2 — Compose optimized execution and counterfactual correctness
- M12.3 — Compose symbolic compilation, search and certificate soundness
- M12.4 — Independent adversarial qualification and TCB audit
- M12.5 — End-to-end correctness theorem and reproducible verified candidate

## Required central theorems
Reference transitions including faults and limits; optimized/reference observational equivalence; counterfactual reuse soundness; persistent materialization correctness; CNF satisfiability iff feasible goal assignment; accepted infeasibility implies no feasible assignment; accepted optimality implies feasible witness and no better canonical key; whole-system theorem composition over explicit production boundary.

## Integrity and acceptance
No admitted obligations, unproved application axioms, unjustified external contracts, vacuous preconditions, circular assumptions, semantic weakening, disabled tests or relaxed CI. Generated code must derive from actual production code; verified replacements must execute in production. Audit non-vacuity, assumptions, boundary cases, mutation rejection and semantic discrepancies. Preserve logs, source revision, extraction/proof manifests, tool pins, theorem inventory, verification coverage and counterexamples. Retain macOS qualification without claiming unexecuted tests or blocking research. Use ledger statuses NOT_STARTED, IMPLEMENTED, PROOF_PENDING, BOUNDED_VERIFIED, MODEL_VERIFIED, IMPLEMENTATION_VERIFIED, QUALIFIED, BLOCKED; implementation verification requires machine evidence. Resume first unresolved obligation after reconciling actual branch. Final qualification requires complete declared boundary, machine-checked production refinement, all central theorems, no admitted obligations, explicit residual trust, regression and independent adversarial qualification.
