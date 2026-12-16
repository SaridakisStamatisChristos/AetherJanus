# Omega mechanical verification

Branch research/omega-mechanical-verification. Base bf09182437fe3226a785ecbea724be876e3f258e. This initial increment introduces two actual production optimized VM ADD helpers, keeping reference checked arithmetic independent. It submits both source bodies to Verus through deterministic contract-only insertion, with complete input domains and exact overflow/value postconditions. This is not a manually rewritten mathematical interpreter. The CI requires two positive proof results and rejection of one body mutation per helper. The proof does not yet cover the caller, reference interpreter, other instructions, or compiler.

The selected first route is direct Verus deductive verification, not Charon extraction. Upstream Verus supports only a subset of Rust; Charon/Aeneas produces LLBC/Lean and has external contracts and feature limits; Kani is bounded. These tools have not yet been compatibility-tested against the entire Janus codebase. Existing Lean proofs are preserved. See the draft TCB, ledger and checkpoint in research/omega.

Run on Linux x86_64 with the archive and Rust toolchain pinned in research/omega/toolchain.json: `python3 research/omega/verify_production.py --verus /absolute/path/to/verus --out /tmp/omega-evidence`. Run existing locked formatting, Clippy, tests, differential and certificate qualification as in the workflows. The CI is the first execution environment; no local tool execution or new proof success is claimed.

## First observed proof evidence

Run 49797511566, job 153420741185: 2 verified, 0 errors; each semantic mutation failed its postcondition (1 verified, 1 errors). Artifact 16999550656. Strict regression initially failed rustfmt module ordering; correction a294404ede8671db239ebb3ec6d67a1696f82aca. Proof credit is scoped to the exact source bodies at bacd8ced39d71005dace5920120a1c0007fe1774. No full interpreter theorem.

## Second increment

The corrected ADD-only source passed both Omega jobs in run 49797618575. The next revision routes signed and unsigned ADD/SUB through independently implemented reference and optimized helpers. Both sets are extracted verbatim and independently verified against mathematical contracts; each function is mutation-tested. Run 49798230883 passed both jobs: 4+4 positive proofs, eight rejected mutations and strict regression. Source acacbae3867a5e6bd4d44637d53d5be0455f19a3. The reference uses standard checked arithmetic; the optimized implementation retains widening/guarded subtraction.

## Typed arithmetic increment

Source dfed7674d3cfb06100383dd08489fbfee72a257e passed Omega run 49805674330: 24 production helper/dispatch proofs, 24 rejected mutations, strict workspace/differential/certificate regressions and existing Lean model/RUP proofs plus executable Rust/Lean cross-check. Widened multiplication proof failed initially and was repaired with checked ghost range lemmas without changing executable code. First-stage typed dispatch is not whole-instruction refinement. See research/omega/arithmetic-dispatch-design.md and tool-compatibility.md.

## Execution metadata increment

Five actual reference/optimized metadata and fault-adapter bodies are deductively verified; all 29 cumulative mutations rejected. Run 49808479085 passed proof, strict regression, Lean regression. Initial mutation harness fail-closed result preserved; corrected mutation only touches body, not contract. Reference LLBC downloaded and checked against artifact and internal file hashes; 205 local structured bodies and 270 opaque foreign declarations. Exact matched Aeneas experiment is diagnostic only.

## Composed scalar increment

18 scalar instruction forms across both production engines; instruction decoder, scalar typed evaluation, arithmetic, metadata and register-write decision. Parametric datatype projection, actual state and ordered event application, validation and exact-number fallbacks remain open.
Run 49811522388 at 774110f7d5816933ebd2ca134da366c8e503c5af: optimized 38 and reference 36 verified, zero errors (59 actual bodies, 14 derived Clone obligations, one bit-vector query); 59/59 body mutations rejected; strict and Lean regression green. Proof translation parameterizes actual Instr/Value declarations over opaque payloads and widens generated enum visibility only; executable source bodies unchanged. No whole-state or exact-number refinement claim. Matched Aeneas early-return blocker preserved in evidence. Remaining full instruction effects and caller invariants open.
