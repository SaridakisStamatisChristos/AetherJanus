# Open obligations

1. First pinned Verus run succeeded for both source bodies and rejected both mutations. Corrected run 49797618575 and expanded run 49798230883 both passed proof and strict regression; raw first-run rustfmt failure and repair evidence preserved.
2. Full repository source/test/workflow audit; complete source-level refinement map and TCB. Investigate Charon/Aeneas compatibility, including external dependencies, and decide if a checked bridge to Lean is feasible. Kani remains supplementary bounded counterexample discovery.
3. Prove real dispatch link, reference arithmetic and all other fixed-width operations. Then formalize complete guest semantics, exact arithmetic and remaining campaigns. Preserve scientific evidence and full platform qualification.
4. Independent qualification and whole-system proof composition remain open. No official release.

Expanded ADD/SUB scalar proofs and mutation qualification passed on acacbae3867a5e6bd4d44637d53d5be0455f19a3. M3.2 remains incomplete until application dispatch correspondence, not merely leaf results, is verified.

Typed scalar dispatch and all ADD/SUB/MUL/DIV/REM contracts now passed. Remaining: actual guest Instr selection, Value/error adapter and effect application; all non-arithmetic instructions; unbounded signed quotient/remainder range facts and checked Lean linkage. Charon diagnostic extraction submitted, not yet credited. Aeneas exact pin is different from available Charon nightly; no mismatched translation allowed.

Latest observed Charon probe: Actual crate extraction (janus-vm): in_progress; Actual crate extraction (janus-ref): success. Inspect LLBC body inventory, external declaration models, Miri sysroot and exact matching upstream versions before any Aeneas proof claim.

Metadata and arithmetic fault adapter proof passed (29 total functions; run 49808479085). Actual instruction selection, Value wrapping/unwrapping and result application into state/events remain open. Matched Aeneas translation experiment explicitly uses required Charon source commit and Miri, not the mismatched prebuilt nightly. Generated Lean source alone is not proof; inspect errors, placeholders, and external contracts.

## Composed scalar increment

18 scalar instruction forms across both production engines; instruction decoder, scalar typed evaluation, arithmetic, metadata and register-write decision. Parametric datatype projection, actual state and ordered event application, validation and exact-number fallbacks remain open.
Run 49811522388 at 774110f7d5816933ebd2ca134da366c8e503c5af: optimized 38 and reference 36 verified, zero errors (59 actual bodies, 14 derived Clone obligations, one bit-vector query); 59/59 body mutations rejected; strict and Lean regression green. Proof translation parameterizes actual Instr/Value declarations over opaque payloads and widens generated enum visibility only; executable source bodies unchanged. No whole-state or exact-number refinement claim. Matched Aeneas early-return blocker preserved in evidence. Remaining full instruction effects and caller invariants open.
