# Verification coverage

1/60 IMPLEMENTATION_VERIFIED (M1.4 representative arithmetic boundary); 4 IMPLEMENTED, 2 PROOF_PENDING (M3.2/M3.3), 53 NOT_STARTED; 0/60 QUALIFIED. Current actual proof coverage: 24 production scalar/typed dispatch functions, 24/24 semantic mutations rejected, plus two derived Clone obligations not counted as production functions. Full source/obligation denominator remains open. Actual Instr/Value wrappers and state/event transition not proved. Current Verus, strict regression and Lean regression passed at dfed7674d3cfb06100383dd08489fbfee72a257e. Prior source acacbae3867a5e6bd4d44637d53d5be0455f19a3 all nine workflows succeeded (including macOS/Windows/ARM where configured). Current platform matrices may remain queued; do not credit without actual results.

Charon actual-crate extraction diagnostic: Actual crate extraction (janus-vm): in_progress; Actual crate extraction (janus-ref): success. This does not change deductive proof count.
