# Omega Core — three batches maximum

The original 60-obligation Omega directive is preserved; extended/absolute assurance is deferred, not discarded. The following three research batches are the only active Core milestones. A CI repair remains within its batch. All gates remain fail-closed. No time or theorem-count guarantee is implied.

## Batch 1 — Dependency, effects and persistent-state refinement
Target obligations T01–T12: first external read, footprint monotonicity/completeness, recorded value correctness, arbitrary read substitution, ordered write fold, map overlay, frame, output composition, trie lookup, trie insertion/deletion, snapshot isolation, patch/materialization correspondence. 
Status: CONSOLIDATED_CANDIDATE. The mathematical trace/map group passed at 9e583470 (17/17 obligations). Actual BTreeMap recorder and persistent Arc trie structural contracts are submitted in independent proof groups. First candidate failed loop invariants and spec type checks; repaired candidate adds three exact recorder-to-trace bridge theorems. Recorder body and recorder-to-trace bridge passed at 3d45d492 (6 obligations each and recorder mutation rejected); aggregate remains red only at trie suffix bridge. Root publication and actual dense/sparse materialization traversals now submitted. Latest qualification accepted nine trie obligations and failed two zero-shift bridges, repaired with explicit bitvector checks. Caller key/clone laws, whole stream/patch/materialization correspondence remain open. Cancelled macOS jobs are not a Core research blocker by explicit user direction; platform qualification is not claimed.

## Batch 2 — History and counterfactual correctness
Status: CONSOLIDATED_CANDIDATE. Actual register/heap/output delta folds, register diff, branch fork/prefix, arena and persistent publication submitted. Full delta construction, reconstruction, digest and intervention correspondence remain open.
T13–T21: delta creation, forward delta, reverse delta, undo/redo inverse, checkpoint reconstruction, parent/ancestry invariant, branch isolation, typed intervention atomicity, scheduled boundary correctness. Depends on Batch 1 state relation; can develop independently where premises are explicit.

## Batch 3 — Replay composition and assurance
Status: CONSOLIDATED_CANDIDATE. Actual expansion loop, conservative resource admission and mathematical composition submitted. Concrete transition/caller contracts and optimized/reference simulation remain open.
T22–T30: admissibility, resource preservation including intermediate steps, relative metadata induction, deterministic trace correspondence, optimized/reference simulation within supported domain, expand correctness, final patch equivalence, counterfactual replay theorem, adversarial qualification and TCB closure. Explicit unsupported domains and all residual assumptions required. No claim of unconditional whole-system proof unless established.

## Acceptance
Each milestone requires actual production body correspondence and verified contracts where applicable, plus checked deductive composition; no substitution of bounded testing for proofs. An explicitly conditional theorem must state its remaining premises. Preserve baseline evidence and run strict Rust, Lean and all proof/mutation gates. Main is not modified.
