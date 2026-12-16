# Omega Core — replay-first research priority

The original master directive and all 60 obligations remain preserved. The active milestone is a replay engine theorem, not verification of every general-purpose arithmetic dependency before replay research.

## Target
For the same owned machine context and a well-formed alternate root, an admissible recorded segment applied by final patch or expanded by templates must agree with fresh execution on final state, ordered observable events, output, faults, fuel and steps. Interventions must not be crossed, and rejected operations must leave existing roots and history unchanged.

## Dependencies and sequence
1. Actual eligibility and relative metadata: owner/entry/status, distance, fuel, output, resource accounting (candidate four production bodies; existing baseline 80).
2. Actual record footprint and ordered effects: read-before-first-write dependency completeness, last-write and output concatenation; distinguish exact equality and dynamic resource assumptions.
3. Actual persistent patch and composition: sparse defaults, path-copy isolation, materialization, intermediate resource checks.
4. Actual history: delta forward/reverse, parent relation, fork isolation, intervention atomicity, seek/replay.
5. Compose reference, optimized and fresh/reused execution; include counterfactual edit boundaries and explicit supported semantic domain.

Exact-number operation correctness, symbolic/inverse search and serialization retain their original obligations but are deferred as independent extended/absolute assurance. Conditional theorems must list every premise and cannot be described as unrestricted implementation correctness. No unchecked assumptions or weakened mutation/strict regression gates. Qualification is batched and evidence-based.

## Current exclusions
The guard contracts take owner equality and root metadata as inputs; they do not prove Arc identity or caller representation. Payload guards take supplied logical sizes and equality; their providers and all map/snapshot adapters remain unverified. Relative metadata arithmetic is not the entire replay theorem. Rust comparison against individual advances is a regression, not deductive composition.

## Dependency increment
The entry-dependency predicate is wired into the production recorder. Its contract and two conditional local lemmas are submitted: matching entry observations or shared preceding writes imply equal local reads, and a newest write supersedes prior writes. The full ordered-event fold and map-adapter correspondence are still open. The additional map membership lookup is a design trade-off pending performance regression.

## History and persistent patch increment
85 bodies qualified at 2691a12316248ab51c98df8e88a1118c99de204a. Six new executable functions are submitted. History uses actual directional delta selection, guarded register replacement, output prefix truncation and five-field metadata mutation. The storage patch uses checked resource replacement and output bounds. These strengthen the real production paths, including failure without publishing a detached root. Full forward/reverse delta correctness still requires clone/equality, heap map and output append semantics, source/target digest integrity and caller refinement. The storage arithmetic is not a proof of Arc sharing. Checked storage accounting now returns Limit on inconsistent or overflowing logical size rather than relying on unchecked arithmetic. The history guard takes the actual caller equality result, not a proved equality adapter.

## Ordered replay composition
Qualified baseline 91 bodies at 5229d5d23e899e3eb5039a448b84d568b3713c05. New production record capacity decision preserves existing behavior. Three submitted deductive lemmas establish pointwise equivalence of sequential writes and last-write overlay, prefix read agreement conditioned on entry equality or a shared earlier write, and output concatenation/prefix reversal. The two recursive specifications must pass termination checks. These are mathematical composition lemmas, not yet implementation refinement of BTreeMap insertion, actual event traversal or persistent trie patch. The existing matching/error precedence is unchanged. No claim that replay equivalence is complete.

## Three-batch research consolidation
The remaining core program is grouped into exactly three milestones (see REPLAY_BATCHES.md); repairs are part of the same milestone, not new batches. Batch 1 starts with arbitrary-length trace substitution and pointwise last-write overlay theorems. New mathematical proof group is independent of the production mutation runs to avoid recompiling the recursive model for each unrelated mutation. All prior positive and adversarial gates remain mandatory. Model lemmas are not production proof credit. Concrete BTreeMap and Arc trie adapters, and opcode determinism remain open.

## Batch 1 — actual collection refinement
Verified baseline 92 bodies and 92 mutation rejections, plus 17 mathematical composition obligations at 9e58347026c190f71e20b92704d9b6634c28db2b. The production recorder now folds actual template reads/writes through a generic BTreeMap function; loop contracts relate its actual mutable map views to recursive folds. Key ordering, borrowing, clone equality and well-formedness are explicit premises; their concrete Location/Value instantiations and full stream linkage remain open. The actual persistent trie now borrows leaf values on lookup and recursively returns a detached path and allocation count, cloning only the untouched Arc sibling. Submitted contracts assert lookup semantics, structural validity, pointwise update/deletion and bounded allocation; full state patch/materialization and physical allocation identity are not established by these contracts. Added retained-root and full-width-key regressions and recorder fold regression. The pinned vstd BTreeMap and Arc contracts are used, not new application axioms. All new obligations await CI; no new proof credit. Original APIs and path-copy representation retained; recursive lookup and fewer sibling Arc clones may change constant-factor performance, which remains to be measured.

## Batch 1 repair and recorder bridge
Run 49832272377: prior proof groups passed; new recorder loop invariants failed, trie specification needed explicit u32 casts, strict Rust stopped at manual Option::map lint. Corrected actual Arc clone expression, named value clones, added explicit induction/clone/map assertions, typed ghost depth increments and base-case witness. Added three independent checked bridge theorems relating the actual recorder's contract folds to the exact replay_summary recurrence (reads followed by writes); no production-body credit for these. All new obligations await qualification. Concrete Location/Value laws and materialization/patch linkage are not closed by this candidate.

At 38a1ed28 (run 49832986999), recorder and recorder bridge each returned 6 verified, 0 errors. Recorder count gate incorrectly expected 4, preventing its mutation check; revised to six (body plus five auxiliary obligations). Corrected malformed trie bitvector cast. All earlier proof groups passed; strict and Lean passed. Kernel/archive/native macOS jobs cancelled, remaining platform jobs passed. Batch 1 remains open pending structural proof and caller/materialization correspondence.
