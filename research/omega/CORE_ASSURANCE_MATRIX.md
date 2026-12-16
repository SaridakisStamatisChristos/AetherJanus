# Core assurance matrix — consolidated candidate

Status is submission, not qualification. Actual production function contracts use pinned vstd collection semantics and explicit equality/clone/ordering premises. No new trusted application functions are added. Main remains untouched.

| Target | Submitted evidence | Remaining obligation |
|---|---|---|
| T01–T08 | Recorder loop, trace summary, substitution, map frame and output composition | Concrete Location/Value laws; whole Vm::record induction |
| T09–T11 | Arc lookup, detached change, root publication, update/no-op | Mutation qualification, actual caller invariant, snapshot traversal-to-lookup equivalence |
| T12 | Dense/sparse materialization, checked cell mutation | Full PersistentState::patch/materialize relation including metadata, defaults and accounting |
| T13–T16 | Register difference, register/heap/output application loops, directional metadata, local inverse lemmas | Complete sparse delta construction, unique-key/diff composition, digest assumptions |
| T17–T19 | Monotone indexed parent check, branch prefix/fork, publication, retained-node and parent-chain lemmas | Whole reconstruction, actual persistent ancestry/GC and object identity |
| T20–T21 | Existing intervention validation, conditional boundary lemma | Concrete validation/commit and schedule loop refinement |
| T22–T24 | Existing replay guards and metadata, actual conservative budget guard, resource/relative arithmetic induction | Exact slow-path size adapter and status/caller invariant |
| T25–T26 | Conditional deterministic transition congruence | Actual complete opcode/engine simulation, including exact fallback |
| T27–T29 | Actual expansion loop with transition premise, mathematical last-write and trace theorem | Discharge real Vm::apply premise, final patch and reference correspondence |
| T30 | Independent source-extraction, regression, positive and mutation qualification groups | Evidence reconciliation, full TCB audit; no unconditional claim |

The previously green aggregate was 92 production bodies. At 4837e42 the new trie, recorder and traversal positive groups passed; trie mutation anchor drift prevented aggregate qualification. This candidate adds 2 storage, 8 history and 2 replay production targets (111 submitted in total). All new proof groups and mutations require combined qualification. Repairs belong to these same three batches.

At 7809dff, the entire trie structural group (18 obligations) and materialization group (6 obligations) passed with their mutations, as did recorder and bridge, previous composition and scalar proof groups. Seven new groups failed parsing or trigger selection before qualification. All observed blockers are repaired in the next candidate: one combined module broadcast group, an erased Ghost wrapper on the transition parameter, explicit induction quantifier triggers, and rustfmt corrections with updated exact caller anchors. No proof contract, source inventory, or mutation gate was removed. Further proof failures may be exposed by the repaired run.

Final consolidation started: 9b105386 passed 33 Core composition obligations and all but three mechanical groups. The next candidate retains immutable entry-state identities in loop invariants and submits arbitrary-length forward/reverse register-difference correspondence. A narrowly scoped Clippy allowance preserves the explicit error arm needed for proof instrumentation. Remaining concrete patch/materialization, caller and engine correspondence are not closed.

At ee99f3f, Omega run 49888547999 qualified 111 production bodies, 111 semantic mutations and 35 composition obligations. Final bridge candidate adds an ordered transition refinement theorem using the exact expansion specification, and a production diagnostic audit comparing every expanded event and snapshot against both fresh VM and independent reference execution, including final patch and entry isolation. The local transition premise is not yet mechanically discharged for concrete opcodes; diagnostic execution is not a universal proof. No claim of unconditional closure.

Next consolidated candidate replaces the invalid two-variable trigger with a single prefix-index predicate, adds extensional final-map and sparse-default correspondence, and runs the concrete audit in unit tests over the opcode inventory, arithmetic extremes, alternate untouched registers, heap deletion, tape faults, exact arithmetic and intervention distances. These are submitted, not yet verified. The exact-number algorithms, full concrete transition refinement and complete persistent traversal/caller proof remain open. No green-CI or finite-test claim discharges them.

At 1f2c93a the strict gate stopped on two formatting differences, and the composition group stopped at a Map::new type mismatch. The next candidate uses the actual union of the two domains (Set<K>) and applies the exact rustfmt corrections. The new tests and proof conclusions still require qualification.

## Omega Closure — successor to the qualified fc045ec baseline

Baseline run 49895252874: 111/111 production bodies, 111/111 rejected semantic mutations, 39/39 composition obligations, both concrete replay audits passed. This campaign does not reclassify conditional proofs as unconditional.

Submitted first consolidated closure candidate: sparse trie traversal-to-lookup abstraction using actual materialization contracts; concrete exact resource slow-path fold extracted from the implementation, with sticky rejection and overwrite accounting. The original fast path and independent reference interpreter remain unchanged. Exact resource-cost construction, dense sequence abstraction, full patch/materialize and interpreter/caller proofs remain open. No external dependency is added to the trusted base by this candidate.

Closure run 49898370632 mechanically accepted the actual exact-payload fold and rejected its mutation. The sparse bridge failed bit-vector assertions and strict Rust stopped on formatting. This repair corrects the missing nonzero route-bit premise and boundary bit-vector identities, and submits a dense traversal/lookup induction under an explicit dense-domain invariant. It also submits the direct/reduced rational integer cancellation, shared normalization budget and Bézout-based canonical uniqueness proofs; external num-bigint bit-size/gcd/arithmetic refinement is still open. Source review found a concrete counterexample to interpreter equivalence over imported states: reference validation accepted oversized exact register/heap values, while optimized writes reject them. Machine::validate now applies the existing exact guest limit to registers and heap, with concrete regression tests. No claim is made that the new candidate has qualified or that full application-premise closure has been achieved.

At bcae16e, run 49899086853 passed strict Rust, Lean, the 39 existing composition obligations, the new exact-payload group and all 12 rational algebra/budget proof obligations. The sole failed mechanical group was trie-materialization (27 verified, 2 errors). Both failed assertions were the same mask partition at the final-bit boundary. The repair explicitly proves the full partition and disjointness within the existing bit-vector query at depth 31, retaining the zero-tail premise and unchanged theorem contracts/inventory. Qualification remains pending.
