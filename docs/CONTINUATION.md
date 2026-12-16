# AetherJanus continuation — A–I qualified; J final qualification pending

Specification v1.0; branch `feature/counterfactual-kernel`. Main anchor `8d59711d2ed63accdf002c7797f9df9313117294` (README only). No merge or release authorization. License remains pending owner approval.

## Evidence ledger

- Verified code commit `c1c2f069d5c07b0e26b12ededab4a246a129884c`: [CI 49661527831](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49661527831), success. 5 IR/assembly tests and 6 reference integration tests passed; locked workspace test, CLI validate and CLI run completed successfully. Assertion example: AssertFailed at step 4, pc 3, fuel 6.
- Prior locked build `13347d2854d40b6342788226d2069ed519067717`: CI 49661341537 success.
- Latest verified code commit `acca86b5fda22a23075e6b8d2eccaf9ff7a04e52`: [CI 49661621580](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49661621580) SUCCESS; 5 IR/assembly + 10 reference integration tests (15 total), CLI smoke checks passed.
- Original compile failure CI 49661055339 is superseded by corrected kernel CI 49661108191, success. Cargo.lock recovered from the latter run's artifact 16935602748. Dependency resolution is now locked.

## Gate matrix (scope explicitly limited)

| Gate | State | Evidence / remaining work |
|---|---|---|
| A1 | VERIFIED | Rust 1.85.1 pinned workspace, locked dependencies, four-platform CI |
| A2 | VERIFIED | Core typed IR, strict JSON and assembly, complete 30-opcode binary round-trip |
| A3 | VERIFIED | Malformed JSON/assembly, duplicate keys, type and control validation, deterministic parser mutation smoke |
| A4 | VERIFIED | Canonical program/tape/state decoding, strict bounds, domain/version and golden hashes, round-trip/truncation/mutation checks |
| A5 | VERIFIED | All Rust files formatted, rustfmt check and strict Clippy; four-platform locked test CI |
| B1 | VERIFIED | 650 independent widened arithmetic comparisons plus literal semantic witnesses |
| B2 | VERIFIED | All memory/control opcodes tested with exact state and ordered access witnesses |
| B3 | VERIFIED | Tape, effects, atomic faults, fuel precedence and independent literal witnesses |
| B4 | VERIFIED | Read-only StateView (compile-fail test), checked advance/edit/import, full snapshots, recoverable budget and atomic history interventions |
| B5 | VERIFIED | 50 independent literal typed opcode witnesses at 3 fuel budgets (150 runs), 650 arithmetic comparisons, fault witnesses and differential E suite |
| C1–C5 | VERIFIED (tested scope) | CI 49662928105; reversible deltas, checkpoints, forks, atomic edits, seek/undo/redo, 256 seeded fork/suffix comparisons |
| D1–D4 | VERIFIED (tested scope) | Immutable radix state, canonical object IDs, exact dedup, injected collision, pin/branch GC, bounded partial runs; CI 49664391135 |
| D5 | VERIFIED (logical fixture only) | 806520 estimated retained bytes vs 16951632 snapshot payload bytes; RSS and general workload qualification remain L |
| E1–E4 | VERIFIED (tested scope) | Independent persistent evaluator, ordered access metadata, segment recording, guarded relative expansion |
| E5 | VERIFIED (bounded differential suite) | CI 49665784227: 10176 opcode cases, 4096 generated runs, 512 fork/intervention cases; full 100k qualification remains L |
| F1–F4 | VERIFIED (tested scope) | Exact-state memo, guarded VFR final patch, bounded shape index/FIFO/adaptive policy |
| F5 | VERIFIED (adversarial and development fixture) | 3000 forks, 693306/694000 avoided suffix instructions, exact outputs, collision/fuel/intervention guards |
| G1–G5 | VERIFIED (tested conservative model) | Versioned DDG, typed dependencies, slices, exact comparison, explicit intervention trials; 9 tests and 256 seeded histories |
| H1–H5 | VERIFIED (tested scope) | Two finite inverse APIs; 19 tests, 384 seeded problems, 6656 exhaustive candidates; complete H and kernel CI green |
| I1–I5 | VERIFIED (tested scope) | Separate reference-only checker, strict witness/prefix replay, canonical streaming partition, tamper rejection, bounded resources |
| J1–J4 | IMPLEMENTED; prior qualification passed | Binary archive, semantic replay, full local CLI, optional native PyO3 and subprocess SDK; final aggregate-budget refinement awaiting CI |
| J5 | QUALIFICATION_PENDING | Prior platform and native matrices passed; final non-mutating CLI/SDK matrix and byte reproducibility test queued |
| K–L | NOT RUN | No implementation claim |

No formal implementation-refinement proof or full release claim; development measurements and certificate evidence are scoped below.

## Campaign C evidence

- Code commit `d0debfc91920d83facba53c6336eb4aacd7529b8`: [CI 49662928105](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49662928105) SUCCESS, 21 tests (6 history, 5 IR, 10 reference). All history gates exercised in the tested scope. 256 seeded branches compared at every suffix boundary to the snapshot oracle.
- Prior documentation checkpoint CI 49661813419 passed.
- Additional state/tape golden vectors and recoverable reference history budget at `e18294394ffd50d549165d3340d34abeef81f98e`; CI 49663022644 must be reconciled before relying on these changes.
- IDs are local arena handles, not content-addressed. Persistent roots, collision-safe deduplication and GC are D. Reference history resource limits are logical estimates, not RSS bounds.

## Campaign D evidence

- Code commit `06922f3cc30b22fd851822a7ae8d0952589a333e`: CI 49664329122 success. Latest qualified commit `4cc3c7be0206fc6d7cefec2296b34d0a1c7b4f4e`, [CI 49664391135](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49664391135) SUCCESS, 32 workspace tests, plus separate repeat of D5 fixture and two CLI smoke commands.
- 4000 seeded trie operations checked against ordered map; 128 seeded persistent branches compared at every suffix boundary to snapshot oracle; C's 256 seeded branches remain tested. Duplicate semantic histories deduplicate only with exact state/event/parent equality; forced hash collision rejected without changing head. GC preserves pinned/shared ancestry and removes unreferenced roots.
- D5 measured on Linux runner: 4096 registers, 257 logical instructions, 258 retained objects, 16659 unique trie nodes, 806520 estimated retained persistent bytes, 16951632 snapshot payload capacity bytes (4.76% ratio). This is one logical storage fixture, not peak RSS or a runtime speedup. See ADR 0002 and CI log.
- Reconciled follow-up CI 49663022644 and documentation checkpoint CI 49663129113: both success. Reference partial-budget recovery and state/tape hash vectors are now tested.
- PersistentHistory is an alternate backend alongside the C delta engine. It still materializes and scans reference snapshots, so it is not the independent optimized VM. Full archive semantic decoding, coverage-guided fuzzing and the final L qualification remain outstanding. A/B core decoding, portability and opcode witnesses have since been qualified below.

## Campaign E evidence

- Latest qualified commit `5fd6377fe85e0c08bb6ddb1a50ef532d68d246a9`, [CI 49665784227](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49665784227) SUCCESS. 40 workspace tests (32 preserved + 8 optimized VM), repeated D5 storage measurement, two CLI smoke commands and repeated E5 qualification with raw counts.
- 10176 single-opcode differential cases (includes zero-fuel cases), 53 typed opcode templates × 192 cases. 1024 generated programs × 4 initial states = 4096 bounded runs, 25800 executed logical transitions in that generated suite. 512 additional mixed-loop intervention suffixes. Every executed boundary and ordered access event compared against reference, direct optimized step and guarded expansion. Zero observed mismatches.
- New janus-vm crate: independent 30-opcode evaluator, widened arithmetic, direct persistent patches, typed root-bound intervention, read-before-write footprints, final writes including source no-ops, relative output, intrinsic terminal status, cap/fuel/edit-distance checks and guarded template expansion. No cache index or single final-patch fast path yet.
- Existing C and D history engines remain unmodified baselines; optimized VM root handles are bound to an exact VM instance. Integration with lazy history spans, whole-state memo and VFR cache is F. Resource errors in record/expand leave the input root unchanged; history-level recoverable integration and budget enforcement remain pending. No runtime speedup, formal proof or novelty claim.
- D checkpoint CI 49664543887 passed. Core independent oracle coverage, canonical decoders, formatting/lint and cross-platform qualification were closed in the A/B corrective pass below. Dedicated fuzzing and the 100k full differential gate remain L. See ADR 0003.

## A/B closure evidence

- Corrective qualification commit `c5290242eb0ec39ef0325d1478b78bb0b931459a`: [A-B quality gates 49667322616](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49667322616) SUCCESS. Non-mutating rustfmt check, Clippy with -D warnings, 4 canonical IR tests, 5 independent reference qualification tests, and 1 compile-fail StateView documentation test passed.
- [Four-platform kernel CI 49667152380](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49667152380) SUCCESS on Linux x86-64, Linux ARM64, Windows, macOS for `9d2b0b6cd74c51feae1a428cb2fbbf3393095bf6`. 49 unit/integration tests + 1 compile-fail doctest per platform. Subsequent code change is rustfmt normalization only; final quality gate passed. Final full matrix 49667322492 was queued at the time of this evidence entry; reconcile before relying on its results.
- 50 literal typed opcode witnesses (covering every core opcode), 150 executions across fuel budgets, plus independent 650-case arithmetic oracle and explicit fault atomicity witnesses. Program parser mutation smoke: 8192 iterations each for JSON and binary (16384 cases). State decoder: 4096 mutations for each of 3 reference states (12288 cases). Mutated inputs that are still valid are required to round-trip, not indiscriminately rejected. Also truncation, domain mismatch, unknown fields, noncanonical values, duplicate keys and bounds tests.
- Canonical state import is structural, not a proof of historical reachability; final archive semantic replay remains J. Read-only StateView and checked operations provide the controlled reference API. Detached State DTOs remain intentionally editable for differential testing, low-level storage and explicit new-root import, but do not mutate a retained history. Existing delta and persistent history edits route through the validated Machine intervention method.
- Formatting applied from read-only CI rustfmt output; no CI write credentials. Clippy repairs grouped patch metadata and removed avoidable string allocation; no lint suppressions. The preparation workflow is now a permanent non-mutating quality gate.
- A1–A5 and B1–B5 accepted in the specified core campaign scope. Full 100k differential runs, dedicated coverage-guided fuzzing, archive semantic verification, formal refinement and full performance qualification remain scheduled for their original later campaigns. No claim of exhaustive full-state or formal correctness.

## Campaign F evidence

- Qualified code commit `53d6958bccd917d8c00e30fce746e869f36ae03e`: [F CI 49668793926](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49668793926) SUCCESS. Zero rustfmt changes, strict Clippy success, 17 janus-vm tests (8 original differential + 8 reuse integration + 1 forced collision unit test), and release benchmark passed. [A/B quality CI 49668793914](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49668793914) success. Kernel CI 49668793907: Linux x86-64, Windows and Linux ARM64 success; macOS queued at checkpoint. Earlier A/B four-platform qualification remains valid.
- 59 workspace unit/integration/doc tests (58 unit/integration + 1 compile-fail doctest), plus separately executed release benchmark. The existing 14784 differential cases now also verify direct final-patch equivalence. Added 512 divergent-entry final-patch/expanded-trace comparisons, exact collision injection for both policies, actual branch convergence, output limits, scheduled edits, write-only no-op traps, eviction isolation and adaptive miss pressure.
- Development experiment: 1000 forks per arithmetic, heap-memory and branching workload (3000 forks total per policy), four-instruction shared prefix, exact final state comparison, literal output witnesses 65, 1057, 1 respectively. Fixed VFR and adaptive each avoid 693306 of 694000 suffix instructions (99.9%); whole-state memo has zero hits. Latest fixed VFR times 8.453/10.388/6.923 ms, checkpointed reference 34.278/43.849/35.582 ms, optimized cache-off compact 320.925/325.278/222.138 ms. All times one CI observation; optimized off vs VFR has matched compact trace mode, reference uses full snapshots. Cold recording included; final expansion of last fork outside timer. Raw results preserved in research/f5-fork-experiment-49668793926.json and earlier independent run 49668474986. No universal speedup, formal refinement or novelty claim.
- Engine supports private VM-bound exact context, full exact state/footprint checks, immutable trusted templates, guarded final patch, bounded shape index and FIFO/adaptive policy, recoverable compact history spans and typed edit schedule. It is an alternate backend; C/D content-addressed histories and archive serialization are not unified with compact spans yet. Imported template validation and archive integration remain J. Logical cache/history byte limits are estimates, not RSS.
- F1–F5 accepted within implemented core scope. Dense/no-reuse timing, full trace-mode ablation, rigorous repeated benchmarking, fuzzing and formal proof remain L/K as specified. See ADR 0004.

## Campaign G evidence

- Qualified formatted code commit `8678e8b8e0a63a3e1d2cb70a3964c1395f5509c0`: [G CI 49670475374](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49670475374) SUCCESS; [A/B quality CI 49670475305](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49670475305) SUCCESS; [F regression CI 49670475277](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49670475277) SUCCESS. Kernel CI 49670475352 Linux x86-64 and ARM64 passed; Windows in progress and macOS queued at checkpoint. Previous equivalent unformatted semantic revision `5882fb585bd1168f1f343089406509e73072fabe` G CI 49670307688 passed, kernel 49670307613 Linux x86-64, ARM64 and Windows passed, macOS queued. Earlier G CI 49669953116 failed because of an assembly fixture declaration after code; corrected, not a bypass.
- 68 workspace unit/integration/doc tests (67 unit/integration + 1 compile-fail doctest), plus F release benchmark; 9 new causal tests include 256 seeded intervention histories with exact reference/compact event and graph equivalence. Prior differential/storage fixtures preserved.
- DDG per checked timeline: version nodes for all writes including no-ops, initial/sparse default/tape/edit origins, address/control/tape/data/ordering/terminal edges, cumulative branch and potential-fault control token, initial fuel and PC/step, iterative backward slices. Graph accepts reference trace, delta branch, persistent branch, compact span history only after reference checking each event/state. Tampered access metadata rejected. Limits bound graph/events/logical bytes.
- Exact logical content-prefix comparison uses program/tape/root and event equality, plus final typed cell/scalar/output diffs; actual common ancestor available in delta and persistent arenas. Same program with different tapes compares without claiming shared root; unlike program schemas refused.
- Necessity and sufficiency rerun declared intervention schedules in the reference machine. Unknown on unreached edits or resource failure, including root limits. A dynamic slice is never a global irrelevance proof or sufficient basis for pruning inverse search.
- G1–G5 passed within tested conservative model; no precise minimal causal claims, formal refinement, or lazy/sublinear analysis claim. Compact spans are eagerly expanded for verification, delta reconstruction can be expensive. Portable archive and certificate integrations remain later campaigns. See ADR 0005.
- Final non-mutating G workflow and ADR are committed; their redundant CI was still executing at checkpoint. Previous F/A-B macOS jobs remain queued; do not infer success from prior four-platform baseline.

## Campaign H evidence

- Verified code commit `1190d094a3e6c060da4a500701750685d366863d`: [H CI 49674314381](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49674314381) SUCCESS, [Kernel CI 49674314384](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49674314384) SUCCESS, A/B 49674314389, F 49674314509, G 49674314382 all success. Reconciles latest H matrix across Linux x86-64/ARM64, Windows, macOS.
- 19 inverse tests: 8 postfix inverse API and 11 search API including cross-implementation agreement. 256+128 seeded problems, 4608+2048 exhaustive candidate cases. No observed disagreements. Assertion-repair optimum b=11, cost 1, rank 2; rank 3 tied but later. Explicit same-value cost, checked u128 arithmetic, deterministic ties, terminal schedule reach, resource-limited Unknown, partition coverage and VFR reuse tested.
- Two existing public inverse APIs retained rather than deleting either. Both have independent reference enumeration and optimized cost-ordered search. The new certificate checker is a single independently implemented evidence model with adapters from both.
- H1–H5 accepted within tested finite domain scope. I verifier qualification completed below.

## Campaign I evidence

- Qualified semantic commit `34fdeb71da1f995ad6ff8e475de5341c47fe8cff`: [I CI 49685955918](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49685955918) SUCCESS, independent dependency audit, 9 standalone certificate integration tests, 1 both-producer integration test, strict Clippy. Exact formatter output then committed in `de2282804247a5662007019dc0045dcbd421d8a4`. Permanent non-mutating workflow at `1472015b8409df9016a7739a301530953b54a847`, run 49686119091: fmt/check and execution tests passed when inspected; reconcile final Clippy/workflow status. Earlier I compile error fixed (explicit bool stack), and three lint diagnostics corrected without suppressions.
- Kernel CI 49685956023: Linux x86-64, ARM64 and Windows SUCCESS, macOS queued at checkpoint. Linux workspace 97 unit/integration/doc tests passed (96 + 1 compile-fail doctest), previous D/E fixtures and CLI smokes passed. H full four-platform run remains green.
- I1: standalone janus-cert crate and janus-verify executable, no dependency on optimized VM/history/store/CLI; exact binding of program, tape, genesis, prefix, anchor, ordered manifest, goal and witness. Witness recomputed cost/rank/edit schedule and independently replayed to completion. Both H APIs emit same wire format.
- I2/I3: canonical rank-ordered prefix partition (implicit tree), exact independent rank/cardinality/bound validation, cursor proves complete disjoint coverage, full assignment outcomes independently replayed. Witness/Optimal/Infeasible/Partial explicit; unknown complete leaf allowed only if dominated by verified witness. Cost prune without witness rejected. No symbolic UNSAT extension.
- I4: 4096 deterministic byte mutations (0 accepted for expected fixture), all truncations, forged prefix/tape/program/anchor/cost/rank/witness/edit/digest, missing/duplicate/reordered leaves, equal-cost rank misprune, false goals, unknown leaves, unknown budget result, valid large u128 cost.
- I5: streamed 4096-leaf infeasibility proof, 1025833 bytes, 4096 replayed guest steps; debug CI 49685955918 generation 268999498 ns, verification 279590139 ns. Independent prior run 49685878920: 88748924 ns generation, 133126285 ns verification. Standalone executable invoked and passed. A favorable exact bound proof covers 2^80 = 1208925819614629174706176 assignments in 81 records, 23047 bytes and 2 replayed guest steps (witness + evaluated leaf), not arbitrary exponential-search acceleration.
- Proof checker retains header/model/current replay state/one framed record, not full proof tree. Producer adapters may materialize their existing ledgers; search adapter replays resolved leaves for omitted rejection digests. Header expected binding checked by exact equality when supplied; standalone self-contained mode verifies the stated embedded problem, not external identity. Limits return Unknown, not verified. See ADR 0006. Verification can be exponential; observed debug timings not scientific performance claims. Formal refinement and archive/CLI integration remain K/J.

## Campaign J evidence

- Recovered authoritative original specification sections 10, 12, 13, 22. Checkpoint `94c6c49f7817a3a9e02f1fd4bacfc8a65305f820`: all six workflows passed, including full Kernel CI 49686259303 and final I 49686259254. A–I remain accepted.
- J archive/CLI semantic revision `dcabd1957809fb5d5ff0abfdd670673bbf344463`: [J qualification 49751461482](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49751461482) SUCCESS (formatter applied on runner, 4 archive tests, 3 Python subprocess tests, strict Clippy); [Kernel CI 49751461672](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49751461672) SUCCESS across Linux x86-64, ARM64, Windows, macOS. 101 workspace tests (97 prior + 4 archive), prior D/E and CLI fixtures preserved. [Native Python 49751461757](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49751461757) SUCCESS. Exact formatted output committed subsequently.
- Locked optional native Python extension matrix at `6dee285f52eea0ed860ca6d6458dfc6028f1167b`: [49751684581](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49751684581) SUCCESS, Linux/Windows/macOS, all three SDK tests per platform. PyO3 0.23.5 separately locked; shares CLI library; releases GIL. Prior compilation ownership/naming errors fixed. Formatting-only failures on intermediate revisions not treated as passing.
- Archive wire: typed big-endian canonical binary, history IDs retained, exact state/event replay for every child, genesis checked, ordered branches and pins, independently verified embedded certificates bound to exact program/tape/genesis. Forged state with recomputed history ID and checksum rejected. All truncations and 512 seeded mutations exercised. No imported cache; optimized resume expands and reference-checks every boundary before persistence.
- CLI implements validate, run, inspect, fork, edit, resume, compare, explain, solve, verify, archive verify/attach, and localized bench; output JSON and structured diagnostic exit codes; lock + same-directory sync/rename, no power-loss durability claim. Python tests cover assertion failure/repair, immutable views, comparison/slice, lock recovery, archive tamper, certificate dedup/wrong genesis, exact inverse witness, unknown and benchmark. Parallel workers >1 explicitly deferred to K3.
- Latest source/doc commit `213e29bce5eae47317ed283cbb24b83a130612f6` adds aggregate history/certificate replay budget at encode, commits final formatting, and adds cross-language checksum and deterministic repeat archive test. Permanent [J matrix 49752075969](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49752075969), [native matrix 49752076019](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49752076019), [kernel 49752076042](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49752076042), other regressions queued when checkpointed. J final acceptance withheld until exact revision qualification reconciled. See ADR 0007 and README quickstart. No merge.

## Next action

1. Reconcile final J matrix, optional native Python matrix and full kernel/regression CI for exact latest source revision. Fix any genuine failures; close J1–J5 only after evidence.
2. Proceed K1–K3 required BigInt, normalized rational and exact deterministic parallel search; K4 optional bit-vector solver and K5 formal model explicitly scoped. No merge without authorization.

Commands: `cargo test --workspace --locked`; `cargo run --locked -p janus-cli -- validate examples/assertion.json`; `cargo run --locked -p janus-cli -- run examples/assertion.json 10`.

No local rustc/cargo available in kickoff sandbox; CI provides observed native execution. No GPU, cloud runtime requirement, external LLM, service or GUI.
