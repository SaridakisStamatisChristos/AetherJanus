# AetherJanus continuation — A–E qualified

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
| F–L | NOT RUN | No implementation claim |

No formal verification, performance, VFR, certificate or full release claim.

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

## Next action

1. Confirm branch head and reconcile final full matrix; retain all verified baselines.
2. Proceed F1–F5: exact-state memo baseline, verified footprint cache, guarded final-patch fast path, bounded index/eviction/adaptive policy, adversarial qualification and the 1000-fork arithmetic/memory/branching experiment. Integrate recoverable optimized history spans and ensure equivalent trace modes in measurements. Preserve reference and existing history baselines.

Commands: `cargo test --workspace --locked`; `cargo run --locked -p janus-cli -- validate examples/assertion.json`; `cargo run --locked -p janus-cli -- run examples/assertion.json 10`.

No local rustc/cargo available in kickoff sandbox; CI provides observed native execution. No GPU, cloud runtime requirement, external LLM, service or GUI.
