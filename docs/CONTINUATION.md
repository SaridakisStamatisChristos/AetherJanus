# AetherJanus continuation — A/B/C

Specification v1.0; branch `feature/counterfactual-kernel`. Main anchor `8d59711d2ed63accdf002c7797f9df9313117294` (README only). No merge or release authorization. License remains pending owner approval.

## Evidence ledger

- Verified code commit `c1c2f069d5c07b0e26b12ededab4a246a129884c`: [CI 49661527831](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49661527831), success. 5 IR/assembly tests and 6 reference integration tests passed; locked workspace test, CLI validate and CLI run completed successfully. Assertion example: AssertFailed at step 4, pc 3, fuel 6.
- Prior locked build `13347d2854d40b6342788226d2069ed519067717`: CI 49661341537 success.
- Latest verified code commit `acca86b5fda22a23075e6b8d2eccaf9ff7a04e52`: [CI 49661621580](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49661621580) SUCCESS; 5 IR/assembly + 10 reference integration tests (15 total), CLI smoke checks passed.
- Original compile failure CI 49661055339 is superseded by corrected kernel CI 49661108191, success. Cargo.lock recovered from the latter run's artifact 16935602748. Dependency resolution is now locked.

## Gate matrix (scope explicitly limited)

| Gate | State | Evidence / remaining work |
|---|---|---|
| A1 | VERIFIED | Rust 1.85.1 workspace, Cargo.lock, Linux build |
| A2 | VERIFIED for core | Typed JSON IR and assembly, tests |
| A3 | VERIFIED for tested cases | Static verifier, malformed JSON and assembly regressions; fuzz not yet performed |
| A4 | PARTIAL | Canonical program SHA-256 golden vector; state/tape encoding implemented, decoder and cross-platform vectors outstanding |
| A5 | PARTIAL | Linux CI and assertion fixture; formatting/lint and expanded fixtures outstanding |
| B1 | VERIFIED for tested cases | 405 signed and 245 unsigned arithmetic comparisons against widened independent arithmetic |
| B2 | PARTIAL | All memory/control operations implemented; expanded opcode suite passed CI 49661621580 |
| B3 | PARTIAL | Tape, effects, atomic faults, fuel semantics implemented and tested; expanded boundary cases passed CI 49661621580 |
| B4 | PARTIAL | Full snapshot trace and access lists; resource-limited partial recovery and immutable public state views outstanding |
| B5 | PARTIAL | Independent widened arithmetic oracle and explicit golden examples; full independent opcode oracle not complete |
| C1–C5 | VERIFIED (tested scope) | CI 49662928105; reversible deltas, checkpoints, forks, atomic edits, seek/undo/redo, 256 seeded fork/suffix comparisons |
| D–L | NOT RUN | No implementation claim |

No formal verification, performance, VFR, certificate or full release claim.

## Campaign C evidence

- Code commit `d0debfc91920d83facba53c6336eb4aacd7529b8`: [CI 49662928105](https://github.com/SaridakisStamatisChristos/AetherJanus/actions/runs/49662928105) SUCCESS, 21 tests (6 history, 5 IR, 10 reference). All history gates exercised in the tested scope. 256 seeded branches compared at every suffix boundary to the snapshot oracle.
- Prior documentation checkpoint CI 49661813419 passed.
- Additional state/tape golden vectors and recoverable reference history budget at `e18294394ffd50d549165d3340d34abeef81f98e`; CI 49663022644 must be reconciled before relying on these changes.
- IDs are local arena handles, not content-addressed. Persistent roots, collision-safe deduplication and GC are D. Reference history resource limits are logical estimates, not RSS bounds.

## Next action

1. Confirm current branch head and CI 49663022644; retain last successful C code evidence.
2. Finish A4/A5 and B5, including canonical state/tape vectors, strict parser adversaries, formatting/lint, and independent reference coverage. Make public state mutation controlled and preserve partial history on resource errors.
3. Proceed D1–D5: persistent register/heap and output roots, content-addressed history identity, GC/limits, storage measurement. Preserve the snapshot oracle and C history baseline. Do not promote full A/B gate status without independent evidence.

Commands: `cargo test --workspace --locked`; `cargo run --locked -p janus-cli -- validate examples/assertion.json`; `cargo run --locked -p janus-cli -- run examples/assertion.json 10`.

No local rustc/cargo available in kickoff sandbox; CI provides observed native execution. No GPU, cloud runtime requirement, external LLM, service or GUI.
