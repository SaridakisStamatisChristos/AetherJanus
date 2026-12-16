# Certified refinement campaign

Research branch: research/certified-refinement; base 5331278a0d1d4e1cc3372eee4ae3eb80cca1695d. The prior qualified integration and symbolic-formal branches are preserved.

## Independently checked symbolic certificates

`janus symbolic-prove PROBLEM --certificate FILE` attempts an infeasibility proof. With `--choices FILE` it independently replays that witness and proves that no strictly better feasible (cost,rank) exists. `janus symbolic-cnf PROBLEM` exports the canonical formula for independent diagnostics.

The independent certificate crate reconstructs a bounded fixed-width v1 CNF from the canonical validated binding. It supports the fixed-width instruction set, including checked arithmetic and division/remainder, shifts, branches, assertions, heap operations, typed tape and emitted outputs. It uses deterministic Tseitin gates, exact finite-support arithmetic synthesis for up to ten Boolean inputs, and a bitwise circuit fallback. Heap/tape/output unrolling and formula/proof limits are explicit. Unsupported v2 exact-number programs, SAT, exhausted budgets and unverified solver answers remain Unknown. Native reference search still handles all supported guest types. Boolean proof reconstruction retains the first Boolean compiler. No external proof-producing solver is required. The native DPLL producer emits RUP additions; the independent verifier regenerates CNF and checks each implication plus the final empty clause. A verified witness is required for Optimal. This is RUP, not general LRAT/RAT support. Older certificate readers reject the new leaf; existing certificate bytes and semantics are unchanged.

Run 49787790544, job 153387263703: 43 checked Boolean certificates, including 2^40 infeasible assignments with zero concrete guest steps; three mutations rejected; nonoptimal and unsupported exact inputs Unknown. Independent Z3 comparison of the regenerated CNF: all 102 fixtures, 3,221 assignments, zero mismatches, zero excluded by limits; four additional fixed-width certificates independently verified. Earlier divider resource limits were fixed through deterministic gate sharing and exact finite-support synthesis. These are bounded empirical checks of encoding equivalence; not a universal proof of the Rust compiler.

## Formal refinement

Lean 4.19.0 (SHA256 pinned) verified the abstract trace model, concrete natural-number fragment, RUP implication and proof-chain soundness, and ordered dynamic-read substitution for dynamic heap address, tape/cursor and output-limit query models in run 49786638876. The executable Lean RUP checker and theorem executable_checker_unsat were added subsequently, with an end-to-end harness converting actual Rust-produced additions into untrusted unit hints and testing both valid and corrupted proofs. The final executable cross-check needs observed CI confirmation before promotion. It checks the propositional proof over the exported CNF; it does not prove that the entire Rust VM implements the Lean transition model. Full Rust-to-formal-model refinement (typed arithmetic, all host limits, persistent trie, canonical encodings, parser and compiler) remains open. No admitted or target-specific axioms may be accepted.

## Paired performance experiments

Run 49786638876, source 67e6090e370e44862d417233200745558cc60f96. Data: research/refinement-perf-49786638876.json; raw artifacts in that workflow. New stable adaptive policy keeps its segment cap fixed, probes existing entries, and samples insertion after 32 consecutive misses. Existing Off, Exact, Footprint and Adaptive policies remain. All five policies passed the full 100000-root differential in run 49787790544 (627278 logical transitions). The policy does not alter reuse authorization.

Reduced secondary workload, 32 branches, count 1024, cap256, three measured trials + warmups per configuration: localized stable speedups vs matched Off 16.92x arithmetic, 13.39x memory, 15.08x branching (legacy adaptive 17.13x,13.36x,2.14x). Dense stable overhead 1.14x,1.27x,1.14x; legacy 1.39x,1.71x,1.41x respectively. No claim of universal superiority, no post-hoc removal of baseline.

Persistent history defaults to event-driven patch commits after reference execution, then exact materialization comparison before object admission. Previous scan derivation is available as paired baseline. Ten paired trials each: 64 registers 2.3316ms scan vs 1.3948ms patch; 4096 registers 111.407ms vs 44.216ms patch (2.52x). Every state/event, ancestry and byte-for-byte archive matched. This is construction speed, not an isolated allocator/RSS measurement. Snapshot construction can remain faster. No archive format change.

## Reproduce

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
cargo build --release --locked -p janus-cli -p janus-cert --bins
python -m pip install z3-solver==4.13.3.0
python research/certified_symbolic_qualification.py target/release/janus target/release/janus-verify
python research/bitblast_qualification.py target/release/janus target/release/janus-verify
cargo test --release --locked -p janus-vm --test differential full_seeded_differential -- --ignored --nocapture
lean -DwarningAsError=true formal/Janus.lean
lean -DwarningAsError=true formal/Rup.lean
lean -DwarningAsError=true formal/ReadTrace.lean
python research/lean_rup_crosscheck.py target/release/janus target/release/janus-verify
cargo test --release --locked -p janus-history --test patch_performance -- --ignored --nocapture
cargo build --release --locked -p janus-vm --example scientific_ablation
python research/refinement_trials.py --binary target/release/examples/scientific_ablation --kind branching --output research/results/refinement
```

Final strict CI source: 4b71e7f947d397d7c88b28316c39dd8ad956cb1c. No release, merge, license selection or macOS platform qualification claimed. External B6 comparison and whole-implementation proof remain research obligations.
