# Reproduce AetherJanus qualification

These commands reproduce the qualification of the current release. The published measurements were taken on the source commits recorded in research/checkpoint.json, with Rust 1.85.1; releases from 1.0.1 pin Rust 1.100.1. To reproduce a published measurement, check out its commit. Requirements: Rust 1.100.1, locked root and optional native binding workspaces, Python 3 standard library. The Linux benchmark harness also uses GNU time, lscpu and /proc/meminfo. No GPU or network calls in guest execution.

## Correctness
```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
cargo build --locked -p janus-exact --example oracle
python3 research/exact_oracle.py target/debug/examples/oracle
python3 research/model_checks.py
cargo test --release --locked -p janus-vm --test differential full_seeded_differential -- --ignored --nocapture
cargo test --release --locked -p janus-vm --test exact_pipeline -- --nocapture
JANUS_FUZZ_CASES=500000 cargo test --release --locked -p janus-cert --test symbolic_fuzz -- --ignored --nocapture
```
The symbolic fuzz test compares certificate verdicts with brute-force replay on random programs. A short version runs in every `cargo test`. The Z3 and Lean checks are listed in docs/CERTIFIED_REFINEMENT.md; CI runs all of them on `main` and on pull requests.

The full differential test uses 25,000 generated programs and four initial roots each. Every cache policy is compared to reference states and ordered events. Model checks establish only bounded evidence, not Rust formal verification. Optional SAT backend is not shipped.

## Scientific performance
Read research/L_PREREGISTRATION.md before interpreting results.
```sh
cargo build --release --locked -p janus-vm --example scientific
python3 research/scientific_trials.py --binary target/release/examples/scientific --output research/results/smoke
python3 research/scientific_trials.py --binary target/release/examples/scientific --output research/results/full --full
cargo test --release --locked -p janus-vm --test scientific_aux -- --ignored --nocapture --test-threads=1
```
The full runner writes machine metadata, raw JSONL trials and summary JSON, including timeouts and failures. CI artifacts preserve raw results; hash manifest and extracted trial records are recorded in research. Do not equate logical memory accounting with RSS. Process RSS includes reference oracle and expansion. Matched-history speedups are within Janus only, not against external systems. Their baseline is the optimized VM with its cache off, which before 1.0.1 was several times slower than the plain reference interpreter; read them together with the reference timings in docs/adr/0004-verified-footprint-reuse.md. The sparse-write and search measurements deliberately expose negative results.

## Versions
The v1 fixed-width program encoding remains supported; exact guest programs require janus-program-v2. See README for the CLI and native interface, and docs/RELEASE_READINESS.md for release status and known limitations. No superiority or formal verification claim.
