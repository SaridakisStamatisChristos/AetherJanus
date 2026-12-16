# Reproduce AetherJanus qualification

This is a release-candidate development branch, not a released v1.0. Use the exact source commits linked in research/checkpoint.json. Rust 1.85.1, locked root and optional native binding workspaces, Python 3 standard library. The Linux benchmark harness also uses GNU time, lscpu and /proc/meminfo. No GPU or network calls in guest execution.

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
```
The full differential test uses 25,000 generated programs and four initial roots each. Every cache policy is compared to reference states and ordered events. Model checks establish only bounded evidence, not Rust formal verification. Optional SAT backend is not shipped.

## Scientific performance
Read research/L_PREREGISTRATION.md before interpreting results.
```sh
cargo build --release --locked -p janus-vm --example scientific
python3 research/scientific_trials.py --binary target/release/examples/scientific --output research/results/smoke
python3 research/scientific_trials.py --binary target/release/examples/scientific --output research/results/full --full
cargo test --release --locked -p janus-vm --test scientific_aux -- --ignored --nocapture --test-threads=1
```
The full runner writes machine metadata, raw JSONL trials and summary JSON, including timeouts and failures. CI artifacts preserve raw results; hash manifest and extracted trial records are recorded in research. Do not equate logical memory accounting with RSS. Process RSS includes reference oracle and expansion. Matched-history speedups are within Janus only, not against external systems. The sparse-write and search measurements deliberately expose negative results.

## Version and release gates
The v1 fixed-width program encoding remains supported; exact guest programs require janus-program-v2. See README for CLI and native interface. The full release must have all required functional and scientific gates, a fresh locked build, documentation and known limitations, an owner-selected license, packaged binaries only on tested platforms, checksums and explicit merge/release authorization. Current macOS queued jobs are not platform passes. K4/K5 advanced artifacts may remain documented gaps. No superiority or formal verification claim.
