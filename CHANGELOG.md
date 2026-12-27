# Changelog

## 1.0.1 — unreleased

No change to guest semantics, encodings, digests, archives or certificates.

### Added
- Seeded fuzz tests that compare symbolic certificate verdicts with brute-force
  replay, for mixed fixed-width programs, Boolean programs and wide arithmetic.
  Previously `cargo test` covered this code only with one toy formula.
- A test that certificates with missing final records are rejected.
- CI on `main` and pull requests now runs the exact-arithmetic oracle, bounded
  model checks, Z3 cross-checks, extended fuzzing and Lean proofs.
- `janus --help` and `--version`, and `janus-verify --help`.

### Changed
- Persistent tries are only as deep as their keys require. In the fork
  benchmark, uncached execution is 4 to 6 times faster and Verified Footprint
  Reuse 5 to 6 times faster.
- The pinned and minimum Rust version is now 1.100.1 (was 1.85.1).
- Packaging runs on `v*` tags.

### Fixed
- Binary bundles now include LICENSE and CHANGELOG.
- Documentation that still described 1.0.0 as unreleased, and speedup figures
  given without their baseline.

## 1.0.0 — 2026-12-17

First versioned release of the AetherJanus counterfactual computing kernel.
Licensed under Apache-2.0.

### Kernel
- Typed guest programs (`janus-ir`) with fixed-width `bool`, `i64` and `u64`,
  exact `bigint` and `rational` values, canonical binary and JSON encodings and
  a text assembler.
- Reference interpreter (`janus-ref`) defining guest semantics, faults, fuel and
  resource limits.
- Independent optimized interpreter (`janus-vm`) on persistent path-copying
  state (`janus-store`), checked against the reference by differential tests.
- Histories with branches, typed interventions, replay and the portable
  `.janus` archive format (`janus-history`).
- Verified Footprint Reuse, dynamic causality analysis, and deterministic
  parallel inverse search for minimum-cost repairs.
- Independent certificate checker (`janus-cert`, `janus-verify`) for witness,
  optimal and infeasible claims, including symbolic UNSAT proofs.
- `janus` command-line tool and Python bindings (subprocess and optional native).

### Since the last pre-release state
- Reference validation now rejects imported states holding exact values beyond
  the guest limits, matching the optimized interpreter.
- `janus-verify --expect-digest HEX` binds a standalone check to a known problem.
- New direct `janus-store` tests and deterministic hostile-input tests for
  archive and program decoding and for imported-state agreement between the
  two interpreters.
- Crate-level API documentation.

### Not included
- Mechanical verification of the Rust implementation. That work continues on
  the `research/omega-mechanical-verification` branch.
