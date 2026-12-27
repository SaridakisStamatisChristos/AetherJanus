# Release status

1.0.0 was released on 2026-12-17 under Apache-2.0 by the owner's decision. This table records what each qualification area rests on. "CI" means the workflows that run on `main` and on every pull request.

| Area | Evidence | Status |
|---|---|---|
| A–I | Locked tests, golden vectors, strict fmt/Clippy, certificates, differential tests | Passed in CI for 1.0.0 |
| J | Archive semantic replay, subprocess and native Python bindings | Passed in CI for 1.0.0 on Linux, Windows and macOS |
| K1–K3 | Exact arithmetic, near-limit footprint substitution, parallel certificates | Passed on 0f9d5cd8; in CI from 1.0.1 |
| K4 | Checked symbolic certificates for fixed-width programs; optional untrusted Z3 adapter | Shipped. Z3 cross-check and fuzzing against brute force in CI from 1.0.1 |
| K5 | Lean proofs of the trace model and the proof calculus | Checked in CI from 1.0.1. The Rust implementation itself is not formally verified |
| L1–L3 | Frozen protocol, 100,000 differential runs, 240 primary trials, storage/search trials | Passed on pinned experiment commits; raw artifact hashes verified |
| L4 | Matched-history block baseline and cap sensitivity | Completed, run 49779405456. Comparison with external systems was not done |
| L5 | Release builds, CLI certificate round trip, SDK smoke test, checksummed packages | Completed for 5248f523 on Linux x64/ARM64, Windows and macOS, run 49779405369. Runs for `v*` tags from 1.0.1 |

A failed performance hypothesis is not a correctness failure; limitations and unsuccessful runs stay visible. Do not distribute a binary for a platform whose packaging job did not pass.

## Evidence retention

Original L3 CI artifacts (ZIP hashes):
- arithmetic: `41b4bf51a7a3ecde10f57602f53f7d04f6078f86d4ee233b245e3386f2c59814`
- branching: `2fe56014d147135b33206f639c54deda7fc4da1082b778e1b4666694f86b247c`
- memory: `8c06522ae0db8ff684556e2c791a0fc0ec82b3d50675d67f3e584b9062cede20`
- storage/search: `42511baf9ff18583b3feaf7840142220d5e5fe84279a21327019d08863171455`

All four original downloads matched GitHub's published checksums and passed ZIP integrity checks. A separate downloadable combined archive (not committed) was created with SHA256 `b9a59e44b681258b6a84db221c8b856a364b3c164a9f09ff724e0a0bff0b3c86`. Extracted result records and artifact references remain in research/L3-results-49772930976.json. Keep the original ZIPs independently of CI retention policy.

## Packaging

Pushing a `v*` tag runs the packaging workflow: strict checks, release-mode tests, a CLI archive round trip, a parallel certified repair, standalone verification and the SDK tests. Passing jobs upload checksummed binaries with LICENSE, CHANGELOG, BUILD.json and reproduction metadata, plus a source archive. The workflow does not create a GitHub Release; the owner attaches the artifacts. The optional native Python extension is qualified separately and is not in the binary ZIP.
