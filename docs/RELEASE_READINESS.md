# Release readiness

Version 1.0.0 was cut on 2026-12-17 by the owner's decision. The table below is the qualification record at that point; rows still marked pending were not run for this release and are not claimed.

The specification requires A–J, K1–K3 and L for a full v1 release. K4 optional solver integration and K5 advanced formal refinement can remain documented limitations. This is a decision record, not a released version.

| Area | Evidence/acceptance criterion | Status at 2026-12-16 checkpoint |
|---|---|---|
| A–I | Locked tests, golden vectors, strict fmt/Clippy, certificates and differential tests | Previously passed on checkpoint 0f9d5cd8 |
| J | Archive semantic replay, subprocess and optional native bindings, cross-platform tests | Linux and Windows passed; macOS queued |
| K1–K3 | Exact arithmetic, near-limit footprint substitution, parallel certificates | Strict qualification passed on 0f9d5cd8 |
| K4 | Optional bit-vector solver adapter | Not shipped |
| K5 | Checked bounded model; formal Rust refinement unavailable | Bounded evidence only |
| L1–L3 | Frozen protocol, 100000 differential runs, complete 240 primary trials, storage/search trials | Passed on pinned experiment commits; raw artifact hashes verified |
| L4 | Matched-history block baseline, cap sensitivity and prior-art limits | New controlled baseline and secondary experiment submitted, results pending |
| L5 | Fresh locked release builds, independently verify CLI certificate, SDK smoke, packaged binary/source and SHA256SUMS | New candidate packaging workflow, results pending |
| Licensing | Owner explicitly selects terms (spec proposes Apache-2.0) | Apache-2.0 selected by the owner on 2026-12-17; LICENSE added |
| Publication | Owner authorizes promotion, fresh evidence, signed or checksummed platform artifacts | Not authorized |

Do not label queued or cancelled jobs as passes. For a platform with no available runner, document the coverage gap, and do not distribute its binary as qualified. Continue implementation on the experimental branch. A failed performance hypothesis is not itself a correctness failure; all scientific limitations and unsuccessful runs must remain visible.

## Evidence retention

Original L3 CI artifacts (ZIP hashes):
- arithmetic: `41b4bf51a7a3ecde10f57602f53f7d04f6078f86d4ee233b245e3386f2c59814`
- branching: `2fe56014d147135b33206f639c54deda7fc4da1082b778e1b4666694f86b247c`
- memory: `8c06522ae0db8ff684556e2c791a0fc0ec82b3d50675d67f3e584b9062cede20`
- storage/search: `42511baf9ff18583b3feaf7840142220d5e5fe84279a21327019d08863171455`

All four original downloads matched GitHub's published checksums and passed ZIP integrity checks. A separate downloadable combined archive (not committed) was created with SHA256 `b9a59e44b681258b6a84db221c8b856a364b3c164a9f09ff724e0a0bff0b3c86`. Extracted result records and artifact references remain in research/L3-results-49772930976.json. Keep the original ZIPs independently of CI retention policy.

## Packaging

The candidate workflow does not create a GitHub Release, tag or modify the license (Apache-2.0, see LICENSE). It runs strict checks, release workspace tests, a CLI archive round trip, parallel certified repair and independent standalone verification, then subprocess SDK tests. Only successful jobs produce checksummed binaries, source archive, BUILD.json and reproduction metadata. Optional native extension is separately qualified; it is not included in this binary ZIP. Public distribution requires explicit approval and license.
