# Continuation — initial kernel tranche

Specification v1.0, branch feature/counterfactual-kernel. Initial main anchor 8d59711d2ed63accdf002c7797f9df9313117294. Exact head is recorded externally by Git (do not attempt self-referential commit hashes).

A1–A5 and B1–B4 implementation started; gates NOT RUN until actual CI evidence. Independent opcode oracle B5 not yet implemented. Full canonical state/tape encoding, assembly, lockfile, strict parser adversaries, branch-bound context identities and full limit/recovery behavior remain outstanding. Reference states are currently plain owned snapshots; public state/context binding and interrupted-run recovery must be hardened before C. No optimized VM or VFR yet. No release authorization.

Next: inspect CI, fix compiler/test failures, commit generated lockfile; add full golden and independent oracle tests, typed context binding, then C reversible histories. Do not mark A or B complete before gates. No merge.
