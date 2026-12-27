# ADR 0004 — Verified Footprint Reuse

## Trust boundary

The reuse Engine owns a VM. A Root and a Segment are immutable and bound to that exact VM instance by Arc identity; portable or untrusted segment imports are not supported. Private templates originate solely in checked guest evaluation. Exact memo uses a canonical-state fingerprint as a filter and full State equality before use. VFR uses entry PC and sorted footprint shape, hashes exact typed entry values, then rechecks each value and all structural guards. Injected constant-hash tests exercise collision rejection. Context, fuel, intrinsic termination, output capacity and distance to intervention are checked before application. A fingerprint is never an authorization.

The final patch includes all actually written locations, including original no-ops; read-before-write footprints include dynamic addresses, selected/conservatively read operands, resolved memory cells and tape cursor. Applying the patch is independent of branch-specific old values and output prefixes. Step and fuel are normalized against the actual entry. Unwritten locations are preserved. A history span retains its entry, final root and immutable template by Arc, so cache eviction cannot invalidate replay. The history runner prevalidates scheduled interventions, never skips their boundaries, records explicit edit boundaries and retains the last committed prefix on a host limit. Seeking inside a span applies relative effects, without reevaluating guest opcodes.

## Cache policy

Off, exact, fixed VFR and adaptive VFR are distinct policies. The VFR index groups fingerprints by sorted shape under entry PC. Candidates are prioritized by length, then insertion ID. Record count, logical cache bytes, shapes per PC, hash bucket size and adaptive site count are bounded. FIFO eviction is deterministic. Shape/bucket pressure can decline insertion. Adaptive sites use hit/miss and evaluated/skipped counters, record byte counts, reduce segment cap on low hit rates, periodically resume probes, and grow cap on hit streaks. No timing-dependent semantic decisions.

The logical retained-byte charge is conservative for tracked template/index payloads, not an allocator or RSS bound. History limits separately charge retained root estimates and templates (even shared templates), so budget rejection can be conservative. Cache and history operations may allocate temporary data before budget checks. The compact history API is separate from the C and D baselines; persistent archive identity, content-addressed history integration and independent imported-template validation remain future work.

## Conditional correctness argument

Induct over logical instruction index in a trusted recorded segment. Equal entry PC and context plus exact matching on every read-before-write cell imply each subsequent read equals its original value, either directly or through an earlier equal write. Dynamic addresses and cursor reads follow the same condition. Deterministic opcode semantics then give equal effects, next PC and intrinsic status. All untouched cells remain from the new branch. Fuel and intervention guards ensure no early boundary is skipped; final fuel-dependent status is normalized. Full template expansion reconstructs intermediate states using the new entry. This is the specification's model argument, not a proof of Rust refinement. Implementation evidence is differential and adversarial testing.

## Development experiment

The 1000-fork fixture is run separately for each of three real workloads (arithmetic, heap load/store, conditional branching), with a shared four-instruction prefix, differing irrelevant register, and identical dependency footprint. The six modes are fresh reference, checkpointed reference, optimized cache off, whole-state memo, fixed VFR and adaptive VFR. All compare complete final state; optimized modes retain identical compact spans per fork, dropping after validation, and expand the last fork outside the timed interval. Reference modes construct full snapshot traces. Cold cache setup of the first segment is included; compilation, checkpoint and root import are excluded. Timings are illustrative single CI executions, not a general scientific speed claim. Compare optimized off against VFR for identical trace representation. Full trace retention and expansion costs, RSS, dense/no-reuse timings, randomized run order, repetitions, segment cap sweep, prior art and formal refinement belong to subsequent campaigns.

Raw observed rows are in research/f5-fork-experiment-49668474986.json. No novelty or universal performance claim.

## Which baseline the speedups use

The published 17–23x figures compare VFR with this VM's own uncached mode, which isolates the effect of the cache. In 1.0.0 that mode was also 5–8 times slower than the reference interpreter, mainly because of trie depth, so the figures overstated the gain over simply re-running the program. The same fixture (1000 forks, one 2-core Linux machine, Rust 1.100.1, median of three runs, milliseconds):

| Workload | Reference | Uncached, 1.0.0 | VFR, 1.0.0 | Uncached, 1.0.1 | VFR, 1.0.1 |
|---|---:|---:|---:|---:|---:|
| arithmetic | 71 | 541 | 13.8 | 105 | 2.5 |
| memory | 90 | 615 | 16.4 | 105 | 2.7 |
| branching | 71 | 370 | 10.7 | 89 | 2.1 |

Reference mode keeps full snapshots and the others keep compact spans, so this is not a matched-history comparison. The fixture is also favorable: forks differ only in a register the program never reads. Programs whose forks change values that are read reuse less or nothing.
