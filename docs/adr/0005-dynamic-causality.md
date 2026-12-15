# ADR 0005 — Dynamic causality and checked timeline analysis

Campaign G uses reference-checked timelines. Adapters accept reference snapshots, reversible-delta branches, content-addressed persistent branches, and expanded compact VFR histories. Each supplied guest event and resulting state is compared exactly to the reference transition; intervention batches are canonicalized and replayed through typed reference edits. A detached import root is structurally validated, not a proof of its reachability from an earlier root. Delta/persistent adapters describe the retained branch, not unrecorded schedules or discarded run errors.

## Provenance

A DDG node is local to a checked timeline. Every write, including a no-op, makes a fresh value version. Reads point to the latest version or lazy initial origin; sparse default cells have explicit origins. Interventions create their own origin and value-version nodes. Guest event nodes carry logical boundary, PC and event index. Ordered access metadata distinguishes data, effective-address and control dependencies. Tape reads depend on cursor version and the tape entry (including absent entries), outputs depend on the emitting event and previous output, and a cumulative control token includes branch decisions and potential trapping instruction outcomes. Initial fuel, initial status/PC/step, and terminal outcome are represented explicitly. Final-cell observations also depend conservatively on termination; absent output depends on terminal outcome and the preceding output chain.

Backward slices are iterative and deterministic; dependencies always point to earlier nodes. The cumulative control rule intentionally overapproximates dependencies, including potential faults. It does not claim minimal explanations, precise postdominator scoping, global independence or formal implementation refinement. Initial origins in an imported suffix represent values at that suffix boundary. Missing events on alternative paths are not evidence of independence.

## Comparisons and trials

Content-prefix comparison uses exact program, tape, initial snapshot and ordered event/edit equality. Deterministic reference validation then establishes aligned states for the common prefix. Final differences use exact typed register, sparse heap, cursor, scalar and position-aligned output comparisons. Same program with different tapes is comparable but has no shared logical root. Different programs are rejected rather than treating unlike schemas as aligned. Delta/persistent arenas expose actual latest shared ancestor separately: equal content across independently created nodes is not necessarily shared arena ancestry.

Necessity reports changed/unchanged only for a declared baseline and alternative schedule under the same fixed machine/root. Sufficiency reports satisfied/not satisfied for the named schedule and specified observation. Unreachable schedules or resource interruption (including root allocation limit) yield Unknown, not a negative causal finding. Completed terminal faults are valid observations; a partial trace is not a completed causal trial. No pruning of finite search is authorized by dynamic slices alone.

## Limits

Event, graph-node, graph-edge and conservative logical-byte limits bound analysis. Timeline replay preserves a valid prefix on resource errors. Graph building may refuse an oversized input; graph and timeline limits are not RSS limits. Reference checking is eager and expands compact spans; delta reconstruction can be expensive, and no sublinear provenance performance claim is made. Archive integration and portable proof/identity validation remain J/I. Full scientific qualification and formal refinement remain L/K.

Tests include no-op versions, intervention overwrite, dynamic addresses, default heap origins, tape fault/ordering, terminal/fuel dependencies, exact shared ancestry, same-program different-tape comparison, alternate-path necessity, root-budget unknown, corrupted trace rejection and 256 seeded reference/compact history and graph comparisons.
