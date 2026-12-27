# ADR 0002 — Native persistent state and content-addressed histories

The original snapshot and checkpoint/delta paths remain baselines. janus-store uses bounded-depth binary Arc radix tries for indexed registers, sparse heap and append-only indexed output. Every changed key copies at most 33 nodes; no mutable shared payload. PersistentHistory retains one root per boundary, canonical SHA-256 history ID over parent, state identity and event; a lookup must also compare exact parent, event and materialized state. Hash collisions reject the operation rather than conflate objects.

GC marks ancestry from branch heads and explicit pins. Branch handles never recycle; object handles require pinning or branch retention across GC. Detached State copies remain usable independently. Budget charges include allocated path copies conservatively (even transient nodes); GC recalculates retained estimate. Accounting counts reachable shared Arc allocations once, with estimated map overhead, not RSS. Branch and pin metadata are separately count bounded. Temporary allocation during derivation may exceed retained budget; not a hard memory sandbox. The current bridge materializes states and scans snapshots; no runtime superiority is claimed. Campaign E must remove those costs from the hot path and verify independent evaluation.

Portable identifiers do not yet imply an archive decoder or full semantic import validator (J). State and event hashes are domain separated and exact comparison is required before object deduplication.

D5 sparse-write fixture uses 4096 i64 registers and 256 successive writes to register zero followed by HALT, comparing equivalent final state against the snapshot oracle. It reports retained estimated persistent storage and actual snapshot payload capacity bytes, excluding process RSS, program/tape storage, temporary buffers and the reference trace's event allocations. This is a conservative logical-storage comparison on one workload, not a general memory or speed claim.

## Amendment, 1.0.1: tries as deep as their keys

Tries originally always had 32 levels, so changing one of seven registers copied 33 nodes. A trie now has only the levels its largest key needs and grows when a larger key arrives; the old root becomes the low child of each new level, so earlier roots stay valid and shared. The 33-node figure remains the upper bound. State identity, digests, archives and certificates do not depend on trie shape and are unchanged. On the D5 fixture, retained logical storage falls from 806,520 to 619,432 bytes.
