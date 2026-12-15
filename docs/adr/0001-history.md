# ADR 0001 — Reference history arena

Campaign C uses a private append-only arena, one parent per boundary, independent branch heads, reversible register/heap/scalar/output deltas and configurable checkpoints. Explicit intervention nodes do not consume fuel; before/after selectors choose first/last node at a logical step. An ambiguous step-only lookup fails. No-op edits remain explicit events. Edits are validated before commit; schedules are prevalidated and unreachable edits are distinct from guest faults.

Node/branch IDs are local to the History instance. Portable content-addressed IDs, collision-safe deduplication, garbage collection and persistent state roots are campaign D, not claimed here. The reference Machine remains an independent snapshot oracle. State views returned to callers are detached owned copies; changing a copy cannot change retained history.

Logical resource accounting is conservative but not an RSS bound. No performance claim: hashing and full state clones are deliberate reference implementation costs. A failed operation leaves its current boundary unchanged; run returns the last committed head on operational interruption.
