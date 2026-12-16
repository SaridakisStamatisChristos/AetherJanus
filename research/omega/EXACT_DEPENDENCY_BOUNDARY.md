# Exact dependency boundary (Omega Closure)

Baseline: `389861373d9df8a24f9c4b0fe33703f7ceddd84b`.

The exact guest uses `num-bigint 0.4.6` (Cargo.lock checksum
`a5e44f723f1133c9deac646763579fdb3ac745e418f2a7af9cd0c431da1f20b9`).
The reference and optimized interpreters call the same Int::binary and Int::neg
for bigint values; rational arithmetic uses distinct Reference and Reduced
paths. Integer cancellation identities, canonical uniqueness and normalization
resource bounds were qualified at the baseline.

This candidate checks the actual bigint work-parameter routing and canonical
wire magnitude width. It adds independent bounded signed arithmetic and
multi-width magnitude tests. The mathematical semantics of num-bigint's
signed representation, conversion, equality, ordering, addition, subtraction,
multiplication, truncating division/remainder, GCD, and bit length are not yet
mechanically refined against its dependency bodies. Tests do not discharge
these obligations. The lockfile and dependency boundary are included in the
proof manifest, not treated as an application axiom.

Whole-state equivalence requires the representation, arithmetic, and
resource contracts to be proved or explicitly retained in a declared trusted
dependency base. This candidate does not silently enlarge that base.
