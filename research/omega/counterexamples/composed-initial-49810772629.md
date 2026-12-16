# Composed proof first attempt

Rustfmt required three formatting changes. Verus rejected four automatically generated BinaryOp enum projection helpers because the enum visibility was pub(crate), not pub. This is a verifier translation visibility issue; generated enum visibility is widened only in the verification output, not production declarations, bodies or contracts. Initial raw logs retained. No proof credit until successful rerun.
