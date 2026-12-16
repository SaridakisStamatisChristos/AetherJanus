# Signed-left-shift proof obligation

The repaired translation verified 36 obligations, with one unproved postcondition at the optimized signed left shift. The executable casts i64 to u64, shifts, and casts back; the specification uses signed shift directly. Added a checked bit-vector identity for those representations, with valid shift-count premise; no executable code, precondition or postcondition changed. Full proof and mutation qualification pending.
