# Verification coverage

1/60 subcampaigns IMPLEMENTATION_VERIFIED (M1.4 representative arithmetic helpers), 0/60 QUALIFIED. Exactly two actual optimized VM functions verified over complete signed and unsigned 64-bit operand domains, on bacd8ced39d71005dace5920120a1c0007fe1774. No dispatch or full instruction refinement credited. Full denominator remains open. Initial strict regression failed rustfmt ordering; correction a294404ede8671db239ebb3ec6d67a1696f82aca; subsequent qualification pending. Historical strict run 49788258386 succeeded 6/6 jobs.

Corrected source a294404ede8671db239ebb3ec6d67a1696f82aca: 2 production bodies reverified, both mutants rejected, strict regression success (run 49797618575). Eight bodies submitted for next revision; do not credit until evidence.
