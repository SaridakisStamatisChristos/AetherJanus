# Mutation harness failure

Initial reference metadata proof returned 4 verified, 0 errors (two actual bodies and two derived Clone obligations). The mutation lookup counted identical text in the contract and body, so fail-closed harness rejected it before invoking the mutant proof. Fix scopes mutation replacement to the executable body only; positive contracts and actual Rust unchanged. No completed mutation gate claimed until rerun.
