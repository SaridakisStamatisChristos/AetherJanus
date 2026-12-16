# K4/K5 advanced research kernel

Branch: research/symbolic-formal-kernel, forked from qualified integration checkpoint 9ee50b16e3d2c2bf3c209cd365c642bbebbebfeb. The earlier kernel and native enumerator remain unchanged. No promotion or release.

## K4 bounded SMT backend

The Rust encoder emits SSA equalities for all fixed-width v1 instructions. Boolean values are canonical BV64 0/1; signed comparisons and shifts use signed BV operators; checked arithmetic uses explicit 128-bit extension, zero divisor and signed MIN/-1 checks. PC, terminal status, logical step and fuel preserve the reference fault precedence; terminal states stutter. Heap uses total arrays with the declared default and address guards, tape arrays preserve channel and type mismatch, output uses relative length/channel/value arrays. Edits are applied only on their declared running boundaries; unreached selected edits exclude acceptance. No-change is exempt. Cost and rank use mathematical integers. All postfix predicates are translated. v2 exact types are explicitly unsupported; native finite search remains available. Default bound is 128 fuel, hard limit 256, 256 instructions, 128 registers/domains, 32 choices/domain, 4096 initial sparse heap entries, 256 tape/output entries, 16 MiB default SMT-LIB budget. These are host caps, not guest faults.

```sh
cargo build --release --locked -p janus-cli -p janus-cert --bins
python -m pip install z3-solver==4.13.3.0
python python/janus_symbolic.py examples/assertion-problem.json --janus target/release/janus --certificate witness.jcert
target/release/janus-verify witness.jcert
```

The Python adapter uses optional Z3 Optimize for a lexicographic proposal. `symbolic-export` emits constraints, `symbolic-check` independently reference-replays candidate indices and optionally emits a standard Witness certificate verified by the independent checker before publication. The solver is outside the trusted kernel; its SAT result does not alone establish witness validity, and reported optimum/UNSAT never establishes certified optimum or infeasibility. UNSAT, timeout, malformed/rejected model, missing solver or unsupported encoding yield Unknown. Exact exhaustive solver and complete independent certificates are still available through native search. LRAT/CNF refinement and checked symbolic UNSAT leaves are future work. No new required Rust dependency.

Diagnostic `symbolic-execution` emits all assignments with explicit eligible/accepted predicates and terminal state; `symbolic-state --choices FILE` emits an independently replayed snapshot. These are testing interfaces, not proof shortcuts. `research/symbolic_qualification.py` enumerates 102 bounded fixtures (3221 assignments) across checked signed/unsigned arithmetic, bit operations, control, late edits, heap, tape, outputs, faults and selected goals; first run 49782728820 succeeded, including independent Witness certificate and unchecked UNSAT=Unknown. Expanded terminal-state checks were added subsequently and ran successfully in the Python step of 49783335610; final strict formatting/CI remains to be reconciled. This is bounded empirical encoding qualification, not a proof of symbolic completeness for every supported program.

## K5 Lean model

`formal/Janus.lean` checks abstract read-before-write footprints, conditional locality-based trace substitution, touched and untouched final patch correspondence, functional fork isolation, adjacent rank coverage/disjointness and finite search soundness. A separate concrete natural-number register/control fragment discharges locality, determinism and progress and derives concrete trace reuse. The actual Lean 4.19.0 checker ran on 49782728820 (abstract model) and 49783427131 (extended model); both formal jobs succeeded. No sorry/admit or target-specific axioms. Lean standard logical axioms propext, Classical.choice and Quot.sound are printed where used. Finite-search, concrete determinism and concrete progress theorems use no axioms. Lean archive observed SHA256 6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe.

```sh
lean -DwarningAsError=true formal/Janus.lean
```

The abstract footprint theorem assumes locality of the transition relation; the concrete fragment proves locality only for its simple operations. Neither proves full Rust dispatch, fixed-width arithmetic, dynamic addresses, output, resource accounting, persistent trie implementation, certificate parser, or SMT encoding. Whole-implementation refinement is not complete. The model's progress theorem is total for its own fragment and must not be presented as the complete typed guest's progress-or-fault theorem. K5 partial: mechanically checked model properties, implementation refinement open. K4 partial until final qualification and checked UNSAT if desired. Keep all earlier evidence; no claim of general solver superiority.
