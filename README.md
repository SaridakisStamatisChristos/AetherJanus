# AetherJanus

Compute not only what is, but what could have been.

AetherJanus runs small typed programs, records every step, and lets you fork a run, change a value and see what would have happened. Given a goal, it finds the cheapest change that reaches it and writes a certificate that a separate checker verifies without trusting the search.

Native Rust, CPU only, no host calls from guest programs. Version 1.0.1; see [CHANGELOG.md](CHANGELOG.md). Guest programs use Janus's own instruction set: it does not analyze Rust, Python or machine code.

`main` holds the full kernel with exact guest arithmetic, independent certificates and scientific qualification. Mechanical verification of the implementation is research in progress on the `research/omega-mechanical-verification` branch and is not part of `main`.

## Local quickstart

Build and test with the pinned Rust toolchain (1.100.1, selected automatically by rustup):

```sh
cargo build --locked -p janus-cli
cargo test --workspace --locked
cargo run --locked -p janus-cli -- validate examples/assertion.json
```

Use the installed `janus` executable (or substitute `cargo run --locked -p janus-cli --`):

```sh
janus run examples/assertion.json --fuel 10 --out run.janus
janus fork run.janus --branch main --step 2 --name alternative
janus edit run.janus --branch alternative --set r1:i64:11
janus resume run.janus --branch alternative --engine vfr
janus inspect run.janus --branch alternative --step 2 --boundary after_intervention
janus compare run.janus --left main --right alternative --json
janus explain run.janus --branch alternative --observe reg:2 --json
janus solve examples/assertion-problem.json --engine vfr --workers 1 --certificate proof.jcert
janus verify examples/assertion-problem.json proof.jcert
janus-verify proof.jcert --expect-digest <problem_digest>   # standalone checker
janus archive attach run.janus proof.jcert
janus archive verify run.janus --full
janus bench --suite localized --seed 42 --output results.json
```

`janus --help` lists every command, option and exit code.

Main remains AssertFailed at step 4, fuel 6; alternative Halts at step 5, fuel 5. The certified repair has cost 1 and canonical rank 2. New output files must not already exist. Edit, fork and resume are locked transactions. Optional initial file: `{"registers":[{"i64":"0"},{"i64":"0"},{"bool":false}],"heap":{}}`; optional tape file: JSON array of `{"channel":0,"value":{"i64":"7"}}` items. See [archive/interface ADR](docs/adr/0007-portable-archive-interfaces.md) for wire and crash-recovery semantics, and [certificate ADR](docs/adr/0006-independent-certificates.md) for exact proof encoding.

CLI exit codes: 0 successful operation, 2 malformed request, 3 host/resource failure, 4 verification failure, 5 incomplete search/verification, 6 feasible not proven, 7 optional fail-on-guest-fault. Diagnostics are JSON on stderr; reports are JSON on stdout (legacy validate without --json prints the digest). Parallel search accepts 1–64 workers. With multiple workers the deterministic rank-batch engine uses reference replay or worker-local VFR, rather than the serial best-first traversal. Complete results agree in canonical (cost, rank); no speedup is promised.

### Symbolic certificates

`solve` proves its answer by accounting for every candidate. For fixed-width programs, `symbolic-prove` can instead prove a statement about all candidates at once, using a propositional proof that the checker validates against a formula it rebuilds itself:

```sh
janus symbolic-prove PROBLEM --certificate none.jcert                         # no repair exists
janus symbolic-prove PROBLEM --choices choices.json --certificate best.jcert  # this repair is cheapest
janus-verify best.jcert
```

`choices.json` is one option index per domain, such as `[2]` for examples/assertion-problem.json. Without `--choices`, a problem that does have a repair reports Unknown. Exact `bigint` and `rational` programs, and problems beyond the size limits, also report Unknown. See [certified refinement](docs/CERTIFIED_REFINEMENT.md).

### Python

With `python/` on PYTHONPATH, use the built CLI:

```python
from aetherjanus import Client
j = Client("target/debug/janus")
print(j.inspect("run.janus", branch="alternative").state)
```

For the optional native in-process interface, build the independently locked extension:

```sh
cargo build --locked --manifest-path bindings/python-native/Cargo.toml
```

Copy the resulting shared library from `bindings/python-native/target/debug` to `python/_aetherjanus_native` plus the Python interpreter's `sysconfig.get_config_var("EXT_SUFFIX")` (Linux source lib_aetherjanus_native.so, macOS lib_aetherjanus_native.dylib, Windows _aetherjanus_native.dll). Then use `Client(native=True)`. The native call releases the GIL. The subprocess client requires no extension. CI tests both paths.

Recovery: verify the original archive with `janus archive verify FILE --full`; only after confirming that no writer is active, remove a stale sibling lock or incomplete temp file. Never delete the only valid archive. Atomic rename is not a power-loss durability guarantee.

## Exact guest types and scientific qualification

Use `bigint` and `rational` register, heap and channel types in assembly, e.g. `const a, 340282366920938463463374607431768211456` or `const q, 1/3`. JSON values use `{"bigint":"18446744073709551616"}` and `{"rational":{"numerator":"1","denominator":"3"}}`. Exact programs use `janus-program-v2`; legacy fixed-width encodings are preserved. No implicit conversions; exact bitwise/shift and rational remainder are unsupported. Integer/rational widths, arithmetic work and dynamic payload are bounded, and host exhaustion is not a guest fault. CLI edit syntax supports `--set r0:bigint:18446744073709551616` and `--set r0:rational:1/3`.

[Reproduction guide](docs/REPRODUCIBILITY.md) · [Release status](docs/RELEASE_READINESS.md) · [Preregistered experimental protocol](research/L_PREREGISTRATION.md) · [Prior-art comparison](research/L4_PRIOR_ART.md). No claim that trace-input matching is novel; no external benchmark victory or formal verification asserted.

## License

Apache License 2.0. See [LICENSE](LICENSE).
