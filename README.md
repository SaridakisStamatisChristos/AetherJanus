# AetherJanus

Compute not only what is, but what could have been.

Native Rust counterfactual computing kernel, CPU-only. Work in progress, not a release. The v1.0 specification governs semantic behavior. No unrestricted host calls.

Current tranche: typed bytecode, verification, canonical program identity, reference execution and initial CLI. See docs/CONTINUATION.md for evidence and outstanding gates.

```sh
cargo test --workspace
cargo run -p janus-cli -- validate examples/assertion.json
cargo run -p janus-cli -- run examples/assertion.json 10
```

The initial CLI is a development interface, not the final archive-oriented CLI. License decision pending.
