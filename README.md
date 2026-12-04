# RustMath (`rustmath`)

An offline, deterministic symbolic mathematics solver written in Rust, designed to produce step-by-step solutions where **every step carries a machine-verified obligation**.

## Core Principles

- **100% Rust math engine** — zero Python in the runtime or mobile release builds, zero network calls, zero telemetry.
- **Verified steps only** — every rewrite step carries a formal `Obligation` checked by an independent `verify` pass. Unverified steps are never emitted; steps verified only numerically are explicitly tagged `Confidence::Numeric`.
- **Byte-for-byte determinism** — identical input always yields identical output regardless of rule order, threading, or locale.
- **Data-driven rule engine** — mathematical rewrite rules are declarative YAML specifications with mandatory positive, negative, and domain-boundary tests.
- **Zero library panics** — `#![forbid(unsafe_code)]`, zero `unwrap`/`expect`/`panic` in library crates; unsupported inputs return `Unsupported` with a clear reason.

## Workspace Architecture

```text
crates/
  math-core/     # IR (143 node types), keyboard parser, canonical forms, rule engine, verify, CLI
  math-steps/    # Didactics: rule -> step card, alternative methods, RU/EN templates (explanations.json)
  math-ffi/      # Thin Flutter FFI bridge (flutter_rust_bridge), zero math logic
  math-oracle/   # Dev-only offline SymPy differential testing bridge (never shipped in app)
app/             # Flutter frontend
docs/            # Architecture, rule DSL plan, rule catalog, known oracle gaps, license decision
tools/ci/        # Local-first CI quality and modularity checks
```

## Local Development & CI

```bash
make help        # list available local targets
make ci          # run full local quality gate (fmt, clippy, modularity, tests)
make modularity  # check file LOC caps, panic/unsafe bans, crate boundaries
```

See [ROADMAP.md](ROADMAP.md) for milestone criteria and [CHANGELOG.md](CHANGELOG.md) for release history.

## License

Licensed under the [GNU General Public License v3.0](LICENSE). See `docs/LICENSE-DECISION.md` for dependency licensing rationale.
