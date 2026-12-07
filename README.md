# RustMath (`rustmath`) — `v1.4.0`

An offline, deterministic symbolic mathematics solver written in Rust, designed
to produce step-by-step solutions where **every step carries a machine-verified
obligation**.

## `v1.4.0` Release Overview

- **Structured Verified `StepDetail` & Recursive Substeps** — normative
  `StepDetail` (`Calculations`, `DomainGuards`, `SubProof`, `CaseSplit`,
  `RootChecks`, `SignChart`) and `Step.substeps` wired end-to-end across
  `math-core`, independent `verify/detail/` checkers, `math-steps`, and frozen
  `math-ffi` DTO v2 payloads, with scalar TCB gates and Kani proofs covering
  conclusions, opaque guards, and depth caps.
- **Textbook-Grade M1 Algebra (Zero No-Ops & 4-Method Quadratics)** —
  `to_expr_for_solve` preserves reducible and negative-denominator integer
  fractions (`-6/8 → -3/4`, `6/(-8) → -3/4`, `(-6)/(-8) → 3/4`), arithmetic
  chains compute LCMs and multi-fraction products without visual no-ops, linear
  equations execute textbook distributive/transposition/scaling steps without
  silent pre-canonicalization, and quadratics support **4 independently verified
  methods** (`QuadraticFactoring` with `CaseSplit(ZeroProduct)` + `FactorBranch`
  subproofs, `QuadraticFormula` with `a/b/c`/`D`/`x₁,x₂` calculation chains,
  `QuadraticVieta`, and `QuadraticCompletingSquare`).
- **M1 Steps-First Real-World QA Gate (`100%` M1 Coverage)** — **125 active
  clean-room cases** (`0` xfails, **18/18 M1 subtopics** covered in
  [docs/TOPIC-COVERAGE.md](docs/TOPIC-COVERAGE.md)), **153/153** multi-method
  SymPy 1.14.0 agreement (`realworld_oracle`), **20 RU+EN `insta` golden
  walkthroughs**, recursive AST witness/no-op/variable-leak matchers, and 5 new
  M1 textbook `seedgen` families.
- **Presentation-Only Display AST (`display_ast`) & Lossless 2D UI Rendering** —
  22-variant tagged `DisplayNodeKind` IR in `math-core`, paired with Compose
  Multiplatform `DisplayFormulaView`, `TextSpansView`, Progressive Disclosure
  step accordions, `AppPersistence` v5, and **100/100** non-degenerate RU/EN
  "Why?" theory cards.
- **Redesigned 2D Formula Editor & 3-Sheet Keyboard (Compose Multiplatform)** —
  structured AST v2 editor (`Sup`/`Sub`, unified `Root`/`IntegralNode`, `Binom`,
  `MatrixNode`, prefix heads `FuncHead`/`DerivHead`/`LimitHead`/`SigmaHead`)
  with 3-pass mathematical layout, fluid and ghost parentheses, `CaretMap`
  Voronoi hit-testing, balanced selection handles, atomic `MoveRange`
  drag-and-drop, smart undo/paste, hardware keyboard support, and a 3-sheet
  keyboard (`123`/`ƒ`/`abc`).
- **Formal TCB Hardening (Kani / CBMC)** — bounded model-checking proofs scoped
  to the compact `math-core` Trusted Computing Base (`Expr::Ord`, parser depth
  budgets, `Domain`/`Interval` lattice, and `verify` obligation/detail/conclusion
  soundness gates). See [docs/VERIFICATION-KANI.md](docs/VERIFICATION-KANI.md).

- **60 solving methods** across arithmetic, algebra, calculus, and advanced
  topics (M1–M4), backed by **100 declarative rules** and **100 verified "Why?"
  theory cards** — one card per built-in rule.
- **244 live RU/EN explanation keys** with a strict `ARGn` arity audit: both
  locales are non-empty, placeholder sets match exactly, and every rule's
  declared arity equals its `explain_args` length.
- **Precedence-aware `Expr::Display`** with a **303-case golden corpus**:
  subtraction instead of `+ -`, parenthesized additive factors such as
  `(x - 3)(x - 2)`, safe juxtaposition, and parser round-trip safety.
- **Textbook-grade intermediate step depth** across all M1–M4 solvers:
  coefficient and discriminant identification, formula substitution,
  common-denominator fraction rewrites, inequality sign charts, system
  elimination, calculus rewrites, and M4 certificate steps.
- **5,136-problem offline differential oracle** against SymPy 1.14.0 at **100%
  agreement**: **3,790** stratified M5 cases plus **1,346** M1–M4 and seedgen
  cases, with **0 unexplained disagreements**.
- **10,000,000-execution parser and keyboard-protocol fuzzing campaign**
  (`fuzz/` plus a **545-input regression corpus**) with **0 panics**,
  **0 overflows**, and **0 resource-budget bypasses**; also **70,000** M4 fuzz
  cases, **10,000** M3 integrand checks, and **1,500+** metamorphic property
  comparisons across all 58 methods.
- **`make seedgen-audit`**: **58/58** methods hit, **98.2%** mutation kill rate,
  **0 open gaps**, and an immutable `T0..T8` difficulty ladder.
- **Zero Python in the runtime**, `#![forbid(unsafe_code)]`, and a **Compose
  Multiplatform Android/Desktop UI** with localized "Why?" cards, smart
  parentheses, and alternative answer forms.

## Core Principles

- **100% Rust math engine** — zero Python in the runtime or Android release
  build, zero network calls, zero telemetry.
- **Verified steps only** — every rewrite step carries a formal `Obligation`
  checked by an independent `verify` pass. Unverified steps are never emitted;
  steps verified only numerically are explicitly tagged `Confidence::Numeric`.
- **Byte-for-byte determinism** — identical input always yields identical output
  regardless of rule order, threading, or locale.
- **Data-driven rule engine** — mathematical rewrite rules are declarative YAML
  specifications with mandatory positive, negative, and domain-boundary tests.
- **Zero library panics** — zero `unwrap`/`expect`/`panic` in library crates;
  unsupported inputs return `Unsupported` with a clear reason.

## Workspace Architecture

```text
crates/
  math-core/     # IR, keyboard parser, canonical forms, rule engine, verify, CLI,
                 # precedence-aware Display, parser fuzz regression corpus
  math-steps/    # Didactics: step cards, theory cards, alternative methods,
                 # RU/EN catalog (explanations.json, theory_cards.json)
  math-ffi/      # Thin DTO bridge, zero math logic
  math-oracle/   # Dev-only offline SymPy 1.14.0 differential harness (never shipped)
app/             # Compose Multiplatform frontend (Android + Desktop)
fuzz/            # Dev-only parser and keyboard-protocol fuzz harness (not in runtime workspace)
docs/            # Architecture, rule DSL, plan, known gaps, license decision
tools/ci/        # Local-first CI quality and modularity checks
tools/seedgen/   # Deterministic difficulty-ladder QA and audit tool
```

## Local Development & CI

```bash
make help            # list available local targets
make ci              # full local quality gate (fmt, clippy, modularity, tests)
make kani            # Kani bounded model checking on the math-core TCB
make modularity      # file LOC caps, panic/unsafe bans, crate boundaries
make oracle          # offline SymPy 1.14.0 differential corpus
make seedgen-audit   # coverage, mutation kill rate, and routing invariants
```

See [ROADMAP.md](ROADMAP.md) for milestone criteria and
[CHANGELOG.md](CHANGELOG.md) for release history.

## License

Licensed under the [GNU General Public License v3.0](LICENSE). See
`docs/LICENSE-DECISION.md` for dependency licensing rationale.
