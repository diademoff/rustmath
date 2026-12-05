# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.2.0] - 2026-12-05

Milestone 2 Rust core: the full exact solver surface for polynomials,
transcendental equations and inequalities, single-parameter case analysis and
linear systems, backed by an independent verifier and the M2 differential
oracle.

### Added
- Polynomial engine: expansion, common-factor and difference-of-squares
  factoring, rational-root factorisation and higher-degree factorable equations
  up to `MAX_POLY_DEGREE = 8`, with exact `Q(sqrt(d))` roots.
- Powers/roots/logs simplification and rational-expression rewriting.
- M2 equation solvers: rational (denominator clearing), radical (isolate and
  square), exponential (same base), logarithmic (exponentiate), absolute-value
  case split and higher-degree polynomial roots.
- Parametric equations for `ax^2 + bx + c = 0`, `x^2 + ax + 1 = 0`,
  solve-for-variable forms and general single-parameter linear/quadratic
  templates, emitted as flat, exhaustive `Conditional` branch trees.
- Inequality engine: linear isolation with direction flip, polynomial and
  rational sign charts, absolute-value and single-step transcendental splits,
  plus single-parameter parametric case analysis.
- Linear systems: exact 2×2 and 3×3 solving through Gaussian elimination,
  substitution, elimination, Cramer's rule and matrix inversion; the primary
  method is paired with four independently verified alternatives. Under-determined
  systems report canonical `free_vars`, inconsistent systems prove
  `NoSolution`, and single-parameter systems emit verified case splits.
- Independent verifier architecture with M2 obligations: `DomainFilter`,
  `IntervalSignProof`, `ParametricCaseSplit`, `SystemEquivStep`,
  `InequalityPreserved`, `ApplyInjective` and per-branch `BranchReport`s.
- CLI `--var`, `--vars` and `--method` options with M2 JSON/text rendering,
  RU/EN didactic catalogs in `math-steps` and M2 DTOs in `math-ffi`.
- 412-case M2 differential corpus and SymPy 1.14.0 comparator
  (`crates/math-oracle`).
- Hand-verified M2 acceptance suite (31 parametric, multi-method and
  determinism tests), M2 latency budgets (`<= 30 ms` p99) and a direct
  release-binary RSS check in `make bench`.
- `docs/RULES.md` now documents all 56 built-in rules across nine packs, the 16
  predicates, the six pattern functions and the M2 kernels.

### Changed
- `make bench` builds `math-core` in release mode first, then times the binary
  directly instead of timing `cargo run`.

### Verified
- `make ci` (format, clippy, modularity, workspace tests), `make oracle`
  (**M1 101/101** and **M2 412/412**, zero unexplained disagreements) and
  `make bench` pass locally.

## [0.1.0-m1-core] - 2026-12-04

Milestone 1 Rust core: exact arithmetic, linear and quadratic equations, two
verified quadratic methods, the 143-node wire AST, headless CLI, didactics and
the dev-only SymPy oracle.

### Added
- Exact `Int`/`Rat` arithmetic, canonical `Expr` IR, 143-node `CoreNode` wire AST,
  keyboard-protocol parser, declarative YAML rule DSL and independent `verify`.
- M1 rule packs for arithmetic/fractions, linear equations and quadratic
  equations (`QuadraticFormula` + `QuadraticFactoring`, irrational `Q(sqrt(d))`
  roots, double roots, real no-solution proofs).
- `math-core` headless CLI with deterministic JSON, `math-steps` RU/EN didactics
  and the thin `math-ffi` DTO contract.
- Dev-only `math-oracle` crate: isolated `uv` environment pinned to
  `sympy==1.14.0`, a 101-case curated M1 corpus and a single-batch differential
  bridge with exact symbolic comparison.
- `criterion` M1 latency benchmarks (`typing_parse_and_canon`, `solve_linear`,
  `solve_quadratic_factorable`, `solve_quadratic_irrational`) with explicit
  p99 budget checks, plus the `make bench` peak-RSS harness.
- `docs/known-gaps.md` documenting intentional M1 scope boundaries and the
  oracle result (**0 unexplained discrepancies on the M1 corpus**).

### Verified
- `make ci`, `make oracle` (100% SymPy 1.14.0 agreement) and `make bench`
  pass locally.

## [Unreleased]

### Added
- Initial repository structure, GNU GPL v3.0 license, roadmap, and local-first CI scaffold (`Makefile`, `tools/ci/check_modularity.sh`).
- Specification suite (`docs/PLAN.md`, `docs/ARCHITECTURE.md`, `docs/LICENSE-DECISION.md`) defining the M1 YAML rule DSL, independent verification semantics, normative core contract, and 15-task M1 Rust core breakdown.
