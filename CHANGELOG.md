# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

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
