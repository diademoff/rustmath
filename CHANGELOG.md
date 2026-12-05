# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.4.0] - 2026-12-06

Milestone 4 Rust core: advanced topics and differential equations (complex
numbers, combinatorics, matrices and vectors, finite sums and series, conics,
function properties with graph sampling, and first/second-order ODEs), with a
353-case offline SymPy 1.14.0 differential gate, M4 Criterion budgets, and the
additive `allow_complex` transition from the M1-M3 `complex_roots: M4` gate.

### Added
- Complex engine: exact rectangular arithmetic, `Re`/`Im`/`Conj`/`Arg`,
  special-angle polar/exponential certificates, and factorable complex
  polynomial roots over `C`.
- Combinatorics engine: bounded `factorial`, `choose`, `perm` and binomial
  expansion over the exact integer type.
- Matrix/vector engine: exact entry-wise arithmetic, determinant, inverse,
  rank, characteristic polynomial, eigenpairs for degree-`<= 2` characteristic
  factors, and vector dot/cross/norm.
- Sums/series engine: closed-form finite sums, telescoping and geometric sums,
  a convergence battery, and power-series radius plus endpoint-checked interval.
- Conic engine: `(\delta, \Delta)` invariant classification, completing the
  square, exact rotation handling, and center/foci/vertices/eccentricity/
  asymptotes/directrices extraction.
- Function-analysis engine: domain, intercepts, parity, asymptotes,
  critical/inflection points, extrema, and deterministic fixed-point graph
  sampling within `MAX_GRAPH_SAMPLES`.
- ODE engine: first-order separable/linear/Bernoulli/homogeneous/exact forms,
  constant-coefficient second-order equations with polynomial/exp/trig
  right-hand sides, initial-value application, and singular/excluded-value
  bookkeeping.
- Independent M4 verifier modules (`verify/{complex,comb,matrix,series,conic,
  func,ode}_verify*.rs`) and the 24 M4 YAML rules across seven packs.
- `math-oracle` M4 wire encoding for sums, matrices, determinants, function
  calls, combinatorics/complex functions and every M4 answer shape, plus a new
  `oracle_m4.py` symbolic comparator.
- 353-case M4 differential corpus (`complex` 49, `combinatorics` 53,
  `matrices_vectors` 63, `sums_series` 40, `conics` 41, `function_properties`
  42, `odes` 65) and the `m4_oracle` test gate (`>= 280` cases, `>= 40`/topic,
  `>= 98%` agreement, zero unexplained disagreements).
- `crates/math-core/benches/m4_budgets.rs` with representative M4 Criterion
  benchmarks and explicit `<= 30 ms` p99 budgets across all seven topics.
- `docs/RULES.md` now documents the 24 M4 rules; `docs/known-gaps.md` records
  the exact M4 non-goal reason strings; M1-M3 and seedgen oracle gates remain
  green.

### Changed
- `allow_complex` (CLI `--complex`) is now an additive behavioral transition:
  complex polynomial roots are returned instead of the former
  `complex_roots: M4` gate. `--polar` implies complex polar form without
  requiring `--complex`.

### Verified
- `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets --
  -D warnings`, `./tools/ci/check_modularity.sh`, `cargo test --workspace`,
  `cargo test -p math-oracle` (**M1 101/101, M2 412/412, M3 260/260,
  M4 353/353, seedgen 220/220 — zero unexplained disagreements**), and
  `cargo bench -p math-core --no-run` with M4 p99 budgets below `30 ms`.

## [0.3.0] - 2026-12-05

Milestone 3 Rust core: verified single-variable calculus (trigonometry,
derivatives, limits, indefinite/definite/improper/iterated integrals and area
under curves) with strict `Confidence::Numeric` honesty, a 10,000-integrand
fuzz & 2,400-mutation soundness gate, and 100% offline SymPy 1.14.0 agreement.

### Added
- Exact trigonometric, inverse-trigonometric, hyperbolic, degree and `sign`
  canonicalization across all 16 special quadrant angles, preserving poles and
  never applying domain-dropping folds.
- Independent M3 verifier (`verify/{diff,trig_equiv,trig_equiv_angles,domain_check_m3,numeric_eval,numeric_interval,numeric_scan,limit_infinity,calc_verify}.rs`):
  symbolic differentiation, exact circular/hyperbolic identity reduction,
  adaptive Gauss-Legendre quadrature, Sturm + IVT interior-singularity scanner,
  strict symbolic-only `Confidence::Proved` gating and `FalseProvedDowngrade`
  enforcement.
- Symbolic differentiation engine (1st..6th order, `derivation_diff`,
  `derivation_prime`, `derivation2_prime`, `--deriv-order`, logarithmic
  differentiation for `x^x`, exact `|x|` domain guard).
- Limits engine: direct domain-safe evaluation, algebraic factoring &
  rationalization, formal Taylor series expansion, exact L'Hopital rounds,
  asymptotic leading-term analysis at `±∞`, one-sided poles and `DoesNotExist`.
- Indefinite integration engine: table + linearity, linear & general
  u-substitution, LIATE integration by parts (including cyclic `e^(ax)*sin/cos`
  and trig powers), exact rational partial fractions (distinct/repeated linear
  and irreducible quadratics for both positive and negative discriminants),
  and deterministic `C`/`C1`/`C2` constant collision avoidance.
- Definite, improper, `EvalBar`, rectangular iterated double integrals and
  geometric area under curves (`--area` / `area_mode`, exact polynomial/surd
  and trig zero splitting).
- CLI `--area` and `--deriv-order <N>` flags, structured M3 JSON AST encoding,
  RU/EN localized `confidence_label` badges in `math-steps` (`Numerically
  checked` / `Проверено численно`, never claiming proof for `Numeric`), and
  backward-compatible M3 DTOs in `math-ffi`.
- Flagship soundness gate: 10,000 deterministic randomized integrands (**0
  panics**, **0 false `Confidence::Proved`** labels, 98.9% symbolically proved)
  and 2,400 categorized adversarial mutations + 50 interior-pole FTC attacks
  rejected at 100%.
- 260-case M3 calculus corpus and offline SymPy 1.14.0 comparator
  (`crates/math-oracle`), plus 5 M3 latency budgets (`325–611 µs` p99 vs `30 ms`
  limit; release binary peak RSS `5.73 MiB`).
- `docs/RULES.md` updated for all 72 built-in YAML rules across 14 packs and
  `docs/known-gaps.md` updated with M3 oracle results and scope boundaries.

### Verified
- `make ci` (0 clippy warnings, 0 modularity warnings, 2,347 workspace tests),
  `make oracle` (**M1 101/101, M2 412/412, M3 260/260 — 773/773 = 100%**
  SymPy 1.14.0 agreement, zero unexplained disagreements), `make bench`, and
  `make deny` all pass locally.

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
