# Roadmap

RustMath is delivered in five strictly gated milestones. A milestone closes only when every automated test, oracle differential check, performance budget, and verification criterion passes.

## Milestone 0 — Specification & Architecture (`v0.0.1-spec`)
- Complete declarative Rule YAML DSL specification (`docs/PLAN.md`).
- Detailed M1 task breakdown (<= 4 hours per task, explicit Definition of Done).
- Verification soundness & completeness risk matrix (`verify` coverage).
- Crate boundaries (`docs/ARCHITECTURE.md`) and dependency licensing (`docs/LICENSE-DECISION.md`).

## Milestone 1 — Core Skeleton Without Python (`v0.1.0`)
- **`v0.1.0-m1-core` (Rust core)**:
  - `math-core`: 143-node IR, keyboard protocol parser, exact arithmetic (`malachite` behind `math_core::num`), canonical normal form, rule engine, independent `verify`, headless CLI (`--steps --json`).
  - Rules: arithmetic simplification, linear and quadratic equations.
  - `math-steps`: step card rendering + RU/EN template loader.
  - `math-ffi`: thin FFI API contract + unit tests.
  - `math-oracle`: offline SymPy 1.14.0 differential harness.
  - Criteria: >= 500 tests, `cargo clippy -- -D warnings`, 100% `verify` pass rate, zero `unwrap`/`panic` in library crates, typing latency p99 <= 20 ms.
- **`v0.1.0` (Flutter integration)**:
  - Connect `app/` via `flutter_rust_bridge`, remove Python runtime completely, verify zero `.py` files in release builds.

## Milestone 2 — Algebra (`v0.2.0`)
- Polynomials over Q, GCD, factorization, rational expressions, powers/roots/logarithms.
- Equations: rational, irrational, exponential, logarithmic, absolute value, parametric (`ax^2 + bx + c = 0`, solve-for-variable).
- Inequalities: all classes + parametric case analysis (`x^2 > a`).
- Linear systems 2x2 and 3x3 (substitution, elimination, Cramer, Gaussian elimination, matrix inverse, parametric degenerate cases).
- Criteria: >= 98% agreement with SymPy oracle on corpus; 100% hand-verified parametric expectations.

## Milestone 3 — Calculus (`v0.3.0`)
- Limits (Taylor series, L'Hopital, equivalent infinitesimals), symbolic differentiation, indefinite/definite/improper integrals, area under curves.
- Developer QA utility `tools/seedgen`: deterministic seed-indexed difficulty ladder over `0..=i32::MAX` (power-of-10 tiers `T0..T6` covering M1–M3, `T8` stress compositions, plus log-uniform `--random`, `--range --only-interesting`, and live RU/EN step inspection via `math-core` + `math-steps`).
- Criteria: 100% steps either symbolically proved or explicitly tagged `Confidence::Numeric`; 10,000 randomized integrand numerical checks with zero false "proved" labels.

## Milestone 4 — Advanced Topics & ODEs (`v0.4.0`)
- Series, finite sums, convergence tests, radius of convergence, matrices/vectors, complex numbers, combinatorics, conic sections, function properties & graph sampling.
- ODEs: 1st-order (separable, linear, Bernoulli, homogeneous, exact), 2nd-order linear constant-coefficient (homogeneous + polynomial/exp/trig RHS), initial value problems (Cauchy), singular/excluded solutions — all verified by symbolic substitution.
- Extend `tools/seedgen` with Tier `T7` (`100_000_000..=999_999_999`) covering all M4 topics while keeping all earlier seeds `0..=99_999_999` strictly immutable.
- Criteria: 100% topic coverage; >= 10,000 fuzz cases per topic with zero panics.

## Milestone 5 — Content & Release Quality (`v1.0.0`)
- Textbook-grade intermediate step depth across all M1–M4 solvers: explicit coefficient identification, discriminant (`D = b^2 - 4ac`) and quadratic-formula substitution steps, step-by-step common-denominator fraction addition and reduction, and full intermediate rewrites for every alternative method.
- Precedence-aware human-readable expression rendering in `math-core` / `math-steps` (proper parenthesization of additive factors inside products such as `(x - 3)(x - 2)` and canonical subtraction formatting instead of `+ -`).
- Explanation catalog expanded from 1,090 to 3,020+ RU+EN keys with strict `ARGn` arity checks and original phrasing.
- "Why?" theory cards for every rule.
- Interactive didactic QA and bug-hunting sweep using `tools/seedgen` (`--random`, `--sweep`, `--only-interesting`, `--all-methods`) alongside automated `tools/screen` metric thresholds in CI, >= 5,000-problem corpus at >= 98% oracle agreement, on-device performance budgets verified.
- Pre-release verification gate (`v1.0.0`):
  - `make seedgen-audit` passing in release mode (100% method coverage, zero open known solver gaps, per-tier p99 latency budgets, and `>= 90%` mutation-gate kill rate across all answer/step mutation classes).
  - Metamorphic property-test suite across M1–M4 solvers (equation scaling and term/row reordering invariance, `A * A^-1 = I`, `d/dx(integral(f)) = f`, and variable-renaming invariance).
  - Dedicated parser and keyboard-protocol fuzzing campaign (`cargo-fuzz` over malformed and arbitrary byte inputs) with zero panics, stack overflows, or resource-budget bypasses.

## Post-v1.0 — Formal TCB Hardening (`v1.1+`)
- Bounded model checking with [Kani](https://model-checking.github.io/kani/) scoped strictly to the compact Trusted Computing Base (TCB) rather than the full rule search engine:
  - Total-order axioms (antisymmetry, transitivity) for `Ord` on `Expr` up to bounded tree depth.
  - Panic-freedom and slice/overflow safety across keyboard-protocol lexing, parsing, and budget guards on bounded input lengths.
  - `Domain` and interval/boundary monotonicity proofs (guaranteed preservation of pole exclusions and non-zero side conditions).
  - Soundness proofs for core `verify` obligation checkers (`EqScale`, `RootIsolation`, `NoSolutionProof`) on bounded integer coefficients, ensuring forged zero-factor steps or false `NoSolution` proofs cannot pass `Confidence::Proved`.
