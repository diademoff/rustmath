# RustMath — Specification, Rule DSL, Verification Soundness & M1 Implementation Plan

## 1. Context, Problem Statement, Goals & Alternatives

### 1.1 Problem Statement
Students solving algebra and calculus offline on mobile devices face two failure modes in existing symbolic solvers:
1. **Unverified steps & silent domain loss**: Heuristic rewrites occasionally divide by expressions that can be zero, introduce extraneous roots, or emit unproved algebraic leaps without telling the user.
2. **Runtime bloat & cold-start latency**: Bundling CPython + SymPy inside a mobile release artifact imposes a ~1–2 s cold start, tens of megabytes of interpreter overhead, and non-deterministic `simplify` heuristics.

**RustMath** replaces the Python/SymPy runtime with a 100% offline, deterministic Rust core where every emitted step carries a machine-checked `Obligation`.

### 1.2 Success Metrics
- **Soundness**: **0** steps emitted with `verify == false` across all test suites, fuzz runs, and user inputs.
- **M1 Verification Ratio**: **100%** of M1 emitted steps carry `Confidence::Proved` (no numeric fallback needed for arithmetic, linear, or quadratic equations).
- **Oracle Agreement**: **100%** semantic agreement with offline SymPy 1.14.0 on the M1 curated arithmetic/linear/quadratic corpus (any intentional discrepancy — e.g., stricter domain guards — must be documented and proved in `docs/known-gaps.md`).
- **Robustness**: **0** panics, stack overflows, or OOM aborts across 10,000+ generated/malformed inputs.
- **M1 User Acceptance Scenarios (CLI Demo Gate)**:
  1. Arithmetic fraction reduction: `{frac({2},{3})+frac({5},{6})}` → `3/2`, every step `Proved`, exit `0`.
  2. Linear equation: `{2x+3=7}` → `x = 2`, `RootIsolation` `Proved`, exit `0`.
  3. Factorable quadratic with >= 2 methods: `{x^2-5x+6=0}` → `x in {2, 3}`, primary + alternative method (`QuadraticFactoring` and `QuadraticFormula`) both `Proved` via Vieta + substitution, exit `0`.
  4. Irrational quadratic & real no-solution: `{x^2-2x-1=0}` → `1 ± sqrt(2)` verified in `Q(sqrt(2))` (`Proved`); `{x^2+1=0}` → `NoSolution { base_set: Real }` (`NoSolutionProof` `Proved`), exit `0`.
  5. Out-of-scope honesty: `{sin({x})=x}` → structured JSON `Unsupported::OutOfScope`, exit `2` (never panics).

### 1.3 Goals, Non-Goals & Hard Invariants
- **Goals**: Deliver the declarative Rule YAML DSL, independent `verify` engine, and **Milestone 1 Rust Core (`v0.1.0-m1-core`)** covering exact arithmetic, linear equations, quadratic equations (2 methods), 143-node wire compatibility, headless CLI, RU/EN didactic templates, thin FFI DTOs, and offline SymPy oracle.
- **Non-Goals**: Camera OCR, word problems, synthetic geometry proofs, accounts/telemetry, locales beyond RU+EN, rewriting Flutter UI in Rust. Flutter `app/` integration and mobile packaging are deferred to `v0.1.0`. Complex roots (`a + bi`) are deferred to M4; systems (3x3) and parametric case-splitting (`x^2 > a`) are deferred to M2 (see `ROADMAP.md`).
- **Hard Invariants**:
  1. Zero Python in runtime or release builds (`math-oracle` is strictly dev/CI-only and excluded from `cargo test --workspace`).
  2. Verified steps only: every emitted step passes `verify_step` (and whole-solution `verify`).
  3. Byte-for-byte determinism: `BTreeMap`/`BTreeSet`, name-derived `SymbolId`, pinned total `Ord` on `Expr`, fixed `proptest` seed in CI.
  4. Safety: `#![forbid(unsafe_code)]`, `#![deny(clippy::unwrap_used, clippy::expect_used, clippy::panic)]` in library crates outside `#[cfg(test)]`; explicit `MAX_INT_BITS`, `MAX_PARSE_DEPTH`, `MAX_EXPR_DEPTH` budgets.
  5. Modularity: soft cap 350 LOC, hard cap 500 LOC per `.rs` file (`tools/ci/check_modularity.sh`); function length <= 60 LOC (`clippy.toml`: `too-many-lines-threshold = 60`).

### 1.4 Alternatives Considered

| Decision | Chosen Path | Alternatives Considered | Why Alternatives Were Rejected | Revisit Trigger |
|---|---|---|---|---|
| **Rule representation** | Declarative YAML specs embedded via `include_str!` + library `rules::validate()` | (a) Pure Rust `fn` dispatch table; (b) `build.rs` codegen | (a) Violates project §4.3 requirement that rules be auditable data with co-located pos/neg/boundary test matrices; (b) `build.rs` cannot import `math-core`'s own `schema.rs` without duplicating types and complicates unit testing broken fixtures. | If the M1-05 1-rule-per-pack spike reveals a rule family (e.g., factoring) that cannot be expressed cleanly without bloating the matcher, keep YAML for metadata/tests + named Rust kernel hook (`kernel: factor_quadratic`) for that phase. |
| **IR architecture** | Dual-layer: 143-variant `CoreNode` wire AST + minimal typed canonical `Expr` (with `Opaque(CoreNode)` escape hatch) | Single raw 143-variant tree everywhere | Rewriting directly on presentation nodes (`BRACKET`, `MULTIPLY_IMPLICIT`, `VERTICAL_ADD`) multiplies rule permutations and breaks canonical equality. | If client protocol breaks backward compatibility in v2. |
| **Big-number backend** | `malachite` (LGPL-3.0, pure Rust) behind opaque `math_core::num::{Int, Rat}` | (a) `rug` (GMP C FFI); (b) `num-bigint`/`num-rational` | (a) C/NDK cross-compilation pain + `unsafe` FFI; (b) 2–5x slower on large integers (see `docs/LICENSE-DECISION.md`). | If future commercial closed-source licensing requires dropping GPL-3.0. |
| **Didactics layer** | Separate `math-steps` crate | Module inside `math-core` | Mixing RU/EN templates and formatting into `math-core` violates strict crate isolation and bloats the core TCB. | Never — hard architectural boundary. |

---

## 2. Public Contract, IR Semantics & Normative Ordering

All public Rust type definitions (`CoreNode`, `Expr`, `SymbolId`, `Opts`, `Solution`, `AlternativeSolution`, `Step`, `Obligation`, `Domain`, `Answer`, `Report`, `StepReport`, `VerifyFailure`, `Unsupported`, `ParseError`) live normatively in **`docs/ARCHITECTURE.md`**. This section specifies the behavioral semantics required to implement them without ambiguity.

### 2.1 `CoreNode` vs `Expr` Round-Trip & Support Matrix
- `parse_protocol(s: &str) -> Result<CoreNode, ParseError>` parses the keyboard S-expression + infix protocol into the exact 143-variant wire `CoreNode` without losing presentation structure (`BRACKET`, `MULTIPLY_IMPLICIT`, `SUBTRACT`, `NEGATIVE`, `POSITIVE`).
- `to_expr(node: &CoreNode) -> Result<Expr, ParseError>` converts the **M1 typed subset** into canonical `Expr` and wraps all other nodes (M2–M4 trig/calculus/matrices/systems/sets/intervals and display-only vertical arithmetic) in `Expr::Opaque(CoreNode)`.
- **Round-trip invariant**:
  - For M1 typed nodes: `canon(to_expr(&to_core_node(&e))?) == canon(e)` (canonical equivalence, NOT raw presentation-tree identity — `{2x}` and `{2*x}` both canonicalize to `Mul([Int(2), Symbol("x")])`).
  - For `Opaque(node)`: `to_core_node(&Expr::Opaque(node)) == node` (byte-identical preservation).
  - **Opaque verification rule**: `verify` MUST reject (`VerifyFailure::OpaqueNotVerifiable`) any rewrite step that transforms or eliminates an `Expr::Opaque` subterm. `Opaque` terms are never silently simplified or certified.

| Node Group (143 total in `node_types_143.txt`) | M1 Parse (`CoreNode`) | M1 `to_expr` | M1 Solve & Verify |
|---|---|---|---|
| `CONSTANT`, `VARIABLE`, `ADD`, `SUBTRACT`, `MULTIPLY`, `MULTIPLY_IMPLICIT`, `DIVIDE`, `FRACTION`, `FRACTION_MIXED`, `POSITIVE`, `NEGATIVE`, `BRACKET`, `POWER`, `ROOT2`, `ABS`, `EQUALS` | Full | Typed `Expr` | Full (`Proved`) |
| `NOT_EQUALS`, `LESS_THAN*`, `GREATER_THAN*` | Full | Typed `Expr::Rel` | `Unsupported::OutOfScope("inequalities: M2")` |
| Remaining 120+ nodes (`SIN`..`CSCH`, `LOG*`, `INTEGRAL*`, `DERIVATION*`, `LIMIT*`, `MATRIX*`, `SYSTEM`, `SET`, `INTERVAL*`, `SIGMA*`, `VERTICAL_*`, etc.) | Full | `Expr::Opaque(CoreNode)` | `Unsupported::OutOfScope("<topic>: M2-M4")` |

### 2.2 Pinned Canonical Total Order (`Ord` on `Expr`)
To guarantee byte-for-byte determinism for `Add`/`Mul` sorting, `BTreeSet`, snapshots, and rule matching, `Expr` implements total `Ord` with exact variant rank:
1. `Int(a)` — numerical value `a`
2. `Rat(r)` — numerical value `r` (always normalized: `denom > 1`, `gcd(|num|, denom) == 1`; integer rationals collapse to `Int`)
3. `Const(c)` — enum declaration order (`Pi < E < I`)
4. `Symbol(s)` — UTF-8 lexicographic order of `s.as_str()`
5. `Pow(b, e)` — lexicographic `(b, e)`
6. `Mul(xs)` — lexicographic slice comparison of sorted factors
7. `Add(xs)` — lexicographic slice comparison of sorted terms
8. `Func(k, args)` — `(k, args)`
9. `Rel(op, l, r)` — `(op, l, r)`
10. `Opaque(node)` — lexicographic `(node.kind as u16, &node.value, &node.children)`

### 2.3 Exact Arithmetic, Literal Conversion & Resource Budgets
- **Decimal & periodic literals**: `"1.5"` → exact `Rat(3, 2)`; repeating decimal `PERIODIC` → exact rational (`0.(3)` → `1/3`). Floating-point `f64` is NEVER used to parse literals.
- **Power (`Pow`) edge semantics**: `0^0` → `Unsupported::OutOfScope("indeterminate_zero_pow_zero")`; `0^(-k)` → division-by-zero error / rejected step; negative base with non-integer rational exponent under `BaseSet::Real` → `Unsupported::OutOfScope("non_real_power")`.
- **Exact quadratic radical arithmetic `Q(sqrt(d))`**: `M1-04` and `M1-06` support exact normalization of square-free quadratic surds `a + b*sqrt(d)` (`a, b in Q`, `d in Z_{>1}` square-free), including `(sqrt(d))^2 -> d`, `sqrt(k^2 * d) -> |k|*sqrt(d)`, and rationalizing denominators — required so irrational quadratic roots `(-b ± sqrt(D)) / (2a)` are **100% symbolically verified** by substitution and Vieta without floating point.
- **Bit-length & depth budgets** (enforced in `num` and `parser`/`canon`):
  - `MAX_INT_BITS: u64 = 65_536` — checked BEFORE every `checked_pow` and `checked_mul` (prevents `(2^9999)^9999` OOM aborts); breach returns `Unsupported::OutOfScope("integer_bit_budget_exceeded")`.
  - `MAX_PARSE_DEPTH: usize = 64` — checked in recursive-descent parser; breach returns `Err(ParseError { code: "max_depth", .. })`.
  - `MAX_EXPR_DEPTH: usize = 128` — checked during rewrite/canonicalization; breach returns `Unsupported::OutOfScope("expr_depth_exceeded")`.

### 2.4 Target Variable Inference & `allow_complex` Policy (M1)
- `Opts::target_var == Some(v)`: solve equations with respect to `v`. If additional free symbols remain in M1, return `Unsupported::OutOfScope("parametric_equations: M2")` (except linear `ax + b = 0` when `a` is an explicit nonzero numeric constant).
- `Opts::target_var == None`:
  - `0` free symbols → `ProblemKind::Arithmetic` (simplify/evaluate).
  - `1` free symbol `v` → infer `target_var = v`, classify as `LinearEq` or `QuadraticEq`.
  - `>= 2` free symbols → return `Unsupported::NeedsAssumption { reason: "multiple_variables_specify_target", symbols }`.
- `Opts::allow_complex`: defaults to `false` (`D < 0` in quadratic equations returns `Answer::NoSolution { base_set: BaseSet::Real }`, verified by `Obligation::NoSolutionProof`). Setting `allow_complex = true` in M1 returns `Unsupported::OutOfScope("complex_roots: M4")` until M4 adds complex arithmetic.

---

## 3. Declarative Rule Language (YAML DSL — M1 Lean Spec)

All rules live under `crates/math-core/rules/<topic_dir>/<rule_id>.yaml` where `<topic_dir>` matches `TopicId` (`arithmetic`, `linear_equations`, `quadratic_equations`).
**Loading architecture (single pinned choice)**: `crates/math-core/src/rules/registry.rs` embeds every YAML file at compile time in explicit lexicographic order using `include_str!`. Parsing and full schema/referential validation live inside `math_core::rules::validate()` (unit-testable with malformed YAML fixtures, zero `build.rs` duplication, zero runtime filesystem I/O on Android, 100% deterministic order). YAML parsing uses `serde_yml` (actively maintained fork replacing deprecated `serde_yaml`).

### 3.1 Complete M1 YAML Schema (Valid Executable Example)

```yaml
id: linear_move_const_right           # Unique snake_case RuleId
version: 1                            # Must be 1
topic: linear_equations               # Closed TopicId enum
phase: move_consts_right              # Closed PhaseId enum (must exist in plan)
methods: [linear_standard]            # Non-empty list of closed MethodId values
priority: 100                         # Descending order within phase; ties broken by RuleId

# Pattern parsed by the DSL pattern grammar (§3.2) over canonicalized Expr
match: "$lhs + $c = $rhs"

# All predicates are ANDed (M1 has no or/not). `$target` is implicitly bound to resolved target_var.
require:
  - pred: is_free_of
    args: ["$c", "$target"]
  - pred: contains_var
    args: ["$lhs", "$target"]
  - pred: is_nonzero
    args: ["$c"]

# Rewrite template and optional domain constraints (validated independently by `verify`)
rewrite: "$lhs = $rhs - $c"
domain_add: []

# Mandatory verification obligation (typed Obligation enum, §4)
obligation:
  kind: eq_add_sub

# Didactic linkage to math-steps (explanations.json)
explain_key: rel_move_right_const_eq
explain_args: ["$c"]                  # Arity must equal explanations.json `arity`

# Mandatory test suite (rules::validate() rejects any rule missing any non-empty section).
# Comparison basis: parse -> to_expr -> apply single rule (pre-post-canon) -> structural Expr equality.
tests:
  positive:
    - input: "{2x+3=7}"
      target: "x"
      expected_after: "{2x=7-3}"
  negative:
    - input: "{2x+x=7}"
      target: "x"
      reason: "second addend contains target variable"
  domain_boundary:
    - input: "{2x+(3-3)=7}"
      target: "x"
      expected_applicable: false
      reason: "constant simplifies to 0, violating is_nonzero($c)"
```

*(Note: `guard_mode` is intentionally omitted from M1 to eliminate overlap with `domain_add`. Domain guards are declared solely via `domain_add` and independently verified by `verify`. Parametric `split_case` will be introduced as a dedicated M2 planner feature.)*

### 3.2 Pattern Mini-Language EBNF & Binding Semantics
```ebnf
pattern  := rel_pat | expr_pat
rel_pat  := expr_pat ("=" | "!=" | "<" | "<=" | ">" | ">=") expr_pat
expr_pat := term_pat (("+" | "-") term_pat)*
term_pat := factor_pat (("*" | "/") factor_pat)*
factor_pat := atom_pat ("^" factor_pat)?
atom_pat := METAVAR | INT | FUNC "(" expr_pat ("," expr_pat)* ")" | "(" expr_pat ")"
METAVAR  := "$" [a-z][a-z0-9_]*
```
- **Implicit binding**: `$target` is pre-bound by the engine to `Expr::Symbol(resolved_target_var)`.
- **N-ary canonical matching**: Because `Expr::Add(vec)` and `Expr::Mul(vec)` are flattened and canonically sorted, a binary pattern `$a + $b` matched against an `n`-term `Add` generates candidate partitions `(subset_for_a, rest_for_b)` deterministically in canonical index order, capped at **`MAX_BINDINGS_PER_RULE = 32`**.
- **Unary/binary `-`**: In patterns, `$a - $b` desugars to `$a + (-1) * $b` to match canonical `Expr`.
- **Optional kernel hook** (fallback escape hatch if the M1-05 spike shows a complex multi-step rule like quadratic factoring is cleaner in Rust): a rule YAML may specify `kernel: factor_quadratic` instead of `match`/`rewrite` while still keeping `id`, `phase`, `methods`, `obligation`, `explain_key`, and all 3 mandatory `tests` sections in YAML.

### 3.3 Closed M1 Predicate Vocabulary (`require`)
Only predicates actually used by M1 rule packs are implemented in M1 (11 total):

| Predicate | Arguments | Semantics |
|---|---|---|
| `is_integer` | `($e)` | `$e` is `Expr::Int` |
| `is_rational` | `($e)` | `$e` is `Expr::Int` or `Expr::Rat` |
| `is_constant` | `($e)` | `$e` contains no `Expr::Symbol` |
| `is_zero` | `($e)` | `canon($e) == Int(0)` |
| `is_nonzero` | `($e)` | Provably `!= 0` under active `Domain` or nonzero numeric value |
| `is_free_of` | `($e, $var)` | `$var` does not appear in `$e` |
| `contains_var` | `($e, $var)` | `$var` appears at least once in `$e` |
| `gcd_gt_one` | `($a, $b)` | Both `Int` and `gcd(|a|, |b|) > 1` |
| `is_perfect_square` | `($n)` | Non-negative `Int` or `Rat` with exact rational square root |
| `degree_eq` | `($e, $var, literal_u8)` | Exact polynomial degree of `$e` in `$var` equals literal `u8` |
| `has_rational_roots` | `($a, $b, $c)` | Quadratic discriminant `b^2 - 4ac` is a non-negative rational square |

### 3.4 Plan-Based Deterministic Selection & Backtracking
1. **Classify**: Canonicalize input → resolve `target_var` → determine `ProblemKind` (`Arithmetic`, `LinearEq`, `QuadraticEq`) and candidate `MethodId` plans:
   - `ArithmeticStandard`: `[NormalizeExpr, EvalExactArith, ReduceFractions, FinalCanonical]`
   - `LinearStandard`: `[NormalizeSides, MoveVarsLeft, MoveConstsRight, CombineLikeTerms, DivideLeadingCoeff, VerifyAnswer]`
   - `QuadraticFactoring` (eligible when `has_rational_roots`): `[NormalizeStandardForm, FactorQuadratic, ZeroProductSplit, SolveLinearFactors, VerifyAnswer]`
   - `QuadraticFormula`: `[NormalizeStandardForm, IdentifyCoeffs, ComputeDiscriminant, ApplyQuadraticFormula, SimplifyRadicals, VerifyAnswer]`
2. **Per-method execution**: Each method runs with a fresh visited set `BTreeSet<(Expr, Domain)>` (prevents false cycle hits on domain narrowing AND catches domain oscillation) and its own `opts.max_steps` budget (default `128`). If one method hits `StepLimitExceeded` or fails `verify`, another method may still succeed.
3. **Candidate stream `(rule, binding)`**: Within the active `PhaseId`, iterate rules sorted statically by `(Reverse(priority), rule.id)`, matching top-down left-to-right over canonical `Expr`. For each `(rule, binding)` (up to `MAX_BINDINGS_PER_RULE = 32`), build candidate `Step` and call `verify_step(&ctx, &step)`:
   - On `Ok(Proved)`: commit step, push `(after, domain)` to visited set, continue phase.
   - On `Err(failure)`: advance to the **next binding** of the same rule before advancing to the next rule; in `#[cfg(debug_assertions)]` when `MATH_CORE_FAIL_DIR` is set, write JSON failure artifact `<fail_dir>/<sha256(problem||rule||before)>.json`.
4. **End-to-end audit**: Before returning `Ok(Solution)`, run `verify(&solution)` across all steps, cross-step chains, and `alternatives`. If every candidate method fails verification, return `Err(Unsupported::VerificationFailed { rule, failure })` (distinct from `OutOfScope`).

---

## 4. Independent Verification Architecture & Soundness Risk Matrix

### 4.1 Trusted Computing Base (TCB) & Independence
`math-core::verify` MUST NOT import or call `math-core::engine` (the planner or rule registry). Its trusted computing base is strictly:
1. `math_core::num::{Int, Rat}` + exact `Q(sqrt(d))` arithmetic (`verify::eval` independent polynomial/surd evaluator, cross-checked against SymPy 1.14.0 in `math-oracle`).
2. `verify::domain_check`, which **independently inspects `step.before` and `step.after`** to derive required side conditions (denominators `!= 0`, even-root radicands `>= 0`) and **rejects** any step whose `domain` omits a required guard (`VerifyFailure::MissingDomainGuard`).

### 4.2 Concrete M1 Decision Procedures (Non-Circular)
Every `verify_step(ctx: &VerificationContext, step: &Step)` receives `ctx = { original_problem, active_domain }` and executes an exact decision procedure:

| `Obligation` | Valid Node Shapes | Exact Decision Procedure (M1) |
|---|---|---|
| `ExprIdentity` | Non-`Rel` `before`, `after` | Reject if either contains `Opaque`; independently verify `eval_poly_surd(before - after) == 0` AND `derived_domain(after) ⊇ derived_domain(before) ∩ active_domain`. |
| `EqAddSub` | `Rel(Eq, l1, r1) -> Rel(Eq, l2, r2)` | Independently verify `eval_poly_surd((l1 - r1) - (l2 - r2)) == 0` and no domain guard dropped. |
| `EqScale { factor }` | `Rel(Eq, l1, r1) -> Rel(Eq, l2, r2)` | Verify `factor` is provably `!= 0` under `active_domain` (else `FactorNotProvablyNonZero`), AND either `eval((l1 - r1) - factor * (l2 - r2)) == 0` OR `eval(factor * (l1 - r1) - (l2 - r2)) == 0`. |
| `Substitution` | Original `Rel(Eq, L0, R0)` + candidate roots | For every `r` in roots: substitute `x := r` into **original** `L0 - R0` using `Q(sqrt(d))` exact evaluator → must equal `0`, AND `r` must satisfy every `Constraint` in `active_domain`. |
| `RootIsolation { degree }` | Original polynomial equation + `Answer::RootSet` | Run `Substitution` on every root, PLUS: `degree == 1` (`ax + b = 0, a != 0`) → `roots.len() == 1 && roots[0].multiplicity == 1`; `degree == 2` (`ax^2 + bx + c = 0, a != 0`) → sum of multiplicities `== 2`, exact Vieta sum `Σ m_i r_i == -b/a`, exact Vieta product `Π r_i^{m_i} == c/a` in `Q(sqrt(d))`. |
| `NoSolutionProof` | Original equation + `Answer::NoSolution` | Linear: `eval(L0 - R0)` reduces to nonzero constant `c != 0` free of `x`. Real quadratic (`BaseSet::Real`): extract exact `a, b, c in Q`, prove `a != 0` AND `b^2 - 4ac < 0`. |
| `IdentityProof` | Original equation + `Answer::Identity` | Prove `eval(L0 - R0) == 0` identically as a polynomial in `x`. |

**Cross-step invariants checked by `verify(&Solution)`**:
1. `steps[0].before == solution.problem` (up to initial canonical form) and `steps[i].after == steps[i+1].before`.
2. Domain constraints grow monotonically across steps (no constraint silently dropped).
3. Final `Answer` is backed by a terminating `VerifyAnswer` step (`ExprIdentity`, `RootIsolation`, `NoSolutionProof`, or `IdentityProof`).
4. Every `AlternativeSolution` in `solution.alternatives` passes `verify` independently.

### 4.3 Soundness & Completeness Risk Matrix (M1 + Forward Roadmap)

| Domain / Class | Symbolically Complete? | Primary Failure Risk | System Behavior & User Presentation |
|---|---|---|---|
| **Exact arithmetic & fractions (M1)** | **Yes (100%)** | OOM via repeated squaring `(2^9999)^9999`; zero division | `MAX_INT_BITS = 65_536` checked before every `pow`/`mul` → `Unsupported::OutOfScope`; zero denominator rejected. Always `Confidence::Proved`. |
| **Linear & quadratic equations (M1)** | **Yes (100%)** | `a = 0` degeneracy; missing double-root multiplicity; unverified `D < 0` or irrational surds | `RootIsolation` (substitution + Vieta with multiplicities in `Q(sqrt(d))`) + `NoSolutionProof` + `IdentityProof`. Always `Confidence::Proved`. |
| **Rational / radical / log / parametric inequalities (M2)** | Mostly yes; edge cases in nested radicals | Extraneous roots from squaring; unknown parameter sign flips | Original-equation `Substitution` + explicit domain tracking + M2 `split_case` branch verification. Unprovable radical identities → `Unsupported`. |
| **Transcendental equations (M2)** | **No** (Richardson's theorem) | Proving root set is *complete* outside closed templates | Emitted roots get `Confidence::Proved` + `Completeness::SoundOnly` outside closed templates; non-template forms → `Unsupported::OutOfScope`. |
| **Calculus: integrals, limits, series (M3–M4)** | Partial (integrable poles, non-elementary antiderivatives, boundary limits) | Missed pole inside `[a, b]`; floating-point non-determinism across x86/ARM | Symbolic `diff(F) == f` first (`Proved`). When M3 introduces `Confidence::Numeric`, it MUST use deterministic rational/pure-Rust reproducible interval arithmetic with a guard band (values inside band → `Unsupported`, never guessed) and explicit UI label **"Checked numerically (not symbolically proved)"**. |
| **ODEs (M4)** | **Yes for verification** (substitution) | Lost singular solutions when dividing by `g(y)` | Symbolic substitution `y, y', y''` into ODE (`Proved`); rules dividing by `g(y)` must explicitly check `g(y) = 0`. |

---

## 5. Detailed Implementation Plan (M1 Rust Core — `v0.1.0-m1-core`)

To eliminate root manifest contention during parallel feature development, **`M1-01` pre-declares all 4 workspace crates** (`math-core`, `math-steps`, `math-ffi`, `math-oracle`) with minimal compilable stubs, `clippy.toml`, and `rust-toolchain.toml`.

*Schedule note*: Each task is scoped to **<= 4 hours** for focused iterative delivery (~54 h nominal + 30–40% contingency for review/merge/integration). An explicit **DSL spike checkpoint** is embedded inside `M1-05` before authoring the three rule packs.

### 5.1 Dependency Graph

```text
M1-01 (Workspace, 4 crate stubs, clippy.toml, math_core::num)
  └── M1-02 (Vendored 143-node fixture, CoreNode, Expr IR, total Ord)
        ├── M1-03a (Keyboard lexer + S-expr/infix parser core)
        │     └── M1-03b (Implicit mul, keywords, vendored 144-input fixture suite)
        └── M1-04 (Canonical normal form, Q(sqrt(d)) surd arith, depth/bit budgets)
              ├── M1-05 (Rule YAML DSL, include_str! registry, matcher, predicates, docs/RULES.md, 1-rule spike)
              └── M1-06 (Independent verify engine, Q(sqrt(d)) eval, domain checker, dev fail dumper)
                    └── M1-07 (Deterministic planner, cycle/step budgets, solve() API)
                          ├── M1-11 (Headless CLI + vertical slice `{2x+3=7}` + insta snapshots)
                          ├── M1-08 (Rule pack: arithmetic & fractions — 8 enumerated rules)
                          ├── M1-09 (Rule pack: linear equations — 7 enumerated rules)
                          └── M1-10 (Rule pack: quadratic equations — 8 enumerated rules, 2 methods)
                                └── M1-12 (math-steps didactics, RU/EN explanations.json)
                                      └── M1-13 (math-ffi thin DTO contract + host integration tests)
                                            └── M1-14 (math-oracle SymPy 1.14.0, criterion+RSS bench, 500+ test gate)
```

### 5.2 Task Breakdown (15 Tasks, Each <= 4 Hours)

#### `M1-01` — Workspace Skeleton, Tooling Pins & `math_core::num` (`~3h`)
- **Files owned**: `Cargo.toml`, `rust-toolchain.toml`, `clippy.toml`, `deny.toml`, `crates/math-core/{Cargo.toml,src/lib.rs,src/num/{mod.rs,int.rs,rat.rs}}`, `crates/math-steps/{Cargo.toml,src/lib.rs}`, `crates/math-ffi/{Cargo.toml,src/lib.rs}`, `crates/math-oracle/{Cargo.toml,src/lib.rs}`.
- **Scope**: Pin Rust toolchain (`1.100.0`), set `clippy.toml` (`too-many-lines-threshold = 60`), `.cargo/config.toml` (`[build] jobs = 2`), `[profile.dev] debug = "line-tables-only"`, `[workspace.lints]` (`unsafe_code = "forbid"`, `clippy::unwrap_used = "deny"`, `clippy::expect_used = "deny"`, `clippy::panic = "deny"`, `clippy::too_many_lines = "deny"`). Implement `Int` and `Rat` over `malachite` with `MAX_INT_BITS = 65_536` checked before `pow`/`mul`, exact GCD, `checked_sqrt`, total `Ord`, and deterministic `Display`. Populate `deny.toml` matching `docs/LICENSE-DECISION.md`.
- **DoD**: `make ci` green; `Int`/`Rat` unit + seeded `proptest` suite (>= 40 `#[test]` functions) including `(2^9999)^9999` budget-breach test; zero `malachite` types in public signatures.

#### `M1-02` — Vendored 143-Node Fixture, `CoreNode` & `Expr` IR (`~3.5h`)
- **Files owned**: `crates/math-core/tests/fixtures/node_types_143.txt`, `crates/math-core/src/ast/{mod.rs,node_type.rs,core_node.rs,expr.rs,ord.rs,convert.rs,domain.rs,types.rs,error.rs}`, `crates/math-core/tests/ast_roundtrip.rs`.
- **Scope**: Pin the canonical 143-node wire specification in `tests/fixtures/node_types_143.txt`. Implement all normative types from `docs/ARCHITECTURE.md` (`CoreNodeType`, `CoreNode`, `Expr`, `SymbolId`, `Opts` + `Default`/setters, `Domain`, `Answer`, `Root`, `Solution`, `AlternativeSolution`, `Step`, `Obligation`, `Report`, `StepReport`, `VerifyFailure`, `Unsupported`, `ParseError`), exact §2.2 `Ord`, and `to_expr` / `to_core_node`.
- **DoD**: Conformance test checks all 143 `CoreNodeType` names against vendored fixture; round-trip tests verify canonical equivalence on typed M1 nodes and byte-identity on `Opaque`; every `.rs` file <= 350 LOC (except `node_type.rs` data table if needed <= 400); `make ci` green.

#### `M1-03a` — Keyboard Protocol Lexer & Core Parser (`~3.5h`)
- **Files owned**: `crates/math-core/src/parser/{mod.rs,lexer.rs,keywords.rs,grammar.rs}`.
- **Scope**: Implement tokenizer and recursive-descent/Pratt parser for brace-delimited S-expressions (`{=({2x+3},{7})}`, `{frac({1},{x})}`, `{root2({x})}`), infix operators (`+`, `-`, `*`, `/`, `^`, `=`, `<`, `<=`, `>`, `>=`), unary `+/-`, decimals/periodics, escapes (`\i`, `\e`, `pi`, `inf`), and `MAX_PARSE_DEPTH = 64` guard.
- **DoD**: Unit tests covering precedence, associativity, brace nesting, malformed inputs, and deep-nesting (`depth > 64` returns `Err(ParseError)`, never stack-overflows); >= 45 `#[test]` functions; `make ci` green.

#### `M1-03b` — Implicit Multiplication, Full Keyword Map & Vendored 144-Input Fixture (`~3h`)
- **Files owned**: `crates/math-core/tests/fixtures/inputs_144.json`, `crates/math-core/src/parser/{implicit.rs,keywords.rs}`, `crates/math-core/tests/parser_corpus.rs`.
- **Scope**: Add the 144-input protocol corpus `inputs_144.json` (`"proto"` field) annotated with expected M1 disposition (`typed` vs `opaque`). Complete implicit multiplication (`2x`, `(x+1)(x-1)`, `2sqrt(x)`) and all protocol keywords.
- **DoD**: All 144 vendored `"proto"` inputs parse with exact expected disposition (`typed` AST snapshot checked for all arithmetic/linear/quadratic entries; `opaque` verified for M2–M4 entries); >= 40 `#[test]` functions; `make ci` green.

#### `M1-04` — Canonical Normal Form & Exact `Q(sqrt(d))` Surd Arithmetic (`~3.5h`)
- **Files owned**: `crates/math-core/src/canon/{mod.rs,normalize.rs,eval.rs,surd.rs}`, `crates/math-core/tests/canon_props.rs`.
- **Scope**: Implement deterministic `canon(&Expr) -> Result<Expr, Unsupported>` with `MAX_EXPR_DEPTH = 128`, `Add`/`Mul` flattening and sorting by §2.2 `Ord`, rational like-term combining, fraction reduction, zero/one identities (strictly forbidding domain-dropping simplifications like `x/x -> 1`), and exact quadratic surd normalization (`a + b*sqrt(d)`).
- **DoD**: Fixed-seed `proptest` verifying idempotency, commutativity invariance, algebraic completeness (`2(x+1) == 2x+2`, `(1+sqrt(5))^2 == 6+2sqrt(5)`), domain preservation (`x/x` NOT folded to `1`), and determinism; >= 55 `#[test]` functions; `make ci` green.

#### `M1-05` — Rule YAML DSL, Static Registry, Matcher, Predicates & Spike (`~4h`)
- **Files owned**: `crates/math-core/src/rules/{mod.rs,schema.rs,pattern.rs,matcher.rs,predicates.rs,registry.rs}`, `docs/RULES.md`, `crates/math-core/tests/rules_dsl.rs`.
- **Scope**: Implement YAML schema deserialization (`serde_yml`), `rules::validate()` (checks unique IDs, closed `TopicId`/`PhaseId`/`MethodId`, non-empty `positive`/`negative`/`domain_boundary` tests, valid pattern grammar, non-empty plan phases), `include_str!` deterministic registry, §3.2 pattern matcher (`MAX_BINDINGS_PER_RULE = 32`), and all 11 M1 predicates. **Spike checkpoint**: prove DSL end-to-end on 1 representative rule from arithmetic, linear, and quadratic packs; create `docs/RULES.md`.
- **DoD**: Broken-YAML negative fixtures fail `rules::validate()`; commutative/associative binding ordering deterministic; 3-rule spike passes; >= 55 `#[test]` functions; `make ci` green.

#### `M1-06` — Independent `verify` Engine & Dev Failure Dumper (`~4h`)
- **Files owned**: `crates/math-core/src/verify/{mod.rs,eval.rs,domain_check.rs,obligations.rs,solution.rs,diagnostics.rs}`, `crates/math-core/tests/verify_adversarial.rs`.
- **Scope**: Implement independent `verify::eval` (polynomial + `Q(sqrt(d))` evaluator, zero calls to `engine`), `domain_check` (independently derives required guards from `before`/`after`), all 7 M1 obligation procedures (§4.2), whole-solution `verify(&Solution)` cross-step checker, and `#[cfg(debug_assertions)]` JSON failure dumper (controlled by `MATH_CORE_FAIL_DIR`).
- **DoD**: Adversarial test suite proves `verify` **rejects** every sabotage class (wrong sign, dropped `x != 0` guard, lost root, extraneous root, false `NoSolution`, `Opaque` rewrite, broken step chain, Vieta mismatch); >= 55 `#[test]` functions; `make ci` green.

#### `M1-07` — Deterministic Planner & `solve()` Engine (`~3.5h`)
- **Files owned**: `crates/math-core/src/engine/{mod.rs,classifier.rs,plan.rs,runner.rs,api.rs}`, `crates/math-core/tests/engine_core.rs`.
- **Scope**: Implement `solve(&Expr, &Opts)`, target-var inference (§2.4), `ProblemKind` classification, ordered `PhaseId` plans, `(rule, binding)` backtracking stream, `(Expr, Domain)` cycle detection, per-method `max_steps` isolation, alternative method collection, and final `verify(&solution)` gate returning `Unsupported::VerificationFailed` if all methods fail verification.
- **DoD**: Engine tests verify rule/binding backtracking, cycle detection with domain narrowing, `StepLimitExceeded` fallback to alternate method, determinism, and out-of-scope handling; >= 40 `#[test]` functions; `make ci` green.

#### `M1-11` — Headless CLI & Early Vertical Slice (`~2h`) *(scheduled right after M1-07 for immediate E2E visibility)*
- **Files owned**: `crates/math-core/src/bin/math_core.rs`, `crates/math-core/tests/cli_snapshots.rs`, `crates/math-core/tests/snapshots/*`.
- **Scope**: Implement `math-core solve '<proto>' --steps --json [--var x] [--method <id>]` and `math-core verify <solution.json>` with deterministic JSON schema and exit codes (`0` solved, `1` parse/CLI error, `2` unsupported, `3` verification failed). Lock `insta` snapshots.
- **DoD**: Vertical slice `{2x+3=7}` (and arithmetic/error cases) runs end-to-end with verified JSON output; >= 25 `#[test]` / snapshot tests; `make ci` green.

#### `M1-08` — M1 Rule Pack: Arithmetic & Fractions (`~3h`)
- **Files owned**: `crates/math-core/rules/arithmetic/{add_int,sub_int,mul_int,div_exact,reduce_fraction,add_fractions_common_denom,mul_fractions,div_fractions,pow_int,sqrt_perfect_square}.yaml`, `crates/math-core/tests/rules_arithmetic.rs`, `docs/RULES.md`.
- **Scope**: Author 10 YAML arithmetic/fraction rules with positive, negative, and domain-boundary test matrices; register in `rules/registry.rs` and document in `docs/RULES.md`.
- **DoD**: All 10 rule matrices + composite arithmetic expressions solve with 100% `Confidence::Proved`; >= 55 `#[test]` functions; `make ci` green.

#### `M1-09` — M1 Rule Pack: Linear Equations (`~3h`)
- **Files owned**: `crates/math-core/rules/linear_equations/{expand_linear_parens,move_var_left,move_const_right,combine_linear_terms,divide_leading_coeff,linear_no_solution,linear_identity}.yaml`, `crates/math-core/tests/rules_linear.rs`, `docs/RULES.md`.
- **Scope**: Author 7 linear equation YAML rules covering standard solving, fractional/negative coefficients, `0 = c` (`NoSolutionProof`), and `0 = 0` (`IdentityProof`).
- **DoD**: All 7 rule matrices + 60+ linear equation integration cases pass with 100% `Proved` (`RootIsolation` / `NoSolutionProof` / `IdentityProof`); `make ci` green.

#### `M1-10` — M1 Rule Pack: Quadratic Equations (>= 2 Methods) (`~4h`)
- **Files owned**: `crates/math-core/rules/quadratic_equations/{quad_standard_form,quad_degenerate_linear,quad_discriminant,quad_formula_two_real,quad_formula_double_root,quad_no_real_roots,quad_factor_rational,quad_zero_product}.yaml`, `crates/math-core/src/rules/kernels.rs` (only if factoring kernel needed), `crates/math-core/tests/rules_quadratic.rs`, `docs/RULES.md`.
- **Scope**: Implement both `QuadraticFormula` and `QuadraticFactoring` methods, including irrational `Q(sqrt(d))` roots, double roots (`multiplicity: 2`), `D < 0` real no-solution, and `a = 0` degenerate reduction to linear. Populate `Solution::alternatives` when both methods apply.
- **DoD**: >= 70 quadratic test cases pass with 100% `Proved` via Vieta + substitution; factorable quadratics produce `alternatives.len() == 1` (primary + 1 verified alternative = 2 complete verified methods); `make ci` green.

#### `M1-12` — `math-steps` Didactics & Ported RU/EN `explanations.json` (`~3h`)
- **Files owned**: `crates/math-steps/{Cargo.toml,src/{lib.rs,card.rs,catalog.rs,render.rs},data/explanations.json,tests/catalog_audit.rs}`.
- **Scope**: Author the M1 subset of explanation keys in `explanations.json` using the `arity`, `templates.default` (EN), `templates.ru`, and `ARG1..ARGn` convention (plus localized `Unsupported` message keys). Build `render_solution(&Solution, Locale) -> DidacticSolution`.
- **DoD**: Automated audit guarantees every registered M1 `RuleId`'s `explain_key` exists, has non-empty `default` AND `ru` templates, and every `ARGn` matches `explain_args.len()`; >= 30 `#[test]` functions; `make ci` green.

#### `M1-13` — `math-ffi` Thin DTO Contract & Host Tests (`~2.5h`)
- **Files owned**: `crates/math-ffi/{Cargo.toml,src/{lib.rs,dto.rs,api.rs},tests/ffi_contract.rs}`.
- **Scope**: Implement FRB-friendly flat DTOs (`SolveRequest`, `SolveResponse`, `StepCardDto`, `AlternativeDto`, `VerifySummaryDto`, `LocaleDto`, `ErrorCodeDto`) and thin pass-through functions `ffi_parse` / `ffi_solve` calling `math-core` + `math-steps` (zero math logic, `Result`-only error mapping, zero panics).
- **DoD**: Integration tests cover all 5 §1.2 CLI/user acceptance scenarios in both `En` and `Ru` locales + error code mapping; `tools/ci/check_modularity.sh` confirms zero boundary violations; `make ci` green.

#### `M1-14` — `math-oracle` (SymPy 1.14.0), Benchmarks & Gate 2 Verification (`~4h`)
- **Files owned**: `crates/math-oracle/{Cargo.toml,src/{lib.rs,sympy_bridge.rs,compare.rs},python/{pyproject.toml,oracle.py},tests/m1_oracle.rs}`, `crates/math-core/benches/m1_budgets.rs`, `docs/known-gaps.md`, `CHANGELOG.md`.
- **Scope**:
  - Provision an isolated `uv` venv pinned to `sympy==1.14.0` and populate the curated M1 arithmetic/linear/quadratic corpus in `crates/math-oracle/fixtures/`.
  - Define operational oracle equivalence: expressions compare via SymPy `simplify(rust_expr - sympy_expr) == 0`; equations compare as normalized root sets with multiplicity (`NoSolution` ↔ `EmptySet`, `Identity` ↔ `S.Reals`).
  - Implement `criterion` latency benchmarks (typing parse+simplify, quadratic solve, CLI cold start) + `/usr/bin/time -v` RSS harness via `make bench`.
- **DoD (Gate 2 — `v0.1.0-m1-core`)**:
  - `make ci` green (wall-clock target <= 5 min per task).
  - Workspace `#[test]` count **>= 500** passing (counted via `cargo test --workspace --exclude math-oracle -- --list | grep ': test$' | wc -l`).
  - **100%** `verify` pass rate (`Confidence::Proved`) on M1 corpus; **100%** SymPy 1.14.0 agreement (any intentional gap proved in `docs/known-gaps.md`).
  - `make bench` executes and reports baseline p99 typing <= 20 ms, quadratic <= 5 ms, cold start <= 50 ms, peak RSS <= 30 MB.
  - `CHANGELOG.md` updated; ready for user approval at **Gate 2** and tag `v0.1.0-m1-core`.

---

## 6. Local-First Verification Strategy

| Command | Scope & When Run | What It Enforces |
|---|---|---|
| `make ci` | **Every branch before merge** (<= 5 min target) | `cargo fmt --all -- --check`, `cargo clippy --workspace --all-targets -- -D warnings` (with `clippy.toml` 60-LOC cap), `tools/ci/check_modularity.sh` (350/500 LOC + crate boundaries), `cargo test --workspace --exclude math-oracle` |
| `make oracle` | **Pre-tag / after rule pack changes** | Runs `crates/math-oracle` differential suite against offline `uv` SymPy 1.14.0 venv |
| `make bench` | **Pre-tag / perf regressions** | Executes `criterion` quick benchmarks + `/usr/bin/time -v` peak RSS check on `math-core` CLI |
| `make deny` | **On `Cargo.toml` changes / pre-tag** | Runs `cargo deny check` against `deny.toml` license allowlist (if `cargo-deny` installed) |
