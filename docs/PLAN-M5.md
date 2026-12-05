# RustMath — Milestone 5 (`v1.0.0` Content & Release Quality) Specification & Implementation Plan

## 1. Context, Scope & `v1.0.0` Acceptance Criteria

Milestone 5 turns the verified M1-M4 core (`v0.4.0`) into a shippable
`v1.0.0`. It adds no mathematics topics: it raises didactic depth, makes
rendered expressions legible, expands the RU+EN explanation catalog, adds a
verified "Why?" card to every built-in rule, and produces the final gate evidence.

The normative API remains **`docs/ARCHITECTURE.md` (v0.5)**. M5 changes are
additive and presentation-only; no solver answer, `MethodId`, `Obligation`,
`Answer`, or IR semantic changes are permitted.

### 1.1 Measured Baseline (`v0.4.0`)

| Artifact | Baseline | M5 target |
|---|---|---|
| Built-in YAML rules | 96 | 96 (frozen; no new rule files) |
| `MethodId` variants | 58 | 58 (frozen) |
| `explanations.json` RU+EN keys | 244 (actual measured at `v0.4.0`; `ROADMAP.md` 1,090 was an early estimate) | `>= 3,020` |
| Theory cards | 0 | 96 (one per built-in rule) |
| SymPy 1.14.0 oracle corpus | 1,346 cases | `>= 5,000` cases |
| M4 / M3 fuzz regressions | 70,000 / 10,000 seeded cases | preserved unchanged |
| Modularity warnings | 0 | 0 |

### 1.2 Hard Invariants & Scope Decisions

1. **No new runtime math**: no new `MethodId`, `Obligation` variant, IR node,
   `Answer` shape, locale, or YAML rule. Intermediate depth is produced by
   existing phase plans and existing rules, so `verify/` dispatch is untouched.
2. **Zero new runtime dependencies**: the `fuzz/` harness is a dev-only,
   non-workspace crate; no library crate gains a dependency.
3. **Display is presentation-only**: `Expr::Display` never feeds canonical
   ordering, hashing, verification, or answers. JSON diagnostics remain
   byte-stable except for reviewed display-string snapshots.
4. **Step obligation rule**: every new intermediate `Step` carries an existing
   `Obligation`, is checked by `verify_step`, and enters a solution only at
   `Confidence::Proved` (or the previously licensed `Numeric` cases).
5. **Seedgen ladder is frozen**: no new family, tier, or `LADDER_VERSION`
   change. `T0..T8` routing and the pinned routing digest are regression-gated.
6. **Content is original and bilingual**: every key and theory card has
   non-empty EN and RU text; no machine-translated filler.
7. **Safety and size**: no `unsafe`, `unwrap()`, `expect()`, or `panic!()` outside
   `#[cfg(test)]`; soft cap 350 LOC, hard cap 500 LOC per `.rs` file; function
   length `<= 60` LOC.
8. **Determinism**: strictly ordered maps/sets, pinned seeds, no float-derived
   display formatting, no OS entropy.

### 1.3 Rendering Contract (M5-01)

`Expr::Display` becomes precedence-aware and parser-round-trip safe.

- **Subtraction**: a negative additive term renders as ` - |term|`; a leading
  negative term renders as `-term`. `a + -b` MUST NOT appear.
- **Products**: every `Add`, `Rel`, or lower-precedence factor is parenthesized.
  Adjacent parenthesized factors use juxtaposition: `(x - 3)(x - 2)`. Numeric
  literals never juxtapose (`2*3`, never `2 3`); a numeric coefficient
  juxtaposes a symbol or group (`3(x + 1)`). Explicit `*` is retained wherever
  juxtaposition would be ambiguous.
- **Powers, functions, radicals**: `(a + b)^2`, `a^(b + c)`, `sqrt(x + 1)`,
  `1/(x + 1)`; no bare multi-term exponent or radicand.
- **Complex, matrices, ODE calls**: `2 + 3*i`,
  `mat({mat_row({1},{2})},{mat_row({3},{4})})`, `y(0)`, `y'(0)`, `y''(0)`; no
  `matrix([1,2],[3,4])`, `y^0(0)`, `y^1(0)`, or `y^2(0)`. The matrix form is
  keyboard-protocol text that the UI lays out as a grid; prime notation is a
  didactic presentation form with a documented UI fallback.
- **RU+EN**: mathematical text is locale-neutral; only surrounding prose is
  localized. Both locales must render from the same `Expr`.
- **Golden corpus**: a pinned 300-expression fixture covers every precedence
  boundary, negative term, fraction, radical, complex value, matrix, and ODE
  call. Rust `Display` output is asserted exactly for all 300 entries;
  keyboard-protocol round-trip is asserted for standard infix/expression forms
  while matrix grid and prime-notation (`y'(0)`) entries assert exact display
  formatting without changing parser semantics.

### 1.4 Textbook Step-Depth & Obligation Contract (M5-03 / M5-04)

Each method gains explicit intermediate rewrites without changing its final
answer. Minimum content:

- **M1 arithmetic**: common denominator line, numerator rewrite, reduction line;
  exact arithmetic with the evaluated intermediate value.
- **M1 linear**: coefficient/constant identification, both-side operation with
  the inverse, like-term combination, division by the leading coefficient.
- **M1 quadratic**: standard form, explicit `a`, `b`, `c`, numeric
  `D = b^2 - 4ac` substitution, discriminant-sign conclusion, quadratic-formula
  substitution with `sqrt(D)`, radical simplification, root separation.
- **M2 equations**: denominator clearing per factor with domain constraints;
  radical isolate/square/extraneous-check; absolute-value case split; base
  alignment; log-rule expansion; parameter branch conditions.
- **M2 inequalities**: critical points, sign-chart intervals, exact test points,
  endpoint inclusion/exclusion.
- **M2 systems**: full per-method rewrites for substitution, elimination,
  Gaussian pivots/back-substitution, Cramer (each determinant), and matrix
  inverse (cofactor/adjugate/multiply), preserving row order.
- **M3**: chain/product/quotient derivative rewrites; limit substitution,
  factoring, L'Hopital numerator/denominator derivatives, Taylor terms;
  integration by substitution (`u`, `du`, back-substitution), by parts
  (`u`, `dv`, `v`, `du`), partial fractions; FTC bound evaluation; region splits.
- **M4**: complex rectangular-to-polar modulus/argument; matrix row operations,
  determinant expansion, inverse adjugate, characteristic polynomial and
  eigenvector substitution; series test comparison/ratio terms; conic
  completing the square and rotation; ODE integrating factor, separation,
  Bernoulli substitution, and 2nd-order particular ansatz.

No obligation is invented. Arithmetic/polynomial/formula rewrites reuse
`ExprIdentity` / `EqEquiv`; substitutions reuse `Substitution`; inequality sign
steps reuse `IntervalSignProof`; system row operations reuse `SystemEquivStep`;
calculus steps reuse `DerivativeCheck` / `AntiderivativeCheck` / `LimitCheck` /
`DefiniteIntegralCheck` / `AreaCheck`; M4 steps reuse `ComplexIdentity`,
`CombinatoricsCheck`, `MatrixCheck`, `SeriesCheck`, `ConicCheck`,
`FunctionAnalysisCheck`, and `OdeCheck`.

### 1.5 Explanation Catalog & "Why?" Contract (M5-02 / M5-05 / M5-06)

`crates/math-steps/data/explanations.json` keeps its current entry shape
(`arity`, `templates.default`, `templates.ru`) and grows by namespaced keys:

- `phase_<phase>` for every `PhaseId`;
- `substep_<method>_<n>` for textbook rewrites;
- `hint_<topic>_<n>` for didactic hints;
- `err_*` / `err_hint_*` for diagnostics and recovery.

Audit is exact, not advisory:

- both locales non-empty and phrase-identical in placeholder set;
- `placeholders(EN) == placeholders(RU) == {1..=arity}` with no gaps;
- every rule `explain_key` present and arity equal to `explain_args.len()`;
- total catalog `>= 3,020` keys; no duplicate or orphan keys.

A separate `crates/math-steps/data/theory_cards.json` is keyed by `RuleId`:

```text
{ "rule_id": { "formula": "ARG1 + ARG2 = ARG3",
               "text": { "en": "...", "ru": "..." },
               "example": { "before": "{2+3}", "after": "{5}" } } }
```

- Exactly 96 cards, one per built-in rule; unknown or missing ids fail CI.
- `formula` may use only `ARG1..ARGA` where `A` equals the rule's declared
  explanation arity; EN and RU prose are non-empty and original.
- `example` is a protocol pair. The audit matches the rule on `before`, rebuilds
  the step with the rule's declared obligation, and requires a `Proved`
  `verify_step`. Zero-hit kernel rules use the same direct rule-match path.
- Cards are embedded at compile time and exposed as
  `Catalog::theory_card(rule_id)`. `StepCard` gains
  `why: Option<TheoryCard>`; `StepCardDto` gains an additive, `serde(default)`
  `why` field. The existing UI Why sheet shows formula, text, and example, and
  falls back to step text when no card exists.

### 1.6 Metamorphic, Fuzz, Oracle & Release Gates

**Metamorphic (M5-07)** — stratified across all 58 methods:

| Invariant | Transformation | Comparison |
|---|---|---|
| Equation scaling | both sides `* k`, `k != 0` | same root/interval set |
| Term/row reordering | permute additive terms, system rows, or commutative factors (never non-commutative `Matrix` in `Mul`) | canonical equality |
| Matrix inverse | `A * A^-1 = I` for non-singular matrices (`det(A) != 0`) | exact identity |
| FTC round-trip | `d/dx(integral(f, x))` on indefinite symbolic integrals | equals `f` on active domain |
| Variable renaming | injective `x -> t` on problem and answer | renamed canonical equality |
| Sign flip | negate both sides / conjugate complex form | same solution set or conjugate form |
| Scalar factor | multiply a system row or equation by a nonzero scalar | same solution set |

Every applicable `(method, invariant)` pair must run at least one representative
case; inapplicable pairs carry an explicit, reviewed skip justification. Target
`>= 1,500` comparisons, 100% pass.

**Parser and keyboard-protocol fuzzing (M5-08)** — `fuzz/` targets:
`parse_protocol`, `protocol_to_expr`, `keyboard_lexer_infix`, and
`display_roundtrip`. A deterministic corpus of `>= 500` malformed, truncated,
deeply nested, oversized-token, Unicode, and budget-boundary inputs lives in the
repository and runs as an ordinary regression test. Release campaign:
`>= 2,500,000` executions per target (`>= 10,000,000` aggregate across 4 targets)
with zero panics, zero stack overflows, zero hangs, and zero resource-budget
bypasses (nesting depth, node count, or numeric digit limits). CI smoke runs
`>= 100,000` deterministic mutations in `cargo test`.

**Differential oracle (M5-09)** — expand from 1,346 to `>= 5,000` stratified
cases: M1/M2/M3/M4 curated corpora plus seedgen exports from `T0..T7` (and
bounded `T8` stress strata with per-tier quota caps so easy tiers cannot drown
hard strata). Strata
cover every topic, every `MethodId`, difficulty tier, and edge class (empty
set, identity, irrational, complex, singular, divergent). SymPy 1.14.0 remains
the independent truth source; no case may be derived from the Rust solver.
Agreement `>= 98%` with zero unexplained disagreements; the existing 1,346
cases remain at 100%.

**Seedgen audit (M5-09)** — `make seedgen-audit` in release mode must show
58/58 method coverage, zero open known solver gaps, the currently encoded
per-tier p99 latency budgets (unchanged, no loosening), and `>= 90%` mutation
kill rate across all answer/step mutation classes.

### 1.7 Explicit Non-Goals

| Excluded | Why excluded |
|---|---|
| New math topics, IR nodes, `MethodId`s, or `Obligation`s | Release quality only; contract stays at v0.5 |
| New YAML rules | 96 built-in rules are frozen; depth comes from phase plans |
| New locales | RU and EN remain the complete supported set |
| New seedgen families, tiers, or routing-version changes | `T0..T8` immutability and digest stability |
| Camera/OCR, word problems, telemetry, accounts | Product scope unchanged |
| Numeric fallback for exact answers | `Proved` discipline unchanged |

### 1.8 `v1.0.0` Acceptance Criteria

| ID | Gate |
|---|---|
| **AC-1** | 300-case display corpus exact; no `+ -`, no unparenthesized additive product factor; 100% Rust parse round-trip; RU/EN UI snapshots reviewed. |
| **AC-2** | Depth sequences present for 58/58 methods; every new step has an `Obligation` and passes independent verification; no final answer changes. |
| **AC-3** | `explanations.json >= 3,020` keys; exact RU/EN ARGn parity; exactly 96 theory cards with verified micro-examples. |
| **AC-4** | FFI DTO round-trips the theory card; UI Why toggle renders it in RU and EN with a text fallback. |
| **AC-5** | Metamorphic suite `>= 1,500` comparisons, 100% pass; skipped pairs reviewed. |
| **AC-6** | Parser/keyboard fuzz campaign `>= 10,000,000` executions, zero panics/overflows/budget bypasses; deterministic corpus green. |
| **AC-7** | Oracle `>= 5,000` cases, `>= 98%` agreement, zero unexplained; existing 1,346 cases still 100%. |
| **AC-8** | `make seedgen-audit` green: 58/58, zero open gaps, p99 budgets, `>= 90%` mutation kill; `T0..T8` digest unchanged. |
| **AC-9** | `make ci`, `make oracle`, `make bench`, and release-bundle scan green; zero modularity warnings; zero `.py` files in release bundles; tag `v1.0.0`. |

---

## 2. Task Breakdown (`M5-01` .. `M5-10`)

Wave rule: tasks in one wave touch disjoint files. A contract file is owned by
exactly one task per wave; later waves integrate by appending, never by
rewriting another task's module. Blind review is mandatory on every row marked
`[Review]`.

```text
Wave A (contracts)
  M5-01 Display precedence + golden corpus                      [Review]
  M5-02 Theory-card schema + loader + audit harness             [Review]

Wave B (depth; after M5-01)
  M5-03 M1-M2 textbook depth + obligations                      [Review]
  M5-04 M3-M4 textbook depth + alternative rewrites             [Review]

Wave C (independent; after Wave B and M5-02)
  M5-05 Catalog 3,020+ keys + 96 theory cards                    [Review]
  M5-06 FFI DTO + UI Why card wiring                             [Review]
  M5-07 Metamorphic property suite                               [Review]
  M5-08 Parser/keyboard fuzz campaign                            [Review]

Wave D (after Wave C)
  M5-09 5,000-case SymPy sweep + seedgen audit                   [Review]

Wave E (after Wave D)
  M5-10 Documentation, release notes, version, final gate
```

| Task | Scope, owned files & key deliverables | Min tests | Blind review | Definition of Done |
|---|---|---|---|---|
| **`M5-01`** | Precedence printer split into `crates/math-core/src/ast/expr_display.rs` plus `ast/display/{mod,prec,calc,m4}.rs`; owns `crates/math-core/tests/{display_corpus,display_roundtrip}.rs` and `crates/math-core/tests/fixtures/display_corpus.json`. Adds subtraction, juxtaposition, power/function/radical, complex, matrix, and ODE-call rules. | 40 | **Yes** | 300/300 corpus exact; all reviewed `cli_snapshots` updated for formatting only; Rust parse round-trip 100%; no IR/canon/verify diff. |
| **`M5-02`** | Create `crates/math-steps/src/theory.rs`, `crates/math-steps/data/theory_cards.json` (schema scaffold), `crates/math-steps/tests/{theory_schema,theory_audit}.rs`; modify `crates/math-steps/src/catalog.rs` (`TheoryCard`, `theory_card()`). Defines strict deserialization, duplicate/unknown-id rejection, exact ARGn parity, and direct rule-match + `verify_step` example checking. | 25 | **Yes** | Malformed fixtures rejected; valid fixture accepted; loader is compile-time embedded; zero new dependencies; no content data yet. |
| **`M5-03`** | M1/M2 depth. Owns `engine/{plan,plan_m2,plan_obligations,runner,runner_helpers,kernels,m1_kernels,eq_kernels,eq_kernels_trans,inequality,ineq_extra,ineq_param,ineq_param_quad,rational_eq,radical_eq,transcendental_eq,abs_eq,alg_eq,parametric,systems,systems_methods}.rs` and new `engine/steps_m1_m2.rs`. Adds coefficient/discriminant/formula, fraction, linear, equation, inequality, and per-method system rewrites. | 45 | **Yes** | Every new step `Proved`; M1/M2 primary and alternative sequences meet the depth checklist; answers unchanged; `make ci` zero warnings. |
| **`M5-04`** | M3/M4 depth. Owns `engine/plan_m3.rs`, new `engine/steps_m3_m4.rs`, and `engine/{deriv,deriv_rules,deriv_outer,limits,limits_asym,limits_helpers,taylor,taylor_series,integrate,integrate_kernel,integrate_table,integrate_parts,integrate_frac,integrate_trig,definite,definite_endpoint,area,complex,complex_polar,complex_roots,matrix,matrix_ops,matrix_eigen,series,series_conv,series_geo,series_power,conics,conics_props,conics_rot,functions,functions_domain,functions_asym,functions_extrema,ode,ode_classify,ode_first,ode_first_exact,ode_ivp,ode_ivp_solve,ode_second,ode_second_rhs,combinatorics,vector,m4_dispatch_complex_comb}.rs`. No edits to `plan.rs` or `plan_obligations.rs`. | 50 | **Yes** | Alternative methods show full intermediate rewrites; every new step `Proved`; ODE/IVP and matrix certificates recomputed; answers unchanged; `make ci` zero warnings. |
| **`M5-05`** | Owns `crates/math-steps/data/{explanations.json,theory_cards.json}` and `crates/math-steps/tests/{catalog_audit,catalog_m2,catalog_m3,catalog_m4,theory_audit,why_cards}.rs`. Adds `>= 3,020` namespaced keys and exactly 96 cards with formula, EN/RU prose, and verified micro-example. | 30 | **Yes** | Exact 96/96 rule coverage; ARGn parity; `>= 3,020` keys; micro-examples `Proved`; no duplicate/orphan keys; zero `ARGn` leakage in rendered UI tests. |
| **`M5-06`** | Owns `crates/math-steps/src/{card,render,render_m4,render_m4_text}.rs`, `crates/math-ffi/src/{dto,api,api_errors,alt_forms,lib}.rs`, `app/rust-bridge/tests/bridge_contract.rs`, and `app/shared/src/commonMain/kotlin/org/rustmath/{editor/io/TextToAstParser.kt,ui/screens/StepsScreen.kt,ui/i18n/UiStrings.kt}`. Adds `why` to `StepCard`/DTO, renders the theory card in the existing Why sheet, and fixes display parsing if the corpus exposes a gap. | 20 | **Yes** | DTO round-trip; RU/EN UI strings; fallback path; Kotlin consumes the display corpus; bridge contract green. |
| **`M5-07`** | Owns new `crates/math-core/tests/metamorphic/` and `metamorphic_suite.rs`, plus fixtures. Implements the seven invariants over all 58 methods. Root-cause fixes, when required, are allowed only in M5-03/M5-04 engine modules and must be minimal and reviewed. | 30 | **Yes** | `>= 1,500` comparisons; 100% pass; every skip documented; any fix is proven by the new test and leaves answers unchanged. |
| **`M5-08`** | Owns new `fuzz/` crate and targets, the fuzz usage note, `crates/math-core/tests/parser_fuzz_regression.rs`, `crates/math-core/tests/fixtures/parser_fuzz_corpus/`, and the root `Cargo.toml` `exclude = ["fuzz"]` entry. Targets parse, conversion, keyboard lexing/infix, and display round-trip. | 25 | **Yes** | Deterministic corpus `>= 500` green; release campaign `>= 10,000,000` executions; zero panics/stack overflows/budget bypasses; fuzz crate not in the runtime workspace. |
| **`M5-09`** | Owns `crates/math-oracle/{src,tests,fixtures}`, `tools/seedgen/src/{coverage,coverage_dto,known_gaps,oracle_check,oracle_eval,oracle_leak,oracle_sets,oracle_truth,export}.rs`, `tools/seedgen/tests/*`, and `Makefile`. Expands the corpus to `>= 5,000`, updates the audit target, and freezes seedgen routing. | 15 | **Yes** | Oracle agreement `>= 98%` with zero unexplained; old 1,346 still 100%; 58/58 coverage; zero open gaps; p99 budgets pass; mutation kill `>= 90%`; `T0..T8` digest unchanged. |
| **`M5-10`** | Owns `docs/{ARCHITECTURE,PLAN,known-gaps,RULES}.md`, `CHANGELOG.md`, `ROADMAP.md`, the top-level project overview, root `Cargo.toml`, and `Cargo.lock`. Records M5 contracts, closes known gaps, sets workspace version `1.0.0`, writes `[1.0.0]` release notes, and runs the final gate. | 5 | No | All AC-1..AC-9 evidenced; version/tag `v1.0.0`; docs consistent; `make ci`, oracle, audit, bench, and deny green; no commit or push performed by this milestone task. |

**Parallelism notes**

- M5-01 and M5-02 are independent: one owns the Rust printer, the other owns the
  content loader/schema.
- M5-03 and M5-04 split the engine at the M1/M2 vs M3/M4 boundary; `plan.rs`,
  `plan_obligations.rs`, and `runner*.rs` belong to M5-03 only.
- M5-05, M5-06, M5-07, and M5-08 touch data, FFI/UI, tests, and fuzz
  respectively; no shared contract file.
- M5-09 must run after depth, content, and fuzz stabilize so the 5,000-case
  sweep measures the release candidate, not an intermediate state.
- M5-10 runs last and is the only task allowed to change versions or release
  documentation.

---

## 3. Verification & Regression Risk Register

### 3.1 Verification Matrix

| Command | Gate |
|---|---|
| `cargo fmt --all -- --check` | formatting clean |
| `cargo clippy --workspace --all-targets -- -D warnings` | zero lints |
| `cargo test --workspace --exclude math-oracle` | all unit/integration/snapshot tests |
| `make modularity` | zero warnings; 350/500 LOC caps; crate boundaries |
| `make oracle` | SymPy 1.14.0 differential corpus |
| `make seedgen-audit` | 58/58 coverage, gaps, p99, mutation gate |
| `cargo fuzz run <target>` | bounded CI smoke plus release campaign |
| `make bench` | latency and peak-memory budgets |
| `cargo deny check` | dependency licences |
| release-bundle scan | zero `.py` files, no dev-only assets |

### 3.2 Regression & Risk Register

| Risk | Impact | Mitigation |
|---|---|---|
| New display form breaks CLI snapshots or the UI parser | M1-M4 presentation regressions | 300-expression golden corpus, Rust round-trip, shared corpus in Kotlin tests, snapshot diffs reviewed as formatting-only. |
| New intermediate steps break existing step counts or snapshots | M1-M4 golden regressions | Additive phase steps only; snapshot updates require a line-by-line review and an unchanged-answer assertion. |
| A depth step is emitted without a real certificate | False `Proved` | Reuse existing `Obligation`s; every step rebuilt through `verify_step`; adversarial mutation per new step class rejects forged rewrites. |
| Theory-card formula drifts from the rule | Misleading didactics | CI binds cards to exactly 96 rules, exact ARGn arity, sentence parity, and a `Proved` micro-example. |
| Catalog key growth causes missing/duplicate translations | UI blank text or `ARGn` leakage | Namespaced keys, exhaustive `>= 3,020` audit, exact placeholder sets, no unreferenced keys. |
| Seedgen routing changes break reproducibility | Non-replayable QA evidence | Freeze families, tiers, and `LADDER_VERSION`; `T0..T8` digest regression; no new family registration in M5. |
| Oracle expansion leaks solver truth or overweights easy strata | Inflated agreement | Independent SymPy truth, per-topic/tier quota caps, leak-hygiene checks, enumerated disagreements with owners. |
| Fuzz finds a deep-nesting stack overflow or budget bypass | Crash or resource exhaustion | Depth and size guards at parse/convert boundaries, deterministic corpus, release campaign with zero-tolerance gate. |
| Metamorphic transforms are mathematically invalid for a domain | False test failures | Apply transformations only on licensed domains; exact comparison, reviewed skip list, inverse mapping for renames. |
| Depth logic pushes files over the LOC caps | Modularity gate failure | New `steps_*` modules, one concern per file, split before adding; `make modularity` on every task. |
| UI theory card diverges between RU and EN | Inconsistent product | Single DTO, locale-tagged strings, bridge contract test, screenshot/text snapshot for both locales. |
| Release docs claim behavior not implemented | Contract drift | M5-10 derives docs from the final DTO/audit output; AC evidence links to commands, not prose claims. |

### 3.3 Snapshot & Immutability Policy

1. Existing `insta` snapshots may change only in reviewed display formatting
   (`M5-01`) or reviewed textbook intermediate-step additions (`M5-03`/`M5-04`,
   with an unchanged-answer assertion and line-by-line diff); any unreviewed
   change to `method_id`, `answer`, `verified`, or `confidence` is a release
   blocker.
2. Seedgen `T0..T8` outputs, family ids, local seeds, and routing digests are
   immutable. M5 adds no families; the audit uses existing families only.
3. Oracle fixtures are append-only for M1-M4; existing 1,346 cases may not be
   edited to obtain agreement. A changed expectation requires an explicit
   `docs/known-gaps.md` entry and review.
4. Every new step class gets one negative test that mutates the `after` term and
   proves rejection; every new theory-card class gets one negative test with a
   wrong arity or unknown rule id.
5. No task commits or pushes. The final tag is created only after M5-10's gate
   is green and reviewed.
