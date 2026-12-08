# Rule DSL and Rule Registry (M1 + M2 + M3 + M4 + M5)

Rules are declarative YAML documents embedded at compile time by
`crates/math-core/src/rules/registry.rs` (`include_str!`, no `build.rs`, no
runtime filesystem access). `RuleRegistry::builtin()` parses, validates and
sorts them deterministically.

## Schema

A rule mirrors `docs/PLAN.md` §3.1:

```yaml
id: move_const_right          # unique snake_case id
version: 1
topic: linear_equations       # arithmetic | linear_equations | quadratic_equations |
                              # polynomials | powers_and_logs | rational_expressions |
                              # absolute_equations | exponential_equations |
                              # logarithmic_equations | parametric_equations |
                              # radical_equations | rational_equations |
                              # inequalities | linear_systems
phase: move_consts_right      # closed PhaseId
methods: [linear_standard]    # one or more closed MethodId values
priority: 100
match: "$lhs + $c = $rhs"     # pattern, mutually exclusive with kernel
rewrite: "$lhs = $rhs - $c"
kernel: null                  # optional Rust hook instead of match/rewrite
require: []                   # predicates, all ANDed
domain_add: []                # guards added by the rule
obligation: { kind: eq_add_sub }
explain_key: rel_move_right_const_eq
explain_args: ["$c"]
tests:
  positive: []                # must be non-empty
  negative: []                # must be non-empty
  domain_boundary: []         # must be non-empty
```

`validate()` rejects duplicate ids, `version != 1`, empty `methods`, empty test
sections, malformed patterns, a missing kernel/match+rewrite body, and any
metavariable in `rewrite`, `explain_args`, `domain_add` or `obligation`
templates that is not bound by `match` (or by the implicit `$target`).

## Pattern language

```ebnf
pattern  := expr_pat ("=" | "!=" | "<" | "<=" | ">" | ">=") expr_pat
          | expr_pat
expr_pat := term_pat (("+" | "-") term_pat)*
term_pat := factor_pat (("*" | "/") factor_pat)*
factor_pat := atom_pat ("^" factor_pat)?
atom_pat := METAVAR | INT | FUNC "(" expr_pat ("," expr_pat)? ")" | "(" expr_pat ")"
```

`FUNC` is one of the typed pattern functions:

| Function | Arity | `FuncKind` | Meaning |
|---|---|---|---|
| `sqrt` | 1 | `Sqrt` | square root |
| `abs` | 1 | `Abs` | absolute value |
| `root` | 2 | `Root` | `root(n, x)` = `n`-th root of `x` |
| `ln` | 1 | `Ln` | natural logarithm |
| `log10` | 1 | `Log10` | base-10 logarithm |
| `log` | 2 | `Log` | `log(x, base)` |

`-` desugars to `+ (-1) *` and `/` to `* (...)^(-1)`, matching canonical
`Expr`. Sums and products match as canonical n-ary nodes: a binary pattern is
tried against every ordered partition of the actual terms in canonical index
order, capped at `MAX_BINDINGS_PER_RULE = 32`. Repeated metavariables require
structural equality. `Expr::Opaque` is never matched.

## Closed predicate vocabulary (16)

| Predicate | Arity | Semantics |
|---|---|---|
| `is_integer` | 1 | expression is `Expr::Int` |
| `is_rational` | 1 | expression is `Expr::Int` or `Expr::Rat` |
| `is_constant` | 1 | contains no symbol and no opaque subtree |
| `is_zero` | 1 | `canon(expr) == Int(0)` |
| `is_nonzero` | 1 | nonzero numeric value or a matching domain guard |
| `is_free_of` | 2 | variable does not occur in the expression |
| `contains_var` | 2 | variable occurs at least once |
| `gcd_gt_one` | 2 | both integers and `gcd(abs(a), abs(b)) > 1` |
| `is_perfect_square` | 1 | non-negative integer/rational with exact root |
| `degree_eq` | 3 | polynomial degree in the variable equals a `u8` literal |
| `has_rational_roots` | 3 | discriminant `b^2 - 4ac` is a non-negative rational square |
| `is_positive` | 1 | positive exact surd or a matching `Constraint::Positive` guard |
| `is_negative` | 1 | negative exact surd or a matching `Constraint::Negative` guard |
| `is_rational_expr` | 2 | rational expression in the variable; numerator and bounded denominator |
| `is_even_int` | 1 | expression is an exact even integer |
| `is_odd_int` | 1 | expression is an exact odd integer |

The predicate evaluator is closed: unknown names, wrong arities and unbounded
polynomials are rejected as `RuleError::InvalidPredicate`.

## Built-in rules

The registry embeds 96 rules in twenty-one packs: arithmetic/fractions, linear
equations and quadratic equations (M1); polynomials, powers/roots/logs,
rational expressions, M2 equations, inequalities and linear systems (M2);
trigonometry, derivatives, limits, integrals and area under curves (M3); and
complex numbers, combinatorics, matrices/vectors, series, conics, function
properties and ODEs (M4). Arithmetic rules use `phase: eval_exact_arith` for
integer identities and `phase: reduce_fractions` for fraction rewrites.

M5 freezes this rule set. It adds no YAML rule and no `MethodId`; every
intermediate step is produced by an existing phase plan and an existing rule.

### Arithmetic and fractions (`rules/arithmetic/`)

| Rule | Phase | Pattern | Rewrite | Domain guard |
|---|---|---|---|---|
| `add_int` | `eval_exact_arith` | `$a + 0` | `$a` | none |
| `sub_int` | `eval_exact_arith` | `$a - 0` | `$a` | none |
| `mul_int` | `eval_exact_arith` | `$a * 1` | `$a` | none |
| `div_exact` | `eval_exact_arith` | `$a / 1` | `$a` | none |
| `pow_int` | `eval_exact_arith` | `$a ^ 1` | `$a` | none |
| `sqrt_perfect_square` | `eval_exact_arith` | `sqrt($a ^ 2)` | `abs($a)` | none |
| `reduce_fraction` | `reduce_fractions` | `$p / $p` | `1` | `$p != 0` |
| `add_fractions_common_denom` | `reduce_fractions` | `($a / $d) + ($b / $d)` | `($a + $b) / $d` | `$d != 0` |
| `mul_fractions` | `reduce_fractions` | `($a / $b) * ($c / $d)` | `($a * $c) / ($b * $d)` | `$b != 0`, `$d != 0` |
| `div_fractions` | `reduce_fractions` | `($a / $b) / ($c / $d)` | `($a * $d) / ($b * $c)` | `$b != 0`, `$c != 0`, `$d != 0` |

Exact integer and surd evaluation (`2+3*4`, `2^3^2`, `sqrt(12) -> 2*sqrt(3)`,
division by zero rejection) is performed by the arithmetic kernel phases and is
independently re-checked by `verify`.

### Linear equations (`rules/linear_equations/`)

The seven linear rules cover expansion, variable and constant movement, like-term
combination, coefficient division, and the two terminal degeneracies. They run
only under `MethodId::LinearStandard`; every emitted step is independently
checked by `verify`.

| Rule | Phase | Pattern | Rewrite | Obligation | Domain guard |
|---|---|---|---|---|---|
| `expand_linear_parens` | `normalize_sides` | `$a * ($b + $c) = $d` | `$a * $b + $a * $c = $d` | `eq_add_sub` | none |
| `move_var_left` | `move_vars_left` | `$lhs = $rhs + $v` | `$lhs - $v = $rhs` | `eq_add_sub` | none |
| `move_const_right` | `move_consts_right` | `$lhs + $c = $rhs` | `$lhs = $rhs - $c` | `eq_add_sub` | none |
| `combine_linear_terms` | `combine_like_terms` | `$a * $target + $b * $target = $rhs` | `($a + $b) * $target = $rhs` | `eq_add_sub` | none |
| `divide_leading_coeff` | `divide_leading_coeff` | `$a * $target = $b` | `$target = $b * $a^(-1)` | `eq_scale { factor: $a }` | none |
| `linear_no_solution` | `combine_like_terms` | `$c = $d` (both constant) | `0 = $d - $c` | `no_solution_proof` | none |
| `linear_identity` | `combine_like_terms` | `$c = $c` | `0 = 0` | `identity_proof` | none |

`expand_linear_parens` and `divide_leading_coeff` require a constant, nonzero
distributive/leading factor. `move_var_left` requires the right addend to carry
the target variable while the remaining right side does not. The two degeneracy
rules share the `combine_like_terms` phase; the planner falls back to the
`kernel_verify_answer` kernel for `0 = c` and `0 = 0`.

### Quadratic equations (`rules/quadratic_equations/`)

The eight quadratic rules cover standard-form normalization, the `a = 0`
degeneracy, discriminant computation, both real-root formula branches, the
double root, real no-solution, rational factorisation, and zero-product
splitting. Factorable quadratics are solved by `QuadraticFactoring` first and
`QuadraticFormula` as an independently verified alternative; irrational roots
stay in exact `Q(sqrt(d))`.

`quad_standard_form` and `quad_degenerate_linear` are declarative pattern
rules. The remaining algorithmic steps delegate to their plan kernel through
the optional `kernel` hook, keeping the auditable metadata and test matrix in
YAML while the exact arithmetic lives in `engine/kernels.rs`.

| Rule | Phase | Pattern / kernel | Rewrite / branch | Obligation |
|---|---|---|---|---|
| `quad_standard_form` | `normalize_standard_form` | `$lhs = $rhs` | `$lhs - $rhs = 0` | `eq_add_sub` |
| `quad_degenerate_linear` | `normalize_standard_form` | `($a * $target ^ 2 + $b) + $c = 0` with `$a = 0` | `$b + $c = 0` | `eq_add_sub` |
| `quad_discriminant` | `compute_discriminant` | kernel `compute_discriminant` | exact `b^2 - 4ac` | `substitution` |
| `quad_formula_two_real` | `apply_quadratic_formula` | kernel `quadratic_formula_two_real` | two distinct real roots | `root_isolation { degree: 2 }` |
| `quad_formula_double_root` | `apply_quadratic_formula` | kernel `quadratic_formula_double_root` | one root, multiplicity 2 | `root_isolation { degree: 2 }` |
| `quad_no_real_roots` | `apply_quadratic_formula` | kernel `quadratic_no_real_roots` | real no-solution proof | `no_solution_proof` |
| `quad_factor_rational` | `factor_quadratic` | kernel `factor_quadratic` | `a * (x - r1) * (x - r2) = 0` | `root_isolation { degree: 2 }` |
| `quad_zero_product` | `zero_product_split` | kernel `zero_product_split` | split linear factors | `substitution` |

Every emitted quadratic step is independent of the rule pack: the verifier
substitutes roots into the original equation and checks Vieta totals with exact
multiplicities in `Q(sqrt(d))`. A negative discriminant is certified as
`NoSolution { base_set: Real }` by `NoSolutionProof`; `a = 0` is classified as
a linear equation and solved by `LinearStandard`.

## M2 rule packs

The six M2 packs add 31 rules. Pattern rules compile to the same matcher as
M1; kernel rules keep the auditable metadata and test matrix in YAML while the
algorithmic work lives in a named plan kernel.

### Polynomials (`rules/polynomials/`)

| Rule | Phase | Mode | Rewrite / effect | Obligation |
|---|---|---|---|---|
| `poly_expand` | `eval_exact_arith` | kernel `poly_expand` | expand products into canonical polynomial form | `expr_identity` |
| `poly_factor_common` | `factor_polynomial` | pattern `$a * $b + $a * $c` | `$a * ($b + $c)` | `expr_identity` |
| `poly_diff_squares` | `factor_polynomial` | pattern `$a ^ 2 - $b ^ 2` | `($a - $b) * ($a + $b)` | `expr_identity` |
| `poly_factor_rational_roots` | `factor_polynomial` | kernel `poly_factor_rational_roots` | rational-root factorisation | `expr_identity` |

### Powers, roots and logs (`rules/powers_logs/`)

All six rules run under `powers_logs_standard`.

| Rule | Phase | Mode | Rewrite / effect | Obligation |
|---|---|---|---|---|
| `pow_same_base_mul` | `simplify_radicals` | pattern `$a ^ $b * $a ^ $c` | `$a ^ ($b + $c)` | `expr_identity` |
| `abs_nonnegative_arg` | `simplify_radicals` | pattern `abs($a ^ $n)` | `$a ^ $n` | `expr_identity` |
| `exp_zero_or_one` | `simplify_radicals` | pattern `e ^ 0` | `1` | `expr_identity` |
| `root_nth_exact` | `simplify_radicals` | kernel `powers_logs_simplify` | exact `n`-th root extraction | `expr_identity` |
| `log_exact_power` | `apply_log_rules` | pattern `log($a ^ $b, $a)` | `$b` | `expr_identity` |
| `log_product_to_sum` | `apply_log_rules` | pattern `log($a * $b, $c)` | `log($a, $c) + log($b, $c)` | `expr_identity` |

### Rational expressions (`rules/rational_expr/`)

These two rules run under `rational_standard`.

| Rule | Phase | Mode | Effect | Obligation |
|---|---|---|---|---|
| `rational_cancel_gcd` | `reduce_fractions` | kernel `rational_cancel_gcd` | cancel a common polynomial factor | `expr_identity` |
| `rational_combine_common_denom` | `combine_fractions` | kernel `rational_together` | combine terms over a common denominator | `expr_identity` |

### M2 equations (`rules/equations_m2/`)

| Rule | Phase | Method | Kernel | Obligation |
|---|---|---|---|---|
| `poly_higher_factor_roots` | `verify_answer` | `higher_poly_rational_roots` | `higher_poly_solve` | `domain_filter` |
| `rational_eq_clear_denom` | `filter_domain_roots` | `rational_eq_standard` | `rational_eq_solve` | `domain_filter` |
| `radical_eq_isolate_square` | `filter_domain_roots` | `radical_eq_isolate_square` | `radical_eq_solve` | `domain_filter` |
| `exp_eq_same_base` | `filter_domain_roots` | `exponential_eq_standard` | `exp_eq_solve` | `domain_filter` |
| `log_eq_exponentiate` | `filter_domain_roots` | `logarithmic_eq_standard` | `log_eq_solve` | `domain_filter` |
| `abs_eq_split_cases` | `filter_domain_roots` | `absolute_eq_split` | `abs_eq_solve` | `domain_filter` |
| `param_eq_case_split` | `analyze_parameters` | `parametric_standard` | `param_eq_solve` | `parametric_case_split` |

The first six kernels emit candidate roots and a `DomainFilter` obligation; the
verifier independently rejects extraneous candidates (poles, negative radicals,
invalid log arguments, impossible absolute cases). `param_eq_case_split` emits
the minimal verified branch tree for a degree-one or degree-two equation in the
target variable.

### Inequalities (`rules/inequalities/`)

| Rule | Phase | Method | Priority | Kernel / effect | Obligation |
|---|---|---|---|---|---|
| `ineq_linear_isolate` | `divide_leading_coeff` | `inequality_linear` | 120 | isolate the linear interval | `inequality_preserved` |
| `ineq_linear_flip_negative` | `divide_leading_coeff` | `inequality_linear` | 110 | negative coefficient, direction flips | `inequality_preserved` (`flipped: true`) |
| `ineq_poly_sign_chart` | `build_sign_chart` | `inequality_sign_chart` | 120 | polynomial sign chart | `interval_sign_proof` |
| `ineq_rational_sign_chart` | `build_sign_chart` | `inequality_sign_chart` | 110 | rational sign chart with poles | `interval_sign_proof` |
| `ineq_abs_split` | `build_sign_chart` | `inequality_abs_split` | 120 | absolute-value split | `interval_sign_proof` |
| `ineq_param_case_split` | `analyze_parameters` | `inequality_parametric` | 100 | single-parameter branch tree | `parametric_case_split` |

Transcendental single-step inequalities (`root`, `abs`, powers) are driven by
the `InequalityTranscendental` plan kernel `ineq_transcendental_solve` without a
declarative YAML rule; each emitted interval is still checked by
`IntervalSignProof`.

### Linear systems (`rules/systems/`)

| Rule | Phase | Method | Priority | Kernel | Obligation |
|---|---|---|---|---|---|
| `system_gaussian_rref` | `eliminate_variable` | `system_gaussian` | 100 | `system_gaussian_rref` | `system_equiv_step` |
| `system_substitution` | `eliminate_variable` | `system_substitution` | 90 | `system_substitution` | `system_equiv_step` |
| `system_elimination` | `eliminate_variable` | `system_elimination` | 80 | `system_elimination` | `system_equiv_step` |
| `system_cramer` | `compute_determinants` | `system_cramer` | 100 | `system_cramer` | `system_equiv_step` |
| `system_matrix_inverse` | `invert_matrix` | `system_matrix_inverse` | 100 | `system_matrix_inverse` | `system_equiv_step` |
| `system_parametric_split` | `analyze_parameters` | `system_parametric` | 100 | `system_parametric_solve` | `parametric_case_split` |

The numeric system methods share one exact rational Gauss-Jordan kernel; the
primary `SystemGaussian` solution is paired with four independently verified
alternatives (`SystemSubstitution`, `SystemElimination`, `SystemCramer`,
`SystemMatrixInverse`) when the matrix is square and nonsingular.

## M2 kernels

`KNOWN_KERNELS` in `rules/mod.rs` closes the kernel vocabulary. The M2 hooks
are: `poly_expand`, `poly_factor_rational_roots`, `rational_together`,
`rational_cancel_gcd`, `powers_logs_simplify`, `higher_poly_solve`,
`rational_eq_solve`, `radical_eq_solve`, `exp_eq_solve`, `log_eq_solve`,
`abs_eq_solve`, `param_eq_solve`, `ineq_linear_solve`, `ineq_poly_sign_chart`,
`ineq_rational_sign_chart`, `ineq_abs_solve`, `ineq_transcendental_solve`,
`ineq_param_solve`, `system_gaussian_rref`, `system_substitution`,
`system_elimination`, `system_cramer`, `system_matrix_inverse` and
`system_parametric_solve`.

## Explanation keys and arities

Every arithmetic rule maps to one `math-steps` explanation key. M1-12 must
provide exactly these arities and `ARG1..ARGn` substitutions:

| Rule | `explain_key` | `explain_args` | Arity |
|---|---|---|---|
| `add_int` | `add` | `[]` | 0 |
| `sub_int` | `sub` | `[]` | 0 |
| `mul_int` | `mul` | `[]` | 0 |
| `div_exact` | `div` | `[]` | 0 |
| `pow_int` | `pow` | `[]` | 0 |
| `sqrt_perfect_square` | `sqrt_perfect` | `[]` | 0 |
| `reduce_fraction` | `frac_reduce` | `["$p"]` | 1 |
| `add_fractions_common_denom` | `frac_add_common` | `["$d"]` | 1 |
| `mul_fractions` | `frac_mul` | `[]` | 0 |
| `div_fractions` | `frac_div` | `[]` | 0 |

Each rule ships positive, negative and domain-boundary matrices, executed by
`crates/math-core/tests/rules_arithmetic.rs` (arithmetic pack),
`crates/math-core/tests/rules_quadratic.rs` (quadratic pack) and
`crates/math-core/tests/rules_dsl.rs` (spike rules).

The linear pack maps to these `math-steps` keys; M1-12 must provide the same
arities and `ARG1..ARGn` substitutions:

| Rule | `explain_key` | `explain_args` | Arity |
|---|---|---|---|
| `expand_linear_parens` | `rel_expand_parens` | `["$a"]` | 1 |
| `move_var_left` | `rel_move_left_var_eq` | `["$v"]` | 1 |
| `move_const_right` | `rel_move_right_const_eq` | `["$c"]` | 1 |
| `combine_linear_terms` | `rel_combine_linear_terms` | `["$a", "$b"]` | 2 |
| `divide_leading_coeff` | `rel_divide_leading_coeff` | `["$a"]` | 1 |
| `linear_no_solution` | `rel_linear_no_solution` | `["$c", "$d"]` | 2 |
| `linear_identity` | `rel_linear_identity` | `[]` | 0 |

The linear matrices and end-to-end `solve()` cases live in
`crates/math-core/tests/rules_linear.rs`. Every solved linear form must report
`Confidence::Proved`, with `RootIsolation { degree: 1 }` for a unique root,
`NoSolutionProof` for `0 = c`, and `IdentityProof` for `0 = 0`.

The quadratic pack maps to these `math-steps` keys; M1-12 must provide the same
arities and `ARG1..ARGn` substitutions:

| Rule | `explain_key` | `explain_args` | Arity |
|---|---|---|---|
| `quad_standard_form` | `quad_move_terms_left` | `[]` | 0 |
| `quad_degenerate_linear` | `quad_degenerate_linear` | `[]` | 0 |
| `quad_discriminant` | `quad_discriminant` | `[]` | 0 |
| `quad_formula_two_real` | `quad_formula_two_real` | `[]` | 0 |
| `quad_formula_double_root` | `quad_formula_double_root` | `[]` | 0 |
| `quad_no_real_roots` | `quad_no_real_roots` | `[]` | 0 |
| `quad_factor_rational` | `quad_factor_rational` | `[]` | 0 |
| `quad_zero_product` | `quad_zero_product` | `[]` | 0 |

The quadratic matrices and end-to-end `solve()` cases live in
`crates/math-core/tests/rules_quadratic.rs`. Factorable quadratics must expose
both methods (`alternatives.len() == 1`), irrational roots are verified
symbolically in `Q(sqrt(d))`, double roots carry `multiplicity: 2`, and
`D < 0` must yield `Answer::NoSolution { base_set: BaseSet::Real }`.

## Milestone 3 Calculus Rule Packs (16 Rules)

### Trigonometry (`rules/trig/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `trig_eval_exact` | `trig_evaluate` | `trig_evaluate` | `expr_identity` |

### Derivatives (`rules/derivatives/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `deriv_basic` | `differentiate_step` | `deriv_solve` | `derivative_check` |
| `deriv_product_quotient_chain` | `differentiate_step` | `deriv_solve` | `derivative_check` |
| `deriv_higher_order` | `differentiate_step` | `deriv_higher_order` | `derivative_check` |

### Limits (`rules/limits/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `limit_direct` | `limit_substitute` | `limit_direct` | `limit_check` |
| `limit_algebraic` | `limit_simplify` | `limit_algebraic` | `limit_check` |
| `limit_lhopital` | `limit_apply_lhopital` | `limit_lhopital` | `limit_check` |
| `limit_taylor` | `limit_expand_series` | `limit_taylor` | `limit_check` |

### Integrals (`rules/integrals/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `integrate_table` | `integrate_step` | `integrate_table` | `antiderivative_check` |
| `integrate_substitution` | `integrate_step` | `integrate_substitution` | `antiderivative_check` |
| `integrate_by_parts` | `integrate_step` | `integrate_by_parts` | `antiderivative_check` |
| `integrate_partial_fractions` | `integrate_step` | `integrate_partial_fractions` | `antiderivative_check` |
| `integrate_definite` | `integrate_eval_bounds` | `integrate_definite` | `definite_integral_check` |
| `eval_bar_solve` | `integrate_eval_bounds` | `eval_bar_solve` | `definite_integral_check` |
| `integrate_improper` | `integrate_eval_bounds` | `integrate_improper` | `definite_integral_check` |

### Area Under Curves (`rules/area/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `area_split_zeros` | `split_at_zeros` | `area_split_zeros` | `area_check` |

## Milestone 4 Advanced-Topic Rule Packs (24 Rules)

The M4 packs follow the same schema, validation, and test-matrix contract as the
M1-M3 packs. Every M4 rule is kernel-backed; the `obligation` column names the
independent certificate that `verify()` must prove.

### Complex numbers (`rules/complex/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `complex_arith_eval` | `complex_normalize` | `complex_arith_eval` | `complex_identity` |
| `complex_polar_form` | `complex_to_polar` | `complex_polar_form` | `complex_identity` |
| `complex_poly_roots` | `complex_normalize` | `complex_poly_roots` | `substitution` |

### Combinatorics (`rules/combinatorics/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `comb_factorial_eval` | `comb_evaluate` | `comb_factorial_eval` | `combinatorics_check` |
| `comb_choose_perm_eval` | `comb_evaluate` | `comb_choose_perm_eval` | `combinatorics_check` |
| `comb_binomial_expand` | `binomial_expand` | `comb_binomial_expand` | `combinatorics_check` |

### Matrices and vectors (`rules/matrices/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `matrix_arith_eval` | `matrix_reduce` | `matrix_arith_eval` | `matrix_check` |
| `matrix_det_eval` | `matrix_reduce` | `matrix_det_eval` | `matrix_check` |
| `matrix_inverse_eval` | `matrix_reduce` | `matrix_inverse_eval` | `matrix_check` |
| `matrix_rank_eval` | `matrix_nullspace` | `matrix_rank_eval` | `matrix_check` |
| `matrix_eigen_eval` | `matrix_char_poly` | `matrix_eigen_eval` | `matrix_check` |
| `vector_ops_eval` | `vector_compute` | `vector_ops_eval` | `matrix_check` |

### Sums and series (`rules/series/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `sum_finite_eval` | `sum_closed_form` | `sum_finite_eval` | `series_check` |
| `series_convergence_test` | `series_test_convergence` | `series_convergence_test` | `series_check` |
| `series_power_radius` | `series_find_radius` | `series_power_radius` | `series_check` |

### Conic sections (`rules/conics/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `conic_classify_canonical` | `conic_complete_square` | `conic_classify_canonical` | `conic_check` |

### Function properties (`rules/functions/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `func_analyze_properties` | `func_study_property` | `func_analyze_properties` | `function_analysis_check` |

### Differential equations (`rules/odes/`)

| Rule | Phase | Kernel | Obligation |
|---|---|---|---|
| `ode_first_separable` | `ode_solve_general` | `ode_first_separable` | `ode_check` |
| `ode_first_linear` | `ode_solve_general` | `ode_first_linear` | `ode_check` |
| `ode_first_bernoulli` | `ode_solve_general` | `ode_first_bernoulli` | `ode_check` |
| `ode_first_homogeneous` | `ode_solve_general` | `ode_first_homogeneous` | `ode_check` |
| `ode_first_exact` | `ode_solve_general` | `ode_first_exact` | `ode_check` |
| `ode_second_const_coeff` | `ode_solve_general` | `ode_second_const_coeff` | `ode_check` |
| `ode_cauchy_euler` | `ode_solve_general` | `ode_cauchy_euler` | `ode_check` |
| `ode_higher_order` | `ode_solve_general` | `ode_higher_order` | `ode_check` |
| `ode_system_2x2` | `ode_system_solve` | `ode_system_2x2` | `ode_system_check` |
| `laplace_direct` | `laplace_direct` | `laplace_direct` | `laplace_check` |
| `laplace_inverse` | `laplace_inverse` | `laplace_inverse` | `laplace_check` |
| `ode_apply_ivp` | `ode_apply_ivp` | `ode_apply_ivp` | `ode_check` |

## M5 theory cards, explanations & display

Every one of the 96 built-in rules has exactly one verified theory card in
`crates/math-steps/data/theory_cards.json`:

```text
{ "<rule_id>": { "formula": "ARG1 + ARG2 = ARG3",
                 "text": { "en": "...", "ru": "..." },
                 "example": { "before": "{2+3}", "after": "{5}" } } }
```

The card formula may reference only `ARG1..ARGn` for the rule's declared
explanation arity. EN and RU prose are both non-empty, and each micro-example
is matched through the rule and requires a `Proved` `verify_step`. Cards are
embedded at compile time and exposed through `Catalog::theory_card(rule_id)`;
the additive `StepCard::why` / `StepCardDto::why` path carries the localized
card to the UI, which falls back to the step text when no card exists.

`crates/math-steps/data/explanations.json` holds 3,201 RU/EN keys. The audit
enforces non-empty text in both locales, identical placeholder sets, exact
`{1..=arity}` coverage with no gaps, and an `explain_key` for every rule whose
arity equals `explain_args.len()`. Namespaced keys cover phases
(`phase_<phase>`), textbook substeps (`substep_<method>_<n>`), hints
(`hint_<topic>_<n>`), and diagnostics (`err_*` / `err_hint_*`).

M5 rendering is precedence-aware and presentation-only: `Expr::Display` is
implemented in `crates/math-core/src/ast/expr_display.rs` and its
`ast/expr_display/` submodules, pinned by a 303-case golden corpus. It never
feeds canonical ordering, hashing, verification, or answers. The dev-only
`fuzz/` crate exercises `parse_protocol`, `protocol_to_expr`,
`keyboard_lexer_infix`, and `display_roundtrip`; its 545-input deterministic
corpus lives in `crates/math-core/tests/fixtures/parser_fuzz_corpus.txt` and runs
as an ordinary regression test.

## Test execution contract

The test matrices use the same basis as the planner: protocol input is parsed
and converted to `Expr` (`parse_protocol` -> `to_expr`), one rule is applied
before canonicalization, and results are compared structurally. Negative and
boundary cases assert that no binding survives the rule's `require` predicates.
Composite arithmetic expressions are additionally solved through `solve()` and
audited with `verify()`; every accepted result must report
`Confidence::Proved`.
