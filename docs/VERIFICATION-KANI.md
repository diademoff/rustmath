# Formal TCB Hardening with Kani (`v1.1.0` → `v3.0.0`)

RustMath scopes bounded model checking with [Kani](https://model-checking.github.io/kani/)
strictly to the compact **Trusted Computing Base (TCB)** inside `math-core`,
rather than the full symbolic rule search engine. All proof harnesses live under
`crates/math-core/src/kani_proofs/` behind `#[cfg(kani)]` and add zero runtime
dependencies or binary overhead.

## Running the Proof Suite

Install Kani once (`cargo install --locked kani-verifier && cargo kani setup`),
then run:

```bash
make kani
# or run a single harness:
cargo kani -p math-core --lib --harness eq_scale_rejects_zero_factor_and_unguarded_symbol
```

Verified with **Kani 0.68.0** and **CBMC 6.11.0** (`32/32` harnesses passing, `0` failures).

## Verified TCB Proof Harnesses (32 total)

### 1. `Expr::Ord` Total-Order Axioms (`crates/math-core/src/kani_proofs/ord_proofs.rs`)
| Harness | Bounded Scope & Property Proved |
|---|---|
| `ord_int_leaves_satisfy_total_order_axioms` | All triples `(x, y, z) in [-3, 3]^3`: reflexivity, antisymmetry, transitivity, `PartialOrd`/`Eq` consistency, and exact agreement with `i8::cmp`. |
| `ord_rel_depth2_composites_satisfy_total_order_axioms` | Depth-2 `Rel(RelOp, Const, Const)` triples across all 6 relation operators and 3 constants: reflexivity, antisymmetry, transitivity, `PartialOrd`/`Eq` consistency. |
| `ord_limit_composites_satisfy_total_order_axioms` | Depth-2 `Limit { body, point, dir }` triples across all 3 limit directions: reflexivity, antisymmetry, transitivity, `PartialOrd`/`Eq` consistency. |
| `ord_rank_maps_all_nineteen_variants_injectively` | Exhaustive check over all 19 `Expr` variants: `ord::rank` maps variant `i` injectively to `i` (`0..=18`). |
| `ord_cross_rank_is_strictly_antisymmetric_and_transitive` | Cross-variant rank ordering (`Int < Const < Pow`): strict antisymmetry and transitivity. |

### 2. Keyboard-Protocol Lexer, Parser & Depth-Budget Safety (`crates/math-core/src/kani_proofs/parser_proofs.rs`)
| Harness | Bounded Scope & Property Proved |
|---|---|
| `split_number_prefix_ascii_panic_free_and_exact` | All printable ASCII inputs up to 4 bytes (`95^4` space): panic-freedom, non-empty parts, exact length sum, valid UTF-8 slice boundaries, exact prefix/suffix reconstruction. |
| `split_number_prefix_utf8_boundary_safe` | Multi-byte UTF-8 `'π'` mixed with digits, decimals, and backslash commands: zero UTF-8 slicing panics and exact boundary reconstruction. |
| `number_identifier_and_greek_classifiers_disjoint_and_panic_free` | All printable ASCII inputs up to 3 bytes: `is_number`, `is_identifier`, and `is_greek_command` are panic-free and pairwise disjoint. |
| `infix_check_depth_enforces_exact_budget` | Full `usize` domain (`0..=usize::MAX`): `check_depth(d)` returns `Err("max_depth")` iff `d > MAX_PARSE_DEPTH` (64). |
| `infix_precedence_implies_valid_operator_type` | All 12 protocol operators plus invalid symbols: every operator with defined precedence (`1..=5`) maps to a valid `CoreNodeType`. |
| `lexer_scan_token_ascii_progress_and_boundaries` | All printable ASCII inputs up to 4 bytes and arbitrary byte offset `start <= len`: panic-freedom, strict forward progress (`start < end <= len`), and valid UTF-8 boundaries. |
| `lexer_scan_token_utf8_and_two_char_operators_valid` | Two-character operators (`<=`, `>=`, `!=`), whitespace, and multi-byte UTF-8 tokens (`2π`, `π+x`): exact span widths and UTF-8 boundary validity. |

### 3. `Domain` & `Interval` Monotonicity and Pole-Exclusion Preservation (`crates/math-core/src/kani_proofs/domain_proofs.rs`)
| Harness | Bounded Scope & Property Proved |
|---|---|
| `interval_bounds_valid_rejects_all_invalid_infinities` | All 16 `(lower, upper)` bound-kind combinations: infinite constructors are never inclusive, and `PosInf` lower or `NegInf` upper is always rejected. |
| `constraint_implication_lattice_is_sound_reflexive_and_transitive` | All 125 `(a, b, c)` triples across all 5 `Constraint` kinds: reflexivity, transitivity, `Positive`/`Negative => NonZero`, and `NonNegative`/`Zero` can never satisfy `NonZero` or `Positive` (pole preservation). |
| `constraint_coverage_is_monotone_under_domain_extension` | Adding any extra constraint to an active domain never loses previously established coverage. |
| `domain_real_and_interval_constructors_preserve_invariants` | `Domain::real()`, `Interval::all_reals()`, and `Interval::point(c)` satisfy `bounds_valid` and inclusivity invariants. |

### 4. Core `verify` Obligation Soundness (`crates/math-core/src/kani_proofs/verify_proofs.rs`)
| Harness | Bounded Scope & Property Proved |
|---|---|
| `eq_scale_rejects_zero_factor_and_unguarded_symbol` | `eq_scale_factor_allowed`: constant `0` factor is always rejected even under a forged domain constraint; unguarded symbolic factors are rejected; bounded integer linear scaling `a*x + b = c` (`[-4, 4]`) preserves roots iff `k != 0` and tamper `d == 0`. |
| `root_isolation_shape_rejects_bad_degree_zero_lead_and_zero_multiplicity` | `root_isolation_shape_ok`: degrees outside `{1, 2}`, zero leading coefficients, higher-degree terms, wrong multiplicity sums, and forged `multiplicity == 0` entries are always rejected. |
| `root_isolation_linear_and_quadratic_vieta_soundness` | Bounded integer coefficients and roots in `[-4, 4]` (`a != 0`): linear Vieta implies exact root and uniqueness; quadratic Vieta implies exact root residuals and polynomial factorization `a*x^2 + b*x + c == a*(x - r1)*(x - r2)`. |
| `no_solution_constant_and_base_set_soundness` | `no_solution_constant_verdict` & `no_solution_base_set_allowed`: `c1 == c2` always yields `NoSolutionUnproved`; `BaseSet::Complex`, `BaseSet::Integer`, and mismatched base sets are always rejected. |
| `no_solution_quadratic_discriminant_forbids_solvable_equations` | Bounded integer quadratics in `[-8, 8]` and rational witnesses `p/q` (`p in [-8, 8]`, `q in [1, 4]`): `a == 0` or any solvable quadratic with witness `a*p^2 + b*p*q + c*q^2 == 0` can never pass `quadratic_discriminant_negative_i64`; whenever accepted, `4a * P(p/q) > 0` strictly. |
| `tcb_calc_gate_prevents_false_proved_downgrade` | `calc_gate`: a step claiming `Confidence::Proved` is always rejected with `FalseProvedDowngrade` when the checker yields `Confidence::Numeric`, and every checker `Err` is preserved. |
| `tcb_opaque_guard_rejects_opaque_in_before_or_after` | `opaque_guard_verdict` & `Expr::contains_opaque`: any `Opaque` node in `before` or `after` always yields `OpaqueNotVerifiable`. |
| `tcb_scalar_detail_and_conclusion_gates` | `substep_depth_allowed`, `detail_substeps_combo_allowed`, `conclusion_kind_allowed`, `conclusion_obligation_allowed`: bounds nested substeps to depth `<= 4`, forbids simultaneous `SubProof`/`CaseSplit` + `substeps`, and prevents scaling steps from concluding solutions. |

### 5. Compositional Calculus & `v2.1`–`v2.6` TCB Gates (`compositional_m3_proofs.rs`, `v3_tcb_proofs.rs`)
| Harness | Bounded Scope & Property Proved |
|---|---|
| `compositional_m3_conclusion_gate_is_sound` | M3 step obligations (`TrigIdentity`, `DerivStep`, `FtcEvalBar`, `IntegralStep`) conclude only when unchanged or carrying verified detail, while `AntiderivativeBackSubst` is always a valid answer conclusion. |
| `v3_mixed_fraction_gate_rejects_bad_denom_and_preserves_signed_value` | `mixed_fraction_improper_i128` over `whole in [-8, 8]`, `numer, denom in [-4, 8]`: rejects every `denom <= 0` or `numer < 0` and preserves exact sign-consistent improper fraction value `w*d ± n`. |
| `v3_periodic_solution_gate_and_shift_invariance` | `periodic_family_gate_ok` rejects empty sets, mutated step terms, and non-positive periods; bounded integer shift invariance proves `(base + k * p) mod p == base mod p` for all `p in [1, 6]`, `k in [-2, 2]`. |
| `v3_nonlinear_tuple_gate_forbids_empty_symbolic_and_duplicate_tuples` | `nonlinear_tuple_gate_ok` over `var_count, tuple_count <= 4` and all boolean flags: forbids empty vars/tuples, key mismatches, symbolic entries, and duplicate tuples. |
| `v3_taylor_degree_and_implicit_hy_gates` | `taylor_degree_gate_ok` rejects `order > max_order` and non-vanishing `(n + 1)`-th derivative (`P^(n+1)(x) != 0`); `implicit_deriv_hy_nonzero_ok` rejects `H_y == 0`. |
| `v3_laplace_table_gate_restricts_func_kinds_and_power_bound` | `laplace_func_kind_allowed` admits strictly `{Sin, Cos, Sinh, Cosh}` and rejects every unsupported function kind; `laplace_power_shift_ok` enforces `power <= 12`. |
| `v3_matrix_decomp_and_conclusion_obligations_sound` | `decomp_shape_gate_ok` enforces exact factor counts (`LU = 3`, `QR = 2`, `Nullspace`/`Colspace >= 1`), canonical labels, and `step.args == after`; all 10 `v2.3`–`v2.6` answer obligations obey `conclusion_obligation_allowed` and `calc_gate` anti-downgrade. |
| `v3_number_theory_euclidean_div_mod_and_gcd_sound` | `number_theory_mod_divisor_ok` rejects `m <= 0` while `div_euclid`/`rem_euclid` satisfy `0 <= r < m` and `q*m + r == a`; `number_theory_gcd_args_ok` rejects `(0, 0)` while `gcd(a, b) > 0` divides both `a` and `b`. |

## Defects Hardened During Formal Verification

1. **Zero-multiplicity root entry in quadratic Vieta (`verify/obligations.rs` / `verify/tcb_gates.rs`)**: `check_quadratic_vieta` previously checked only total multiplicity sum (`== 2`), which would have allowed an extra `Root { expr: valid_root, multiplicity: 0 }` entry. `root_isolation_shape_ok` now explicitly rejects any `0` multiplicity, backed by both Kani and an adversarial regression test in `verify_adversarial.rs`.
2. **Allocation-free lexer scanner & pure-byte number classifier (`parser/lexer.rs`, `parser/keywords.rs`)**: Extracted `lexer::scan_token` (eliminating `core::fmt` and Boyer-Moore substring search from the hot lexing path) and replaced `split('.')` in `is_number` with a direct byte scan, making both runtime lexing faster and Kani proofs tractable across full bounded ASCII spaces.

## Scope Boundaries

Kani checks bounded input lengths, bounded tree depths, and bounded integer
coefficients; it complements (rather than replaces) the 12,768-case SymPy 1.14.0
differential oracle, 10,000,000-execution parser fuzzing campaign, 70,000-case M4
fuzz suite, 1,500+ metamorphic comparisons, and `make seedgen-audit`.
