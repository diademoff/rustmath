//! End-to-end coverage for the M2 polynomial, rational and powers/logs packs.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, Constraint, Expr, MethodId, Opts, PhaseId, Solution, SymbolId, TopicId,
};
use math_core::poly::rational::{extract_rational, rational_to_expr};
use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{canon, canon_expand, parse_protocol, solve, to_expr, verify};

#[rustfmt::skip]
mod helpers {
    use super::*;
    pub fn expr(input: &str) -> Expr { to_expr(&parse_protocol(input).unwrap()).unwrap() }
    pub fn registry() -> RuleRegistry { RuleRegistry::builtin().unwrap() }
    pub fn rule<'a>(registry: &'a RuleRegistry, id: &str) -> &'a CompiledRule { registry.get(id).unwrap() }
    pub fn apply(rule: &CompiledRule, input: &str, target: &Option<String>) -> Vec<Expr> { let target = target.as_deref().map(SymbolId::new); rule.rewrite_once(&expr(input), target.as_ref(), &math_core::ast::Domain::real()).unwrap() }
    pub fn solve_ok(input: &str) -> Solution { let solution = solve(&expr(input), &Opts::default()).unwrap(); assert!(verify(&solution).passed(), "{input}"); assert_eq!(solution.confidence, Confidence::Proved, "{input}"); solution }
    pub fn check_matrix(registry: &RuleRegistry, id: &str) {
        let rule = rule(registry, id);
        for case in &rule.spec().tests.positive { assert!(apply(rule, &case.input, &case.target).contains(&expr(&case.expected_after)), "{id} positive {}", case.input); }
        for case in &rule.spec().tests.negative { assert!(apply(rule, &case.input, &case.target).is_empty(), "{id} negative {}", case.input); }
        for case in &rule.spec().tests.domain_boundary { assert_eq!(!apply(rule, &case.input, &case.target).is_empty(), case.expected_applicable, "{id} boundary {}", case.input); }
    }
    pub fn assert_contract(id: &str, topic: TopicId) {
        let registry = registry(); let rule = rule(&registry, id);
        assert_eq!(rule.spec().topic, topic, "{id}"); assert!(!rule.spec().methods.is_empty(), "{id}");
        assert!(!rule.spec().tests.positive.is_empty(), "{id}"); assert!(!rule.spec().tests.negative.is_empty(), "{id}");
        assert!(!rule.spec().tests.domain_boundary.is_empty(), "{id}"); assert!(!rule.spec().explain_key.is_empty(), "{id}");
    }
    pub fn assert_kernel(id: &str) { assert!(rule(&registry(), id).is_kernel(), "{id}"); }
    pub fn assert_declarative(id: &str) { let registry = registry(); let rule = rule(&registry, id); assert!(!rule.is_kernel(), "{id}"); assert!(rule.pattern().is_some(), "{id}"); }
    pub fn assert_answer(input: &str, expected: &Expr) { assert_eq!(solve_ok(input).answer, Answer::Expr(expected.clone()), "{input}"); }
    pub fn rational_answer(input: &str, var: &str) -> Expr { let var = SymbolId::new(var); let form = extract_rational(&expr(input), &var).unwrap().unwrap(); canon(&rational_to_expr(&form, &var)).unwrap() }
    pub fn assert_method(input: &str, method: MethodId) { assert_eq!(solve_ok(input).method, method, "{input}"); }
    pub fn assert_alternative(input: &str, method: MethodId) { let solution = solve_ok(input); assert_eq!(solution.alternatives.len(), 1, "{input}"); assert_eq!(solution.alternatives[0].method, method, "{input}"); }
    pub fn assert_guard(input: &str, guard: Expr) { assert!(solve_ok(input).domain.constraints.contains(&Constraint::non_zero(guard)), "{input}"); }
}
use helpers::*;

#[rustfmt::skip]
macro_rules! contract_suite {
    ($(($name:ident, $id:literal, $topic:expr)),+ $(,)?) => { $(#[test] fn $name() { assert_contract($id, $topic); })+ };
}
#[rustfmt::skip]
macro_rules! matrix_suite {
    ($(($name:ident, $id:literal)),+ $(,)?) => { $(#[test] fn $name() { check_matrix(&registry(), $id); })+ };
}
#[rustfmt::skip]
macro_rules! kernel_suite {
    ($(($name:ident, $input:literal)),+ $(,)?) => { $(#[test] fn $name() { solve_ok($input); })+ };
}

#[rustfmt::skip]
contract_suite!(
    (poly_expand_contract, "poly_expand", TopicId::Polynomials),
    (poly_factor_common_contract, "poly_factor_common", TopicId::Polynomials),
    (poly_diff_squares_contract, "poly_diff_squares", TopicId::Polynomials),
    (poly_factor_roots_contract, "poly_factor_rational_roots", TopicId::Polynomials),
    (rational_combine_contract, "rational_combine_common_denom", TopicId::RationalExpressions),
    (rational_cancel_contract, "rational_cancel_gcd", TopicId::RationalExpressions),
    (root_nth_contract, "root_nth_exact", TopicId::PowersAndLogs),
    (log_exact_contract, "log_exact_power", TopicId::PowersAndLogs),
    (log_product_contract, "log_product_to_sum", TopicId::PowersAndLogs),
    (exp_zero_contract, "exp_zero_or_one", TopicId::PowersAndLogs),
    (abs_nonnegative_contract, "abs_nonnegative_arg", TopicId::PowersAndLogs),
    (pow_same_base_contract, "pow_same_base_mul", TopicId::PowersAndLogs),
);

#[rustfmt::skip]
matrix_suite!(
    (poly_factor_common_matrix, "poly_factor_common"),
    (poly_diff_squares_matrix, "poly_diff_squares"),
    (log_exact_power_matrix, "log_exact_power"),
    (log_product_to_sum_matrix, "log_product_to_sum"),
    (exp_zero_or_one_matrix, "exp_zero_or_one"),
    (abs_nonnegative_arg_matrix, "abs_nonnegative_arg"),
    (pow_same_base_mul_matrix, "pow_same_base_mul"),
);

#[rustfmt::skip]
kernel_suite!(
    (poly_expand_positive, "{((x+1)*(x+2))}"),
    (poly_factor_roots_positive, "{x^2-5*x+6}"),
    (rational_combine_positive, "{frac({1},{x})+frac({1},{x+1})}"),
    (rational_cancel_positive, "{frac({x^2-1},{x-1})}"),
    (root_nth_positive, "{root({3},{27})}"),
);

#[test]
fn polynomial_rules_delegate_to_kernels() {
    for id in ["poly_expand", "poly_factor_rational_roots"] {
        assert_kernel(id);
    }
    for id in ["poly_factor_common", "poly_diff_squares"] {
        assert_declarative(id);
    }
}

#[test]
fn rational_and_power_rules_delegate_to_kernels() {
    for id in [
        "rational_combine_common_denom",
        "rational_cancel_gcd",
        "root_nth_exact",
    ] {
        assert_kernel(id);
    }
}

#[test]
fn powers_rules_are_declarative() {
    for id in [
        "log_exact_power",
        "log_product_to_sum",
        "exp_zero_or_one",
        "abs_nonnegative_arg",
        "pow_same_base_mul",
    ] {
        assert_declarative(id);
    }
}

#[rustfmt::skip]
#[test]
fn new_rule_ids_match_the_manifest() {
    let registry = registry();
    let mut ids: Vec<_> = registry.rules().iter()
        .filter(|rule| matches!(rule.spec().topic, TopicId::Polynomials | TopicId::RationalExpressions | TopicId::PowersAndLogs))
        .map(|rule| rule.id()).collect();
    ids.sort();
    assert_eq!(ids, ["abs_nonnegative_arg", "exp_zero_or_one", "log_exact_power", "log_product_to_sum", "poly_diff_squares", "poly_expand", "poly_factor_common", "poly_factor_rational_roots", "poly_higher_factor_roots", "poly_long_division", "pow_same_base_mul", "radical_denest", "rational_cancel_gcd", "rational_combine_common_denom", "root_nth_exact"]);
}

#[rustfmt::skip]
#[test]
fn new_rule_phases_match_the_plan() {
    let expected = [
        ("poly_expand", PhaseId::EvalExactArith), ("poly_factor_common", PhaseId::FactorPolynomial),
        ("poly_diff_squares", PhaseId::FactorPolynomial), ("poly_factor_rational_roots", PhaseId::FactorPolynomial),
        ("rational_combine_common_denom", PhaseId::CombineFractions), ("rational_cancel_gcd", PhaseId::ReduceFractions),
        ("root_nth_exact", PhaseId::SimplifyRadicals), ("log_exact_power", PhaseId::ApplyLogRules),
        ("log_product_to_sum", PhaseId::ApplyLogRules), ("exp_zero_or_one", PhaseId::SimplifyRadicals),
        ("abs_nonnegative_arg", PhaseId::SimplifyRadicals), ("pow_same_base_mul", PhaseId::SimplifyRadicals),
    ];
    let registry = registry();
    for (id, phase) in expected { assert_eq!(rule(&registry, id).spec().phase, phase, "{id}"); }
}

#[rustfmt::skip]
#[test]
fn new_explain_arities_are_zero() {
    let registry = registry();
    for id in ["poly_expand", "poly_factor_common", "poly_diff_squares", "poly_factor_rational_roots", "rational_combine_common_denom", "rational_cancel_gcd", "root_nth_exact", "log_exact_power", "log_product_to_sum", "exp_zero_or_one", "abs_nonnegative_arg", "pow_same_base_mul"] {
        assert!(rule(&registry, id).spec().explain_args.is_empty(), "{id}");
    }
}

#[test]
fn polynomial_expansion_uses_the_standard_plan() {
    let input = "{((x+1)*(x+2))}";
    let solution = solve_ok(input);
    assert_eq!(solution.method, MethodId::PolyStandard);
    assert_eq!(
        solution.answer,
        Answer::Expr(canon_expand(&expr(input)).unwrap())
    );
    assert_eq!(solution.alternatives.len(), 1);
    assert_eq!(solution.alternatives[0].method, MethodId::PolyFactoring);
}

#[test]
fn difference_of_squares_has_a_factoring_alternative() {
    let input = "{x^2-9}";
    let solution = solve_ok(input);
    assert_eq!(solution.method, MethodId::PolyStandard);
    assert_eq!(
        solution.answer,
        Answer::Expr(canon_expand(&expr(input)).unwrap())
    );
    assert_alternative(input, MethodId::PolyFactoring);
}

#[test]
fn cubic_with_rational_roots_has_a_factoring_alternative() {
    let input = "{x^3-6*x^2+11*x-6}";
    assert_alternative(input, MethodId::PolyFactoring);
    assert_eq!(
        solve_ok(input).answer,
        Answer::Expr(canon_expand(&expr(input)).unwrap())
    );
}

#[test]
fn irreducible_polynomial_has_no_factoring_alternative() {
    let solution = solve_ok("{x^2+1}");
    assert_eq!(solution.method, MethodId::PolyStandard);
    assert!(solution.alternatives.is_empty());
}

#[test]
fn rational_together_collects_both_denominator_guards() {
    let input = "{frac({1},{x})+frac({1},{x+1})}";
    assert_method(input, MethodId::RationalStandard);
    let expected = rational_answer(input, "x");
    assert_answer(input, &expected);
    assert_guard(input, Expr::sym("x"));
    assert_guard(input, Expr::add(vec![Expr::int(1), Expr::sym("x")]));
}

#[test]
fn rational_cancel_linear_keeps_the_removed_pole() {
    let input = "{frac({x^2-1},{x-1})}";
    assert_method(input, MethodId::RationalStandard);
    assert_answer(input, &Expr::add(vec![Expr::int(1), Expr::sym("x")]));
    assert_guard(input, Expr::add(vec![Expr::int(-1), Expr::sym("x")]));
}

#[test]
fn rational_cancel_quadratic_reduces_to_a_linear_fraction() {
    let input = "{frac({x^2-4},{x^2-x-2})}";
    assert_method(input, MethodId::RationalStandard);
    assert_answer(input, &rational_answer(input, "x"));
}

#[rustfmt::skip]
#[test]
fn rational_answers_are_verified_without_alternatives() {
    for input in [
        "{frac({1},{x})+frac({1},{x+1})}",
        "{frac({x^2-1},{x-1})}",
        "{frac({x^2-4},{x^2-x-2})}",
    ] {
        assert!(solve_ok(input).alternatives.is_empty(), "{input}");
    }
}

#[test]
fn roots_and_logs_simplify_exactly() {
    for (input, value) in [
        ("{root({3},{27})}", 3),
        ("{root({3},{-8})}", -2),
        ("{log({8},{2})}", 3),
        ("{log10({1000})}", 3),
        ("{ln({\\e})}", 1),
        ("{exp({0})}", 1),
        ("{abs({-5})}", 5),
    ] {
        assert_answer(input, &Expr::int(value));
        assert_method(input, MethodId::PowersLogsStandard);
    }
}

#[test]
fn absolute_value_of_a_square_is_the_square() {
    let input = "{abs({x^2})}";
    assert_answer(input, &Expr::pow(Expr::sym("x"), Expr::int(2)));
    assert_method(input, MethodId::PowersLogsStandard);
}

#[rustfmt::skip]
#[test]
fn powers_logs_solutions_have_empty_domains() {
    for input in [
        "{root({3},{27})}",
        "{log({8},{2})}",
        "{exp({0})}",
        "{abs({x^2})}",
    ] {
        assert!(solve_ok(input).domain.constraints.is_empty(), "{input}");
    }
}

#[test]
fn rational_solutions_populate_the_target_variable() {
    assert_eq!(
        solve_ok("{frac({1},{x})+frac({1},{x+1})}").target_vars,
        vec![SymbolId::new("x")]
    );
    assert_eq!(solve_ok("{x^2-9}").target_vars, vec![SymbolId::new("x")]);
}

#[test]
fn polynomial_solutions_have_empty_domains() {
    for input in ["{((x+1)*(x+2))}", "{x^2-9}", "{x^3-6*x^2+11*x-6}"] {
        assert!(solve_ok(input).domain.constraints.is_empty(), "{input}");
    }
}

#[rustfmt::skip]
#[test]
fn expression_solutions_are_deterministic() {
    for input in [
        "{((x+1)*(x+2))}",
        "{frac({1},{x})+frac({1},{x+1})}",
        "{root({3},{27})}",
    ] {
        assert_eq!(
            solve(&expr(input), &Opts::default()).unwrap(),
            solve(&expr(input), &Opts::default()).unwrap(),
            "{input}"
        );
    }
}

#[rustfmt::skip]
#[test]
fn expression_steps_chain_contiguously() {
    for input in [
        "{((x+1)*(x+2))}",
        "{x^2-9}",
        "{frac({1},{x})+frac({1},{x+1})}",
        "{frac({x^2-1},{x-1})}",
    ] {
        let solution = solve_ok(input);
        for pair in solution.steps.windows(2) {
            assert_eq!(pair[0].after, pair[1].before, "{input}");
        }
    }
}

#[test]
fn multivariate_poly_rational_and_high_degree_monomials_verify() {
    for (input, expected) in [
        ("{a-b-(a+b)}", "{-2*b}"),
        ("{frac({(x^2-y^2)},{(x-y)})}", "{x+y}"),
        ("{frac({a},{(a-b)})+frac({b},{(-a+b)})-5}", "{-4}"),
        (
            "{frac({2*x},{(x^2-9*y^2)})-frac({1},{x-3*y})}",
            "{frac({1},{x+3*y})}",
        ),
        (
            "{-frac({(x-3*y)},{(x^2-y^2)})+frac({2},{(x+y)})}",
            "{frac({1},{x-y})}",
        ),
        (
            "{frac({1},{frac({1},{x})+frac({1},{y})})}",
            "{frac({x*y},{x+y})}",
        ),
        (
            "{-frac({2*a},{(a^2-b^2)})+frac({(5*a+3*b)},{(a^2-b^2)})}",
            "{frac({3},{a-b})}",
        ),
        (
            "{frac({(frac({1},{a^4})-frac({1},{b^4}))},{(frac({1},{a^2})-frac({1},{b^2}))})}",
            "{frac({a^2+b^2},{a^2*b^2})}",
        ),
        ("{(a^5)^3}", "{a^15}"),
        ("{frac({x^10},{x^5})}", "{x^5}"),
        (
            "{frac({24*t^3},{15*t^4})*frac({5*t^8},{3*t^6})}",
            "{frac({8*t},{3})}",
        ),
        ("{frac({(-a)^2*(-a^5)^4},{a^12})*-2*a^4}", "{-2*a^14}"),
        (
            "{-frac({10*a^10},{5})*a^2+(-2*a^4)^2+a^3*a^5+(a^2)^4}",
            "{-2*a^12+6*a^8}",
        ),
        (
            "{(frac({(x+1)^2*(-x+x^2+1)^2},{(x^3+1)^2}))^2*(frac({(x-1)^2*(x+x^2+1)^2},{(x^3-1)^2}))^2}",
            "{1}",
        ),
    ] {
        let sol = solve_ok(input);
        assert_eq!(
            sol.answer,
            Answer::Expr(math_core::canon::canon(&expr(expected)).unwrap()),
            "{input}"
        );
    }
}
