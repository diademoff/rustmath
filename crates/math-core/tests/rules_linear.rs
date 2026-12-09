//! End-to-end coverage for the M1 linear-equation rule pack.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, MethodId, Obligation, Opts, Solution, SymbolId,
    TopicId,
};
use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn target(name: &Option<String>) -> Option<SymbolId> {
    name.as_deref().map(SymbolId::new)
}
fn registry() -> RuleRegistry {
    RuleRegistry::builtin().unwrap()
}
fn rule<'a>(registry: &'a RuleRegistry, id: &str) -> &'a CompiledRule {
    registry.get(id).unwrap()
}
fn apply(rule: &CompiledRule, input: &str, target_name: &Option<String>) -> Vec<Expr> {
    let target = target(target_name);
    rule.rewrite_once(&expr(input), target.as_ref(), &Domain::real())
        .unwrap()
}
fn roots(solution: &Solution) -> Vec<Expr> {
    match &solution.answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        _ => Vec::new(),
    }
}
fn final_obligation(solution: &Solution) -> Option<&Obligation> {
    solution.steps.last().map(|step| &step.obligation)
}
fn check_matrix(registry: &RuleRegistry, id: &str) {
    let rule = rule(registry, id);
    for case in &rule.spec().tests.positive {
        let results = apply(rule, &case.input, &case.target);
        assert!(
            results.contains(&expr(&case.expected_after)),
            "{id} positive {} => {results:?}",
            case.input
        );
    }
    for case in &rule.spec().tests.negative {
        assert!(
            apply(rule, &case.input, &case.target).is_empty(),
            "{id} negative {}",
            case.input
        );
    }
    for case in &rule.spec().tests.domain_boundary {
        let applicable = !apply(rule, &case.input, &case.target).is_empty();
        assert_eq!(applicable, case.expected_applicable, "{id} {}", case.input);
    }
}
fn assert_root(input: &str, expected: Expr) {
    let solution = solve(&expr(input), &Opts::default()).unwrap();
    assert_eq!(roots(&solution), vec![expected], "{input}");
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    assert!(
        matches!(
            final_obligation(&solution),
            Some(Obligation::RootIsolation { degree: 1 })
        ),
        "{input}"
    );
}
fn assert_no_solution(input: &str) {
    let solution = solve(&expr(input), &Opts::default()).unwrap();
    assert_eq!(
        solution.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        },
        "{input}"
    );
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    assert!(
        matches!(
            final_obligation(&solution),
            Some(Obligation::NoSolutionProof)
        ),
        "{input}"
    );
}
fn assert_identity(input: &str) {
    let solution = solve(&expr(input), &Opts::default()).unwrap();
    assert!(matches!(solution.answer, Answer::Identity(_)), "{input}");
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    assert!(
        matches!(final_obligation(&solution), Some(Obligation::IdentityProof)),
        "{input}"
    );
}
#[rustfmt::skip]
macro_rules! case {
    (matrix $name:ident, $id:literal) => { #[test] fn $name() { check_matrix(&registry(), $id); } };
    (root $name:ident, $input:literal, $n:expr) => { #[test] fn $name() { assert_root($input, Expr::int($n)); } };
    (rat $name:ident, $input:literal, $num:expr, $den:expr) => { #[test] fn $name() { assert_root($input, Expr::rat($num, $den)); } };
    (none $name:ident, $input:literal) => { #[test] fn $name() { assert_no_solution($input); } };
    (id $name:ident, $input:literal) => { #[test] fn $name() { assert_identity($input); } };
}

#[rustfmt::skip]
mod cases {
    use super::*;
    case!(matrix expand_linear_parens_matrix, "expand_linear_parens");
    case!(matrix move_var_left_matrix, "move_var_left");
    case!(matrix move_const_right_matrix, "move_const_right");
    case!(matrix combine_linear_terms_matrix, "combine_linear_terms");
    case!(matrix divide_leading_coeff_matrix, "divide_leading_coeff");
    case!(matrix linear_no_solution_matrix, "linear_no_solution");
    case!(matrix linear_identity_matrix, "linear_identity");
    case!(root standard_form, "{2x+3=7}", 2);
    case!(root both_sides, "{3x-1=2x+4}", 5);
    case!(root both_sides_wider, "{5x+2=3x+10}", 4);
    case!(root parens_left, "{2(x+3)=14}", 4);
    case!(root parens_shifted, "{3(x-2)=9}", 5);
    case!(root fraction_coefficient, "{frac({x},{2})=5}", 10);
    case!(root fraction_both_sides, "{frac({2x-1},{3})=frac({x+4},{2})}", 14);
    case!(root negative_coefficient, "{-3x+9=0}", 3);
    case!(root negative_shifted, "{-2x-8=0}", -4);
    case!(root zero_root, "{5x=0}", 0);
    case!(root negative_fraction, "{frac({-3x},{4})=6}", -8);
    case!(root negative_denominator, "{frac({x},{-2})=3}", -6);
    case!(rat rational_answer, "{4x=2}", 1, 2);
    case!(rat rational_two_thirds, "{6x=4}", 2, 3);
    case!(rat negative_rational, "{3x=-2}", -2, 3);
    case!(root negative_rational_scaled, "{frac({2x},{3})=4}", 6);
    case!(root negative_fraction_scaled, "{frac({-2x},{5})=4}", -10);
    case!(root fraction_variables, "{frac({x+1},{2})=frac({x-1},{3})}", -5);
    case!(root parens_both_sides, "{2(x+1)=3(x-2)+4}", 4);
    case!(root decimal_coefficient, "{0.5x=3}", 6);
    case!(root unit_coefficient, "{x+3=7}", 4);
    case!(root sole_variable, "{x-5=0}", 5);
    case!(root variable_on_right, "{7=x+2}", 5);
    case!(root variable_equals_zero, "{x=0}", 0);
    case!(root fraction_equals_zero, "{frac({x},{3})=0}", 0);
    case!(root zero_after_cancelling, "{2x+3=x+3}", 0);
    case!(root three_times_binomial, "{3(x+2)=x+10}", 2);
    case!(root two_times_binomial, "{2(x-3)=x-4}", 2);
    case!(root fraction_clearing, "{frac({2x+1},{5})=3}", 7);
    case!(root fraction_cross_multiply, "{frac({x-2},{3})=frac({x+1},{4})}", 11);
    case!(root three_x_both_sides, "{8x-3=5x+9}", 4);
    case!(root negative_unit, "{-x+4=1}", 3);
    case!(none no_solution_same_slope, "{2x+1=2x+5}");
    case!(none no_solution_shifted, "{3x+2=3x-7}");
    case!(none no_solution_unit_slope, "{x+1=x+2}");
    case!(none zero_equals_positive, "{0=5}");
    case!(none zero_equals_negative, "{0=-3}");
    case!(none constant_contradiction, "{2=5}");
    case!(id identity_expanded, "{2(x+1)=2x+2}");
    case!(id identity_commuted, "{x+3=3+x}");
    case!(id identity_same_coefficient, "{4x=4x}");
    case!(id identity_zero, "{0=0}");
    case!(id identity_constant, "{2=2}");
    case!(id identity_distributed, "{5(x-1)=5x-5}");
}

#[rustfmt::skip]
#[test]
fn linear_registry_has_exactly_seven_rules() {
    assert_eq!(registry().rules().iter().filter(|r| r.spec().topic == TopicId::LinearEquations).count(), 7);
}
#[rustfmt::skip]
#[test]
fn linear_rule_ids_match_the_manifest() {
    let registry = registry();
    let ids: Vec<_> = registry.rules().iter().filter(|r| r.spec().topic == TopicId::LinearEquations).map(|r| r.id()).collect();
    assert_eq!(ids, ["expand_linear_parens", "move_var_left", "move_const_right", "linear_no_solution", "combine_linear_terms", "linear_identity", "divide_leading_coeff"]);
}
#[rustfmt::skip]
#[test]
fn every_linear_rule_uses_the_linear_standard_method() {
    let registry = registry();
    for id in ["expand_linear_parens", "move_var_left", "move_const_right", "combine_linear_terms", "divide_leading_coeff", "linear_no_solution", "linear_identity"] {
        assert_eq!(rule(&registry, id).spec().methods, vec![MethodId::LinearStandard]);
    }
}
#[rustfmt::skip]
#[test]
fn every_linear_rule_is_declarative_and_has_a_test_matrix() {
    let registry = registry();
    for id in ["expand_linear_parens", "move_var_left", "move_const_right", "combine_linear_terms", "divide_leading_coeff", "linear_no_solution", "linear_identity"] {
        let rule = rule(&registry, id);
        assert!(!rule.is_kernel(), "{id}");
        assert!(rule.pattern().is_some(), "{id}");
        assert!(!rule.spec().tests.positive.is_empty(), "{id}");
        assert!(!rule.spec().tests.negative.is_empty(), "{id}");
        assert!(!rule.spec().tests.domain_boundary.is_empty(), "{id}");
    }
}
#[rustfmt::skip]
#[test]
fn linear_explain_keys_are_documented() {
    let registry = registry();
    let expected = [("expand_linear_parens", "rel_expand_parens"), ("move_var_left", "rel_move_left_var_eq"), ("move_const_right", "rel_move_right_const_eq"), ("combine_linear_terms", "rel_combine_linear_terms"), ("divide_leading_coeff", "rel_divide_leading_coeff"), ("linear_no_solution", "rel_linear_no_solution"), ("linear_identity", "rel_linear_identity")];
    for (id, key) in expected { assert_eq!(rule(&registry, id).spec().explain_key, key, "{id}"); }
}
#[rustfmt::skip]
#[test]
fn linear_explain_arities_are_stable() {
    let registry = registry();
    let expected = [("expand_linear_parens", 1), ("move_var_left", 1), ("move_const_right", 1), ("combine_linear_terms", 2), ("divide_leading_coeff", 1), ("linear_no_solution", 2), ("linear_identity", 0)];
    for (id, arity) in expected { assert_eq!(rule(&registry, id).spec().explain_args.len(), arity, "{id}"); }
}
#[rustfmt::skip]
#[test]
fn standard_form_uses_move_const_and_divide_rules() {
    let solution = solve(&expr("{2x+3=7}"), &Opts::default()).unwrap();
    let rules: Vec<_> = solution.steps.iter().map(|step| step.rule.as_str()).collect();
    assert_eq!(rules, ["move_const_right", "divide_leading_coeff"]);
}
#[rustfmt::skip]
#[test]
fn parentheses_solution_starts_with_expansion() {
    assert_eq!(solve(&expr("{2(x+3)=14}"), &Opts::default()).unwrap().steps[0].rule.as_str(), "expand_linear_parens");
}
#[rustfmt::skip]
#[test]
fn both_sides_solution_starts_with_move_var_left() {
    assert_eq!(solve(&expr("{3x-1=2x+4}"), &Opts::default()).unwrap().steps[0].rule.as_str(), "move_var_left");
}
#[rustfmt::skip]
#[test]
fn no_solution_solution_uses_the_no_solution_rule() {
    let solution = solve(&expr("{2x+1=2x+5}"), &Opts::default()).unwrap();
    let rules: Vec<_> = solution.steps.iter().map(|step| step.rule.as_str()).collect();
    assert!(rules.contains(&"linear_no_solution"), "{rules:?}");
}
#[rustfmt::skip]
#[test]
fn identity_solution_uses_the_identity_rule() {
    let solution = solve(&expr("{2(x+1)=2x+2}"), &Opts::default()).unwrap();
    let rules: Vec<_> = solution.steps.iter().map(|step| step.rule.as_str()).collect();
    assert!(rules.contains(&"linear_identity"), "{rules:?}");
}
#[rustfmt::skip]
#[test]
fn explicit_target_variable_is_respected() {
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let solution = solve(&expr("{2x+3=7}"), &opts).unwrap();
    assert_eq!(roots(&solution), vec![Expr::int(2)]);
    assert!(verify(&solution).passed());
}
#[rustfmt::skip]
#[test]
fn explicit_target_on_another_symbol_is_respected() {
    let opts = Opts::new().with_target_var(SymbolId::new("y"));
    let solution = solve(&expr("{5y=0}"), &opts).unwrap();
    assert_eq!(roots(&solution), vec![Expr::int(0)]);
    assert!(verify(&solution).passed());
}
#[rustfmt::skip]
#[test]
fn forced_linear_method_is_respected() {
    let opts = Opts::new().with_method(MethodId::LinearStandard);
    assert_eq!(solve(&expr("{2x+3=7}"), &opts).unwrap().method, MethodId::LinearStandard);
}
#[rustfmt::skip]
#[test]
fn linear_steps_chain_after_rule_pack_addition() {
    let solution = solve(&expr("{3x-1=2x+4}"), &Opts::default()).unwrap();
    for pair in solution.steps.windows(2) { assert_eq!(pair[0].after, pair[1].before); }
}
#[rustfmt::skip]
#[test]
fn linear_solving_is_deterministic() {
    let input = "{frac({2x-1},{3})=frac({x+4},{2})}";
    assert_eq!(solve(&expr(input), &Opts::default()).unwrap(), solve(&expr(input), &Opts::default()).unwrap());
}
#[rustfmt::skip]
#[test]
fn every_linear_example_is_proved() {
    for input in ["{2x+3=7}", "{3x-1=2x+4}", "{2(x+3)=14}", "{frac({x},{2})=5}", "{-3x+9=0}", "{frac({2x-1},{3})=frac({x+4},{2})}", "{5x=0}"] {
        let solution = solve(&expr(input), &Opts::default()).unwrap();
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert!(verify(&solution).passed(), "{input}");
    }
}
#[rustfmt::skip]
#[test]
fn zero_equals_constant_uses_the_kernel_no_solution_proof() {
    let solution = solve(&expr("{0=5}"), &Opts::default()).unwrap();
    assert_eq!(solution.steps.len(), 1);
    assert_eq!(solution.steps[0].rule.as_str(), "linear_no_solution");
    assert_eq!(solution.steps[0].obligation, Obligation::NoSolutionProof);
}
#[rustfmt::skip]
#[test]
fn zero_equals_zero_uses_the_kernel_identity_proof() {
    assert_eq!(solve(&expr("{0=0}"), &Opts::default()).unwrap().steps[0].obligation, Obligation::IdentityProof);
}

#[test]
fn surd_linear_equations_and_compound_rational_quotients_are_proved() {
    for input in [
        "{2*x+root2({5})=-3*x+4*root2({5})}",
        "{root2({2})*x+1=3}",
        "{4*x+root2({5})=2*x+3*root2({5})}",
    ] {
        let solution = solve(&expr(input), &Opts::default()).unwrap();
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
        assert!(verify(&solution).passed(), "{input}");
    }
    let compound = solve(
        &expr("{frac({frac({x^2-1},{x+2})},{frac({x-1},{x^2-4})})}"),
        &Opts::default(),
    )
    .unwrap();
    assert_eq!(compound.confidence, Confidence::Proved);
    assert!(verify(&compound).passed());
}
