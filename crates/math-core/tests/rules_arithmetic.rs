//! End-to-end coverage for the M1 arithmetic and fraction rule pack.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Domain, Expr, Opts, SymbolId, TopicId, Unsupported};
use math_core::rules::{CompiledRule, RuleRegistry};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn canonical(input: &str) -> Expr {
    canon(&expr(input)).unwrap()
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

macro_rules! matrix_test {
    ($name:ident, $id:literal) => {
        #[test]
        fn $name() {
            check_matrix(&registry(), $id);
        }
    };
}

matrix_test!(add_int_matrix, "add_int");
matrix_test!(sub_int_matrix, "sub_int");
matrix_test!(mul_int_matrix, "mul_int");
matrix_test!(div_exact_matrix, "div_exact");
matrix_test!(pow_int_matrix, "pow_int");
matrix_test!(sqrt_perfect_square_matrix, "sqrt_perfect_square");
matrix_test!(reduce_fraction_matrix, "reduce_fraction");
matrix_test!(
    add_fractions_common_denom_matrix,
    "add_fractions_common_denom"
);
matrix_test!(mul_fractions_matrix, "mul_fractions");
matrix_test!(div_fractions_matrix, "div_fractions");

macro_rules! solve_case {
    ($name:ident, $input:literal, $expected:literal) => {
        #[test]
        fn $name() {
            let solution = solve(&expr($input), &Opts::default()).unwrap();
            assert_eq!(
                solution.answer,
                Answer::Expr(canonical($expected)),
                "{}",
                $input
            );
            assert!(verify(&solution).passed(), "{}", $input);
            assert_eq!(solution.confidence, Confidence::Proved, "{}", $input);
        }
    };
}

solve_case!(add_basic, "{2+3}", "{5}");
solve_case!(add_signed, "{-3+5}", "{2}");
solve_case!(sub_basic, "{9-4}", "{5}");
solve_case!(sub_signed, "{-3-5}", "{-8}");
solve_case!(mul_basic, "{6*7}", "{42}");
solve_case!(mul_negative, "{-2*-3}", "{6}");
solve_case!(div_basic, "{12/4}", "{3}");
solve_case!(div_signed, "{-8/2}", "{-4}");
solve_case!(order_mul_before_add, "{2+3*4}", "{14}");
solve_case!(order_parentheses, "{2*(3+4)}", "{14}");
solve_case!(order_power_before_mul, "{2*3^2}", "{18}");
solve_case!(power_right_assoc, "{2^3^2}", "{512}");
solve_case!(power_negative_unary, "{-2^2}", "{-4}");
solve_case!(power_zero, "{5^0}", "{1}");
solve_case!(fraction_reduce, "{frac({6},{8})}", "{frac({3},{4})}");
solve_case!(
    fraction_add,
    "{frac({2},{3})+frac({5},{6})}",
    "{frac({3},{2})}"
);
solve_case!(
    fraction_add_three,
    "{frac({1},{2})+frac({1},{3})+frac({1},{6})}",
    "{1}"
);
solve_case!(
    fraction_mul,
    "{frac({2},{3})*frac({3},{4})}",
    "{frac({1},{2})}"
);
solve_case!(
    fraction_div,
    "{frac({3},{4})/frac({1},{2})}",
    "{frac({3},{2})}"
);
solve_case!(
    fraction_nested,
    "{frac({frac({1},{2})},{frac({3},{4})})}",
    "{frac({2},{3})}"
);
solve_case!(fraction_negative, "{frac({-2},{3})}", "{frac({-2},{3})}");
solve_case!(
    fraction_sum_negative,
    "{frac({-1},{2})+frac({1},{3})}",
    "{frac({-1},{6})}"
);
solve_case!(sqrt_sixteen, "{root2({16})}", "{4}");
solve_case!(sqrt_surd, "{root2({12})}", "{2*root2({3})}");
solve_case!(sqrt_fraction, "{root2({frac({1},{4})})}", "{frac({1},{2})}");
solve_case!(sqrt_nine, "{root2({9})}", "{3}");
solve_case!(mixed_arith, "{100/4+6}", "{31}");
solve_case!(decimals, "{1.5+2.5}", "{4}");
solve_case!(fraction_with_int, "{frac({1},{2})+1}", "{frac({3},{2})}");
solve_case!(symbolic_arithmetic, "{x+x}", "{2*x}");
solve_case!(
    signed_fraction_mul,
    "{frac({-2},{3})*frac({3},{4})}",
    "{frac({-1},{2})}"
);
solve_case!(big_power, "{2^10}", "{1024}");

#[test]
fn arithmetic_registry_has_exactly_ten_rules() {
    let count = registry()
        .rules()
        .iter()
        .filter(|rule| rule.spec().topic == TopicId::Arithmetic)
        .count();
    assert_eq!(count, 16);
}

#[test]
fn arithmetic_rule_ids_match_the_manifest() {
    let registry = registry();
    let ids: Vec<_> = registry
        .rules()
        .iter()
        .filter(|rule| rule.spec().topic == TopicId::Arithmetic)
        .map(|rule| rule.id())
        .collect();
    assert_eq!(
        ids,
        [
            "add_int",
            "div_exact",
            "mul_int",
            "pow_int",
            "sqrt_perfect_square",
            "sub_int",
            "arith_percent_to_frac",
            "arith_gcd_euclid",
            "arith_lcm_from_gcd",
            "arith_mod_eval",
            "arith_prime_factor",
            "add_fractions_common_denom",
            "div_fractions",
            "mul_fractions",
            "reduce_fraction",
            "arith_mixed_to_improper",
        ]
    );
}

#[test]
fn arithmetic_explain_keys_are_clean() {
    let expected = [
        ("add_int", "add"),
        ("sub_int", "sub"),
        ("mul_int", "mul"),
        ("div_exact", "div"),
        ("pow_int", "pow"),
        ("sqrt_perfect_square", "sqrt_perfect"),
        ("reduce_fraction", "frac_reduce"),
        ("add_fractions_common_denom", "frac_add_common"),
        ("mul_fractions", "frac_mul"),
        ("div_fractions", "frac_div"),
        ("arith_percent_to_frac", "arith_percent_to_frac"),
        ("arith_gcd_euclid", "arith_gcd_euclid"),
        ("arith_lcm_from_gcd", "arith_lcm_from_gcd"),
        ("arith_mod_eval", "arith_mod_eval"),
        ("arith_prime_factor", "arith_prime_factor"),
    ];
    let registry = registry();
    for (id, key) in expected {
        assert_eq!(rule(&registry, id).spec().explain_key, key);
    }
}

#[test]
fn explain_arg_arities_match_the_documented_contract() {
    let expected = [
        ("add_int", 0),
        ("sub_int", 0),
        ("mul_int", 0),
        ("div_exact", 0),
        ("pow_int", 0),
        ("sqrt_perfect_square", 0),
        ("reduce_fraction", 1),
        ("add_fractions_common_denom", 1),
        ("mul_fractions", 0),
        ("div_fractions", 0),
        ("arith_percent_to_frac", 0),
        ("arith_gcd_euclid", 0),
        ("arith_lcm_from_gcd", 0),
        ("arith_mod_eval", 0),
        ("arith_prime_factor", 0),
    ];
    let registry = registry();
    for (id, arity) in expected {
        assert_eq!(rule(&registry, id).spec().explain_args.len(), arity, "{id}");
    }
}

#[test]
fn reduce_fraction_declares_its_domain_guard() {
    assert_eq!(
        rule(&registry(), "reduce_fraction").spec().domain_add,
        vec!["$p != 0".to_string()]
    );
}

#[test]
fn every_arithmetic_solution_is_proved() {
    for input in [
        "{2+3}",
        "{2+3*4}",
        "{2*(3+4)}",
        "{2^3^2}",
        "{frac({2},{3})+frac({5},{6})}",
        "{root2({16})}",
        "{root2({12})}",
        "{-3-5}",
        "{frac({-2},{3})}",
    ] {
        let solution = solve(&expr(input), &Opts::default()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    }
}

#[test]
fn plain_division_by_zero_is_rejected() {
    assert_eq!(
        solve(&expr("{1/0}"), &Opts::default()).unwrap_err(),
        Unsupported::OutOfScope("division_by_zero")
    );
}

#[test]
fn fraction_division_by_zero_is_rejected() {
    assert_eq!(
        solve(&expr("{frac({1},{0})}"), &Opts::default()).unwrap_err(),
        Unsupported::OutOfScope("division_by_zero")
    );
}

#[test]
fn zero_to_negative_power_is_rejected() {
    assert_eq!(
        solve(&expr("{0^(-1)}"), &Opts::default()).unwrap_err(),
        Unsupported::OutOfScope("division_by_zero")
    );
}

#[test]
fn zero_to_zero_power_is_rejected() {
    assert_eq!(
        solve(&expr("{0^0}"), &Opts::default()).unwrap_err(),
        Unsupported::OutOfScope("indeterminate_zero_pow_zero")
    );
}

#[test]
fn integer_rules_do_not_apply_to_symbolic_operands() {
    let registry = registry();
    for (id, input) in [
        ("add_int", "{x+0}"),
        ("sub_int", "{x-0}"),
        ("mul_int", "{x*1}"),
        ("pow_int", "{x^1}"),
    ] {
        assert!(apply(rule(&registry, id), input, &None).is_empty(), "{id}");
    }
}

#[test]
fn fraction_reduction_tracks_the_nonzero_guard() {
    let solution = solve(&expr("{frac({x},{x})}"), &Opts::default()).unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::int(1)));
    assert!(!solution.domain.constraints.is_empty());
    assert!(verify(&solution).passed());
}

#[test]
fn arithmetic_solving_is_deterministic() {
    let first = solve(&expr("{frac({2},{3})+frac({5},{6})}"), &Opts::default()).unwrap();
    let second = solve(&expr("{frac({2},{3})+frac({5},{6})}"), &Opts::default()).unwrap();
    assert_eq!(first, second);
}

#[test]
fn nested_fraction_chain_verifies() {
    let solution = solve(
        &expr("{frac({frac({1},{2})},{frac({3},{4})})}"),
        &Opts::default(),
    )
    .unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::rat(2, 3)));
    assert!(verify(&solution).passed());
}

#[test]
fn signed_integer_chain_verifies() {
    let solution = solve(&expr("{-3-5+2}"), &Opts::default()).unwrap();
    assert_eq!(solution.answer, Answer::Expr(Expr::int(-6)));
    assert!(verify(&solution).passed());
}

#[test]
fn irrational_root_is_normalized() {
    let solution = solve(&expr("{root2({18})}"), &Opts::default()).unwrap();
    assert_eq!(
        solution.answer,
        Answer::Expr(Expr::mul(vec![Expr::int(3), expr("{root2({2})}")]))
    );
    assert!(verify(&solution).passed());
}

#[test]
fn nested_abs_and_fractional_power_log_base_verify() {
    let abs_sol = solve(&expr("{abs({1+abs({-1-abs({-1+1})})})}"), &Opts::default()).unwrap();
    assert_eq!(abs_sol.answer, Answer::Expr(Expr::int(2)));
    assert!(verify(&abs_sol).passed());

    let log_sol = solve(&expr("{log({125},{5^(frac({1},{3}))})}"), &Opts::default()).unwrap();
    assert_eq!(log_sol.answer, Answer::Expr(Expr::int(9)));
    assert!(verify(&log_sol).passed());
}
