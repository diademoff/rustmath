//! Exact powers, roots, logarithms and `abs` canonicalization (`M2-04`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Expr, FuncKind, MathConst, Opts};
use math_core::canon::canon;
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}

fn rat(num: i64, den: i64) -> Expr {
    Expr::rat(num, den)
}

fn sym(name: &str) -> Expr {
    Expr::sym(name)
}

fn e() -> Expr {
    Expr::constant(MathConst::E)
}

fn pi() -> Expr {
    Expr::constant(MathConst::Pi)
}

fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![i(value)])
}

fn sqrt_of(value: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![value])
}

fn root(degree: i64, radicand: Expr) -> Expr {
    Expr::root(i(degree), radicand)
}

fn ln(value: Expr) -> Expr {
    Expr::ln(value)
}

fn log10(value: Expr) -> Expr {
    Expr::log10(value)
}

fn log(arg: Expr, base: Expr) -> Expr {
    Expr::log(arg, base)
}

fn abs(value: Expr) -> Expr {
    Expr::func(FuncKind::Abs, vec![value])
}

fn power(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}

fn sum(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}

fn product(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}

fn check(input: Expr, expected: Expr) {
    let output = canon(&input).unwrap();
    assert_eq!(output, expected, "input: {input:?}");
    assert_eq!(
        canon(&output).unwrap(),
        output,
        "not idempotent: {output:?}"
    );
}

// --- roots ------------------------------------------------------------------

#[test]
fn root_cube_exact_and_sign() {
    check(root(3, i(27)), i(3));
    check(root(3, i(-8)), i(-2));
    check(root(3, i(-27)), i(-3));
    check(root(3, i(-1)), i(-1));
    check(root(3, i(1)), i(1));
    check(root(3, i(0)), i(0));
}

#[test]
fn root_cube_extracts_factors() {
    check(root(3, i(16)), product(vec![i(2), root(3, i(2))]));
    check(root(3, i(24)), product(vec![i(2), root(3, i(3))]));
    check(root(3, i(-16)), product(vec![i(-2), root(3, i(2))]));
}

#[test]
fn root_square_cases() {
    check(root(2, i(25)), i(5));
    check(root(2, i(12)), product(vec![i(2), sqrt(3)]));
    check(root(2, rat(1, 2)), product(vec![rat(1, 2), sqrt(2)]));
    check(root(2, sym("x")), sqrt_of(sym("x")));
    check(root(2, i(-4)), sqrt_of(i(-4)));
}

#[test]
fn root_degree_one_is_identity() {
    check(root(1, sym("x")), sym("x"));
}

#[test]
fn root_rational_powers_are_exact() {
    check(root(3, rat(8, 27)), rat(2, 3));
}

#[test]
fn root_fourth_of_16_is_exact() {
    check(root(4, i(16)), i(2));
}

#[test]
fn root_even_of_negative_stays_unsimplified() {
    check(root(4, i(-16)), root(4, i(-16)));
}

#[test]
fn root_even_of_even_power_is_abs() {
    check(root(4, power(sym("x"), i(4))), abs(sym("x")));
}

#[test]
fn root_odd_of_odd_power_is_identity() {
    check(root(3, power(sym("x"), i(3))), sym("x"));
}

#[test]
fn root_square_of_even_power_is_abs() {
    check(root(2, power(sym("x"), i(2))), abs(sym("x")));
    check(root(2, power(sym("x"), i(4))), power(sym("x"), i(2)));
    check(root(2, power(sym("x"), i(6))), abs(power(sym("x"), i(3))));
}

#[test]
fn root_square_of_perfect_square_trinomial() {
    let radicand = sum(vec![
        power(sym("x"), i(2)),
        product(vec![i(2), sym("x")]),
        i(1),
    ]);
    check(root(2, radicand), abs(sum(vec![i(1), sym("x")])));
}

#[test]
fn root_square_splits_square_factor() {
    let radicand = product(vec![power(sym("x"), i(2)), sym("y")]);
    check(
        root(2, radicand),
        product(vec![sqrt_of(sym("y")), abs(sym("x"))]),
    );
}

#[test]
fn root_square_of_positive_constant_square() {
    check(sqrt_of(power(pi(), i(2))), pi());
    check(sqrt_of(power(e(), i(2))), e());
}

// --- logarithms -------------------------------------------------------------

#[test]
fn ln_of_one_and_e() {
    check(ln(i(1)), i(0));
    check(ln(e()), i(1));
}

#[test]
fn ln_of_e_power_is_exponent() {
    check(ln(power(e(), sym("x"))), sym("x"));
}

#[test]
fn ln_of_five_stays_symbolic() {
    check(ln(i(5)), ln(i(5)));
}

#[test]
fn log10_exact_powers() {
    check(log10(i(1000)), i(3));
    check(log10(rat(1, 100)), i(-2));
    check(log10(i(1)), i(0));
    check(log10(i(10)), i(1));
}

#[test]
fn log10_of_ten_power_is_exponent() {
    check(log10(power(i(10), sym("x"))), sym("x"));
}

#[test]
fn log_base_two_exact() {
    check(log(i(8), i(2)), i(3));
    check(log(rat(1, 8), i(2)), i(-3));
}

#[test]
fn log_fractional_exponents() {
    check(log(i(8), i(4)), rat(3, 2));
    check(log(i(2), i(8)), rat(1, 3));
    check(log(i(9), rat(1, 3)), i(-2));
}

#[test]
fn log_base_e_becomes_ln() {
    check(log(sym("x"), e()), ln(sym("x")));
}

#[test]
fn log_base_ten_becomes_log10() {
    check(log(sym("x"), i(10)), log10(sym("x")));
}

#[test]
fn log_of_one_and_base() {
    check(log(i(1), i(2)), i(0));
    check(log(i(2), i(2)), i(1));
}

#[test]
fn log_of_base_power_is_exponent() {
    check(log(power(i(2), sym("x")), i(2)), sym("x"));
}

// --- domain preservation ----------------------------------------------------

#[test]
fn never_collapses_zero_times_ln_symbol() {
    check(
        product(vec![i(0), ln(sym("x"))]),
        product(vec![i(0), ln(sym("x"))]),
    );
}

#[test]
fn never_collapses_zero_times_log_symbol() {
    check(
        product(vec![i(0), log(sym("x"), i(2))]),
        product(vec![i(0), log(sym("x"), i(2))]),
    );
}

#[test]
fn never_collapses_zero_times_log10_symbol() {
    check(
        product(vec![i(0), log10(sym("x"))]),
        product(vec![i(0), log10(sym("x"))]),
    );
}

#[test]
fn never_collapses_zero_times_even_root() {
    check(
        product(vec![i(0), root(2, sym("x"))]),
        product(vec![i(0), sqrt_of(sym("x"))]),
    );
}

#[test]
fn collapses_zero_times_exponential() {
    check(product(vec![i(0), power(e(), sym("x"))]), i(0));
}

#[test]
fn collapses_zero_times_odd_root() {
    check(product(vec![i(0), root(3, sym("x"))]), i(0));
}

#[test]
fn folds_e_to_ln_symbol() {
    check(power(e(), ln(sym("x"))), sym("x"));
}

#[test]
fn folds_e_to_ln_positive_constant() {
    check(power(e(), ln(i(5))), i(5));
}

#[test]
fn exp_zero_and_one() {
    check(power(e(), i(0)), i(1));
    check(power(e(), i(1)), e());
}

#[test]
fn combines_exponential_product() {
    check(
        product(vec![power(e(), i(2)), power(e(), i(3))]),
        power(e(), i(5)),
    );
}

#[test]
fn combines_half_exponents_of_e() {
    check(
        product(vec![power(e(), rat(1, 2)), power(e(), rat(1, 2))]),
        e(),
    );
}

#[test]
fn combines_rational_exponents_of_positive_base() {
    check(
        product(vec![power(i(2), rat(1, 3)), power(i(2), rat(1, 3))]),
        power(i(2), rat(2, 3)),
    );
    check(
        product(vec![power(i(8), rat(1, 3)), power(i(8), rat(1, 3))]),
        i(4),
    );
}

#[test]
fn combines_powers_of_pi() {
    check(product(vec![power(pi(), i(2)), power(pi(), i(-2))]), i(1));
    check(product(vec![pi(), power(pi(), i(-1))]), i(1));
    check(product(vec![i(2), pi(), power(pi(), i(-1))]), i(2));
}

#[test]
fn sqrt_of_positive_constant_squared_is_constant() {
    check(product(vec![sqrt_of(pi()), sqrt_of(pi())]), pi());
    check(product(vec![sqrt_of(e()), sqrt_of(e())]), e());
}

// --- absolute value ---------------------------------------------------------

#[test]
fn abs_integer_cases() {
    check(abs(i(-5)), i(5));
    check(abs(i(5)), i(5));
}

#[test]
fn abs_of_one_minus_sqrt_two() {
    let value = sum(vec![i(1), product(vec![i(-1), sqrt(2)])]);
    check(abs(value), sum(vec![i(-1), sqrt(2)]));
}

#[test]
fn abs_of_square_is_square() {
    check(abs(power(sym("x"), i(2))), power(sym("x"), i(2)));
}

#[test]
fn even_power_of_abs_drops_abs() {
    check(power(abs(sym("x")), i(2)), power(sym("x"), i(2)));
    let shifted = sum(vec![sym("x"), product(vec![i(-1), sym("a")])]);
    check(power(abs(shifted.clone()), i(2)), power(shifted, i(2)));
}

#[test]
fn abs_is_idempotent() {
    check(abs(abs(sym("x"))), abs(sym("x")));
}

#[test]
fn abs_of_negative_symbol() {
    check(abs(product(vec![i(-1), sym("x")])), abs(sym("x")));
}

#[test]
fn abs_of_pi_stays_symbolic() {
    check(abs(pi()), abs(pi()));
}

#[test]
fn solve_simplifies_radical_and_absolute_identities() {
    let cases = [
        ("{root2({x^2})}", "{abs({x})}"),
        ("{root({2},{x^2})}", "{abs({x})}"),
        ("{root2({x^2+2*x+1})}", "{abs({x+1})}"),
        ("{root2({x^2*y})}", "{root2({y})*abs({x})}"),
        ("{root2({pi^2})}", "{pi}"),
        ("{root2({pi})*root2({pi})}", "{pi}"),
        ("{abs({x})^2}", "{x^2}"),
        ("{abs({x-a})^2}", "{(x-a)^2}"),
        ("{pi*frac({1},{pi})}", "{1}"),
        ("{pi^2*pi^(-2)}", "{1}"),
        ("{frac({e^2},{e^2})}", "{1}"),
        ("{frac({2*pi},{pi})}", "{2}"),
    ];
    for (input, expected) in cases {
        let expr = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
        let solution = solve(&expr, &Opts::new()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        let Answer::Expr(answer) = &solution.answer else {
            panic!("expected expression answer for {input}");
        };
        let expected =
            canon(&to_expr_for_solve(&parse_protocol(expected).unwrap()).unwrap()).unwrap();
        assert_eq!(answer, &expected, "{input}");
    }
}

#[test]
fn solve_cancels_constant_products_in_quotients_and_powers() {
    let cases = [
        ("{frac({2*pi},{4*pi})}", "{frac({1},{2})}"),
        ("{frac({4*pi*3^2},{4*pi*2^2})}", "{frac({9},{4})}"),
        ("{(2*pi)^2}", "{4*pi^2}"),
    ];
    for (input, expected) in cases {
        let expr = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
        let solution = solve(&expr, &Opts::new()).unwrap();
        assert!(verify(&solution).passed(), "{input}");
        let Answer::Expr(answer) = &solution.answer else {
            panic!("expected expression answer for {input}");
        };
        let expected =
            canon(&to_expr_for_solve(&parse_protocol(expected).unwrap()).unwrap()).unwrap();
        assert_eq!(answer, &expected, "{input}");
    }
}

#[test]
fn exact_logs_can_be_folded_next_to_a_symbolic_power() {
    let parse = |s| to_expr_for_solve(&parse_protocol(s).unwrap()).unwrap();
    for (input, expected, forged) in [
        ("{3^x*3^1+log({27},{3})+2}", "{3*3^x+5}", "{3*3^x+4}"),
        ("{5^x*5^1+log({25},{5})+1}", "{5*5^x+3}", "{25*5^x+3}"),
    ] {
        let mut sol = solve(&parse(input), &Opts::new()).unwrap();
        assert_eq!(sol.answer, Answer::Expr(canon(&parse(expected)).unwrap()));
        assert!(verify(&sol).passed());
        let wrong = canon(&parse(forged)).unwrap();
        sol.steps.last_mut().unwrap().after = wrong.clone();
        sol.answer = Answer::Expr(wrong);
        assert!(!verify(&sol).passed(), "{input} ≠ {forged}");
    }
}

#[test]
fn solve_proves_constant_power_identity() {
    let input = "{((2*pi)^2=4*pi^2)}";
    let expr = to_expr_for_solve(&parse_protocol(input).unwrap()).unwrap();
    let solution = solve(&expr, &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert!(
        matches!(solution.answer, Answer::Identity(_)),
        "{input}: expected an identity answer"
    );
}

#[test]
fn idempotence_holds_across_a_mixed_corpus() {
    let corpus = vec![
        root(3, i(16)),
        root(2, i(12)),
        log(i(8), i(4)),
        log10(rat(1, 100)),
        ln(power(e(), sym("x"))),
        abs(sum(vec![i(1), product(vec![i(-1), sqrt(2)])])),
        product(vec![i(0), ln(sym("x"))]),
        power(e(), ln(i(5))),
        product(vec![power(e(), i(2)), power(e(), i(3))]),
    ];
    for input in corpus {
        let once = canon(&input).unwrap();
        let twice = canon(&once).unwrap();
        assert_eq!(once, twice, "input: {input:?}");
    }
}
