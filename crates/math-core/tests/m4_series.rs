//! M4-08 end-to-end series coverage through `solve` and `verify`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Bound, ConvergenceVerdict, Endpoint, Expr, FuncKind, Interval, MethodId, Opts,
    SeriesTestKind, Solution, SymbolId, Unsupported,
};
use math_core::canon::canon;
use math_core::{solve, verify};

fn var(name: &str) -> SymbolId {
    SymbolId::new(name)
}
fn sym(name: &str) -> Expr {
    Expr::Symbol(var(name))
}
fn int(value: i64) -> Expr {
    Expr::int(value)
}
fn neg(expr: Expr) -> Expr {
    Expr::mul(vec![int(-1), expr])
}
fn inv(expr: Expr) -> Expr {
    Expr::pow(expr, int(-1))
}
fn inf() -> Expr {
    Expr::infinity()
}
fn ksum(body: Expr, lower: i64, upper: Expr) -> Expr {
    Expr::sum(body, var("k"), int(lower), upper)
}
fn norm(expr: &Expr) -> Expr {
    canon(expr).unwrap()
}
fn solved(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed());
    solution
}
fn expr_answer(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        _ => panic!("expected expression answer"),
    }
}
fn series_answer(solution: &Solution) -> (ConvergenceVerdict, SeriesTestKind) {
    match &solution.answer {
        Answer::Series(value) => (value.verdict, value.test),
        _ => panic!("expected series answer"),
    }
}
fn series_sum(solution: &Solution) -> Option<Expr> {
    match &solution.answer {
        Answer::Series(value) => value.sum.clone(),
        _ => panic!("expected series answer"),
    }
}
fn series_radius(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Series(value) => value.radius.clone().unwrap(),
        _ => panic!("expected series radius"),
    }
}
fn series_interval(solution: &Solution) -> Interval {
    match &solution.answer {
        Answer::Series(value) => value.interval.clone().unwrap(),
        _ => panic!("expected series interval"),
    }
}
fn check_interval(actual: &Interval, lo: Expr, lo_inc: bool, hi: Expr, hi_inc: bool) {
    assert_eq!(actual.lower().is_inclusive(), lo_inc);
    assert_eq!(actual.upper().is_inclusive(), hi_inc);
    match (actual.lower().endpoint(), actual.upper().endpoint()) {
        (Endpoint::Finite(l), Endpoint::Finite(h)) => {
            assert_eq!(norm(l), norm(&lo));
            assert_eq!(norm(h), norm(&hi));
        }
        _ => panic!("expected finite endpoints"),
    }
}

macro_rules! finite_cases {
    ($($name:ident: $body:expr, $lo:expr, $hi:expr, $expected:expr;)*) => {
        $(#[test]
        fn $name() {
            let problem = ksum($body, $lo, $hi);
            let solution = solved(&problem, &Opts::new());
            assert_eq!(solution.method, MethodId::SumFinite);
            assert_eq!(solution.confidence, math_core::ast::Confidence::Proved);
            assert_eq!(norm(&expr_answer(&solution)), norm(&$expected));
        })*
    };
}

macro_rules! infinite_cases {
    ($($name:ident: $body:expr, $lo:expr, $verdict:expr, $test:expr, $sum:expr;)*) => {
        $(#[test]
        fn $name() {
            let problem = Expr::sum($body, var("n"), int($lo), inf());
            let solution = solved(&problem, &Opts::new());
            assert_eq!(solution.method, MethodId::SeriesConvergence);
            assert_eq!(series_answer(&solution), ($verdict, $test));
            let expected: Option<Expr> = $sum;
            assert_eq!(series_sum(&solution).map(|v| norm(&v)), expected.map(|v| norm(&v)));
        })*
    };
}

macro_rules! power_cases {
    ($($name:ident: $body:expr, $lo:expr, $radius:expr, $lopen:expr, $linc:expr, $hiopen:expr, $hinc:expr;)*) => {
        $(#[test]
        fn $name() {
            let problem = Expr::sum($body, var("n"), int($lo), inf());
            let solution = solved(&problem, &Opts::new());
            assert_eq!(solution.method, MethodId::SeriesRadius);
            assert_eq!(norm(&series_radius(&solution)), norm(&$radius));
            check_interval(&series_interval(&solution), $lopen, $linc, $hiopen, $hinc);
        })*
    };
}

macro_rules! reject_cases {
    ($($name:ident: $body:expr, $lo:expr, $hi:expr, $reason:expr;)*) => {
        $(#[test]
        fn $name() {
            let problem = ksum($body, $lo, $hi);
            assert!(matches!(solve(&problem, &Opts::new()), Err(Unsupported::OutOfScope($reason))));
        })*
    };
}

finite_cases! {
    sum_k_1_5: sym("k"), 1, int(5), int(15);
    sum_k2_1_4: Expr::pow(sym("k"), int(2)), 1, int(4), int(30);
    sum_k3_1_3: Expr::pow(sym("k"), int(3)), 1, int(3), int(36);
    sum_2k1_0_3: Expr::add(vec![Expr::mul(vec![int(2), sym("k")]), int(1)]), 0, int(3), int(16);
    sum_const_1_4: int(5), 1, int(4), int(20);
    sum_geo_0_3: Expr::pow(int(2), sym("k")), 0, int(3), int(15);
    sum_geo_half_0_2: Expr::pow(Expr::rat(1, 2), sym("k")), 0, int(2), Expr::rat(7, 4);
    sum_tele_1_4: inv(Expr::mul(vec![sym("k"), Expr::add(vec![sym("k"), int(1)])])), 1, int(4), Expr::rat(4, 5);
    sum_k_sym: sym("k"), 1, sym("n"), Expr::mul(vec![sym("n"), Expr::add(vec![sym("n"), int(1)]), inv(int(2))]);
    sum_k2_sym: Expr::pow(sym("k"), int(2)), 1, sym("n"), Expr::mul(vec![sym("n"), Expr::add(vec![sym("n"), int(1)]), Expr::add(vec![Expr::mul(vec![int(2), sym("n")]), int(1)]), inv(int(6))]);
    sum_k3_sym: Expr::pow(sym("k"), int(3)), 1, sym("n"), Expr::mul(vec![Expr::pow(sym("n"), int(2)), Expr::pow(Expr::add(vec![sym("n"), int(1)]), int(2)), inv(int(4))]);
    sum_lin_sym: Expr::add(vec![Expr::mul(vec![int(2), sym("k")]), int(3)]), 1, sym("n"), Expr::add(vec![Expr::mul(vec![sym("n"), Expr::add(vec![sym("n"), int(1)])]), Expr::mul(vec![int(3), sym("n")])]);
    sum_const_sym: int(3), 1, sym("n"), Expr::mul(vec![int(3), sym("n")]);
    sum_k_2_n: sym("k"), 2, sym("n"), Expr::add(vec![Expr::mul(vec![sym("n"), Expr::add(vec![sym("n"), int(1)]), inv(int(2))]), int(-1)]);
    sum_k_0_n: sym("k"), 0, sym("n"), Expr::mul(vec![sym("n"), Expr::add(vec![sym("n"), int(1)]), inv(int(2))]);
    sum_tele_rational_1000: inv(Expr::add(vec![sym("k"), Expr::pow(sym("k"), int(2))])), 1, int(1000), Expr::rat(1000, 1001);
    sum_tele_radical_99: Expr::mul(vec![int(2), inv(Expr::add(vec![Expr::func(FuncKind::Sqrt, vec![sym("k")]), Expr::func(FuncKind::Sqrt, vec![Expr::add(vec![sym("k"), int(2)])])]))]), 1, int(99), Expr::add(vec![int(9), Expr::func(FuncKind::Sqrt, vec![int(101)]), neg(Expr::func(FuncKind::Sqrt, vec![int(2)]))]);
    sum_direct_depth_90: sym("k"), 1, int(90), int(4095);
    sum_faulhaber_linear_300: sym("k"), 1, int(300), int(45150);
    sum_faulhaber_square_500: Expr::pow(sym("k"), int(2)), 1, int(500), int(41_791_750);
    sum_faulhaber_cube_2001: Expr::pow(sym("k"), int(3)), 1, int(2001), int(4_012_013_006_001);
}

reject_cases! {
    budget_big_poly: Expr::pow(sym("k"), int(5)), 1, int(500), "sum_direct_budget";
    budget_big_harmonic: inv(sym("k")), 1, int(300), "sum_direct_budget";
    no_closed_geo_sym: Expr::pow(int(2), sym("k")), 1, sym("n"), "sum_no_closed_form";
    no_closed_harm_sym: inv(sym("k")), 1, sym("n"), "sum_no_closed_form";
    empty_bounds: sym("k"), 5, int(3), "sum_empty_bounds";
}

infinite_cases! {
    geo_half: Expr::pow(Expr::rat(1, 2), sym("n")), 0, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::RootTest, Some(int(2));
    geo_scaled: Expr::mul(vec![int(3), Expr::pow(Expr::rat(1, 4), sym("n"))]), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::Geometric, Some(int(1));
    geo_div: Expr::pow(int(2), sym("n")), 0, ConvergenceVerdict::Diverges, SeriesTestKind::RootTest, None;
    geo_neg_div: Expr::pow(int(-2), sym("n")), 0, ConvergenceVerdict::Diverges, SeriesTestKind::RootTest, None;
    root_frac: Expr::pow(Expr::rat(3, 4), sym("n")), 0, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::RootTest, Some(int(4));
    root_neg: Expr::pow(neg(Expr::rat(1, 2)), sym("n")), 0, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::RootTest, Some(Expr::rat(2, 3));
    pseries_2: Expr::pow(sym("n"), int(-2)), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::PSeries, None;
    pseries_3: Expr::mul(vec![int(2), Expr::pow(sym("n"), int(-3))]), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::PSeries, None;
    pseries_1: inv(sym("n")), 1, ConvergenceVerdict::Diverges, SeriesTestKind::PSeries, None;
    pseries_neg: neg(Expr::pow(sym("n"), int(-2))), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::PSeries, None;
    nth_lin: Expr::mul(vec![sym("n"), inv(Expr::add(vec![sym("n"), int(1)]))]), 1, ConvergenceVerdict::Diverges, SeriesTestKind::NthTermDivergence, None;
    nth_sq: Expr::pow(sym("n"), int(2)), 1, ConvergenceVerdict::Diverges, SeriesTestKind::NthTermDivergence, None;
    leibniz_harm: Expr::mul(vec![Expr::pow(int(-1), sym("n")), inv(sym("n"))]), 1, ConvergenceVerdict::ConvergesConditionally, SeriesTestKind::AlternatingLeibniz, None;
    leibniz_sq: Expr::mul(vec![Expr::pow(int(-1), sym("n")), Expr::pow(sym("n"), int(-2))]), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::AlternatingLeibniz, None;
    leibniz_shift: Expr::mul(vec![Expr::pow(int(-1), sym("n")), inv(Expr::add(vec![sym("n"), int(1)]))]), 1, ConvergenceVerdict::ConvergesConditionally, SeriesTestKind::AlternatingLeibniz, None;
    comp_quad: Expr::mul(vec![Expr::add(vec![sym("n"), int(1)]), inv(Expr::add(vec![Expr::pow(sym("n"), int(3)), Expr::mul(vec![int(2), sym("n")]), int(1)]))]), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::LimitComparison, None;
    comp_lin: Expr::mul(vec![Expr::add(vec![Expr::mul(vec![int(2), sym("n")]), int(1)]), inv(Expr::add(vec![Expr::pow(sym("n"), int(2)), int(1)]))]), 1, ConvergenceVerdict::Diverges, SeriesTestKind::LimitComparison, None;
    tele_inf: inv(Expr::mul(vec![sym("n"), Expr::add(vec![sym("n"), int(1)])])), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::LimitComparison, Some(int(1));
    tele2_inf: inv(Expr::mul(vec![Expr::add(vec![sym("n"), int(1)]), Expr::add(vec![sym("n"), int(3)])])), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::LimitComparison, Some(Expr::rat(5, 12));
    comp_shift: inv(Expr::pow(Expr::add(vec![Expr::mul(vec![int(2), sym("n")]), int(1)]), int(2))), 1, ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::LimitComparison, None;
}

power_cases! {
    pow_harm: Expr::mul(vec![Expr::pow(sym("x"), sym("n")), inv(sym("n"))]), 1, int(1), int(-1), true, int(1), false;
    pow_sq: Expr::mul(vec![Expr::pow(sym("x"), sym("n")), Expr::pow(sym("n"), int(-2))]), 1, int(1), int(-1), true, int(1), true;
    pow_bare: Expr::pow(sym("x"), sym("n")), 0, int(1), int(-1), false, int(1), false;
    pow_shift_geo: Expr::pow(Expr::add(vec![sym("x"), int(-1)]), sym("n")), 0, int(1), int(0), false, int(2), false;
    pow_shift2_geo: Expr::pow(Expr::add(vec![sym("x"), int(2)]), sym("n")), 0, int(1), int(-3), false, int(-1), false;
    pow_const: Expr::mul(vec![int(5), Expr::pow(sym("x"), sym("n"))]), 0, int(1), int(-1), false, int(1), false;
    pow_cube: Expr::mul(vec![Expr::pow(sym("x"), sym("n")), Expr::pow(sym("n"), int(-3))]), 1, int(1), int(-1), true, int(1), true;
    pow_const_half: Expr::mul(vec![Expr::rat(1, 2), Expr::pow(sym("x"), sym("n"))]), 0, int(1), int(-1), false, int(1), false;
}

#[test]
fn forced_finite_method() {
    let problem = ksum(sym("k"), 1, int(4));
    let opts = Opts::new().with_method(MethodId::SumFinite);
    let solution = solved(&problem, &opts);
    assert_eq!(solution.method, MethodId::SumFinite);
    assert_eq!(norm(&expr_answer(&solution)), int(10));
}

#[test]
fn forced_convergence_method() {
    let problem = Expr::sum(
        Expr::pow(Expr::rat(1, 2), sym("n")),
        var("n"),
        int(0),
        inf(),
    );
    let opts = Opts::new().with_method(MethodId::SeriesConvergence);
    let solution = solved(&problem, &opts);
    assert_eq!(solution.method, MethodId::SeriesConvergence);
    assert_eq!(
        series_answer(&solution),
        (
            ConvergenceVerdict::ConvergesAbsolutely,
            SeriesTestKind::RootTest
        )
    );
}

#[test]
fn forced_radius_method() {
    let problem = Expr::sum(
        Expr::mul(vec![Expr::pow(sym("x"), sym("n")), inv(sym("n"))]),
        var("n"),
        int(1),
        inf(),
    );
    let opts = Opts::new().with_method(MethodId::SeriesRadius);
    let solution = solved(&problem, &opts);
    assert_eq!(solution.method, MethodId::SeriesRadius);
    assert_eq!(norm(&series_radius(&solution)), int(1));
}

#[test]
fn power_factorial_radius_rejected() {
    let problem = Expr::sum(
        Expr::mul(vec![
            Expr::func(FuncKind::Factorial, vec![sym("n")]),
            Expr::pow(sym("x"), sym("n")),
        ]),
        var("n"),
        int(0),
        inf(),
    );
    assert!(solve(&problem, &Opts::new()).is_err());
}

#[test]
fn power_inverse_factorial_radius_rejected() {
    let problem = Expr::sum(
        Expr::mul(vec![
            Expr::pow(sym("x"), sym("n")),
            inv(Expr::func(FuncKind::Factorial, vec![sym("n")])),
        ]),
        var("n"),
        int(0),
        inf(),
    );
    assert!(solve(&problem, &Opts::new()).is_err());
}

#[test]
fn power_nonmonic_base_rejected() {
    let problem = Expr::sum(
        Expr::pow(
            Expr::add(vec![Expr::mul(vec![int(2), sym("x")]), int(1)]),
            sym("n"),
        ),
        var("n"),
        int(0),
        inf(),
    );
    assert!(solve(&problem, &Opts::new()).is_err());
}

#[test]
fn finite_geo_big_span() {
    let problem = ksum(Expr::pow(int(3), sym("k")), 0, int(250));
    let solution = solved(&problem, &Opts::new());
    assert_eq!(solution.method, MethodId::SumFinite);
    assert!(matches!(solution.answer, Answer::Expr(_)));
}

#[test]
fn sum_tele_sym_closed_form() {
    let body = inv(Expr::mul(vec![sym("k"), Expr::add(vec![sym("k"), int(1)])]));
    let problem = ksum(body, 1, sym("n"));
    let solution = solved(&problem, &Opts::new());
    assert_eq!(solution.method, MethodId::SumFinite);
    assert!(matches!(solution.answer, Answer::Expr(_)));
}

#[test]
fn sum_tele2_sym_closed_form() {
    let body = inv(Expr::mul(vec![
        Expr::add(vec![sym("k"), int(1)]),
        Expr::add(vec![sym("k"), int(3)]),
    ]));
    let problem = ksum(body, 1, sym("n"));
    let solution = solved(&problem, &Opts::new());
    assert_eq!(solution.method, MethodId::SumFinite);
    assert!(matches!(solution.answer, Answer::Expr(_)));
}

#[test]
fn ratio_battery_proves_exp_factorial_and_declines_unverifiable() {
    let n_over_2n = Expr::mul(vec![sym("n"), inv(Expr::pow(int(2), sym("n")))]);
    let sol = solved(&Expr::sum(n_over_2n, var("n"), int(1), inf()), &Opts::new());
    assert_eq!(sol.confidence, math_core::ast::Confidence::Proved);
    assert!(matches!(
        sol.answer,
        Answer::Series(ref s)
            if s.verdict == ConvergenceVerdict::ConvergesAbsolutely
                && s.test == SeriesTestKind::RatioTest
    ));

    let exp_over_fact = Expr::mul(vec![
        Expr::pow(int(2), sym("n")),
        inv(Expr::func(
            math_core::ast::FuncKind::Factorial,
            vec![sym("n")],
        )),
    ]);
    let sol_fact = solved(
        &Expr::sum(exp_over_fact, var("n"), int(1), inf()),
        &Opts::new(),
    );
    assert_eq!(sol_fact.confidence, math_core::ast::Confidence::Proved);
    assert!(matches!(
        sol_fact.answer,
        Answer::Series(ref s)
            if s.verdict == ConvergenceVerdict::ConvergesAbsolutely
                && s.test == SeriesTestKind::RatioTest
    ));

    let body = Expr::mul(vec![Expr::ln(sym("n")), inv(Expr::pow(sym("n"), int(2)))]);
    let problem = Expr::sum(body, var("n"), int(1), inf());
    assert!(matches!(
        solve(&problem, &Opts::new()),
        Err(Unsupported::OutOfScope("method_not_applicable"))
    ));
}

#[test]
fn bound_helpers_cover_endpoints() {
    assert_eq!(Bound::neg_inf(), Bound::neg_inf());
    assert_eq!(Bound::pos_inf(), Bound::pos_inf());
    assert!(!Bound::open(int(0)).is_inclusive());
    assert!(Bound::closed(int(0)).is_inclusive());
}

#[test]
fn root_test_proves_rational_base_powers() {
    let conv_body = Expr::pow(
        Expr::mul(vec![
            sym("k"),
            inv(Expr::add(vec![Expr::mul(vec![int(4), sym("k")]), int(1)])),
        ]),
        sym("k"),
    );
    let sol = solved(&ksum(conv_body, 1, inf()), &Opts::new());
    assert_eq!(sol.confidence, math_core::ast::Confidence::Proved);
    assert!(matches!(
        sol.answer,
        Answer::Series(ref s)
            if s.verdict == ConvergenceVerdict::ConvergesAbsolutely
                && s.test == SeriesTestKind::RootTest
    ));

    let div_body = Expr::pow(
        Expr::mul(vec![
            Expr::mul(vec![int(3), sym("k")]),
            inv(Expr::add(vec![sym("k"), int(1)])),
        ]),
        sym("k"),
    );
    let sol_div = solved(&ksum(div_body, 1, inf()), &Opts::new());
    assert_eq!(sol_div.confidence, math_core::ast::Confidence::Proved);
    assert!(matches!(
        sol_div.answer,
        Answer::Series(ref s)
            if s.verdict == ConvergenceVerdict::Diverges
                && s.test == SeriesTestKind::RootTest
    ));

    let inc_body = Expr::pow(
        Expr::mul(vec![sym("k"), inv(Expr::add(vec![sym("k"), int(1)]))]),
        sym("k"),
    );
    assert!(solve(&ksum(inc_body, 1, inf()), &Opts::new()).is_err());
}
