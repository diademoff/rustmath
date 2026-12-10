//! M4-06 end-to-end coverage: complex arithmetic, polar form, roots and combinatorics.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, BaseSet, Completeness, Confidence, Expr, FuncKind, MathConst, MethodId,
    Obligation, Opts, Solution, Unsupported,
};
use math_core::canon::canon;
use math_core::num::Int;
use math_core::{parse_protocol, solve, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn solved(input: &Expr, opts: &Opts) -> Solution {
    let solution = solve(input, opts).unwrap();
    assert!(verify(&solution).passed());
    assert_eq!(solution.confidence, Confidence::Proved);
    solution
}
fn cplx_opts() -> Opts {
    Opts::new().with_allow_complex(true)
}
fn polar_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar)
}
fn ii() -> Expr {
    Expr::constant(MathConst::I)
}
fn pi() -> Expr {
    Expr::constant(MathConst::Pi)
}
fn norm(value: Expr) -> Expr {
    canon(&value).unwrap()
}
fn cplx(re: i64, im: i64) -> Expr {
    if im == 0 {
        return Expr::int(re);
    }
    let term = match im {
        1 => ii(),
        -1 => Expr::mul(vec![Expr::int(-1), ii()]),
        _ => Expr::mul(vec![Expr::int(im), ii()]),
    };
    if re == 0 {
        term
    } else {
        Expr::add(vec![Expr::int(re), term])
    }
}
fn answer_expr(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        _ => panic!("expected expression answer"),
    }
}
fn root_exprs(solution: &Solution) -> Vec<Expr> {
    match &solution.answer {
        Answer::RootSet {
            roots,
            completeness,
        } => {
            assert_eq!(*completeness, Completeness::Complete);
            assert_eq!(solution.domain.base_set, BaseSet::Complex);
            roots.iter().map(|root| root.expr.clone()).collect()
        }
        _ => panic!("expected root set"),
    }
}
fn assert_roots(solution: &Solution, mut expected: Vec<Expr>) {
    let mut actual = root_exprs(solution);
    expected.sort();
    actual.sort();
    assert_eq!(actual, expected);
}
fn sqrt(value: i64) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![Expr::int(value)])
}
fn pi_frac(num: i64, den: i64) -> Expr {
    Expr::mul(vec![Expr::rat(num, den), pi()])
}
fn polar_parts(solution: &Solution) -> (Expr, Expr, Expr, Expr, Expr) {
    match &solution.answer {
        Answer::Complex(form) => (
            form.rectangular.clone(),
            form.modulus.clone(),
            form.argument.clone(),
            form.polar.clone(),
            form.exponential.clone(),
        ),
        _ => panic!("expected complex answer"),
    }
}
macro_rules! proved_cases {
    ($($name:ident: $problem:expr, $opts:expr, $method:expr, $expected:expr;)*) => {
        $(#[test]
        fn $name() {
            let solution = solved(&$problem, &$opts);
            assert_eq!(solution.method, $method);
            assert_eq!(norm(answer_expr(&solution)), norm($expected));
        })*
    };
}
macro_rules! err_cases {
    ($($name:ident: $problem:expr, $opts:expr, $expected:expr;)*) => {
        $(#[test]
        fn $name() {
            let error = solve(&$problem, &$opts).unwrap_err();
            assert_eq!(error, $expected);
        })*
    };
}
macro_rules! method_cases {
    ($($name:ident: $problem:expr, $opts:expr, $method:expr;)*) => {
        $(#[test]
        fn $name() {
            assert_eq!(solved(&$problem, &$opts).method, $method);
        })*
    };
}
err_cases! {
    arith_div_zero: expr("{frac({1},{(1+imag({}))-(1+imag({}))})}"), Opts::new(), Unsupported::OutOfScope("division_by_zero");
    arith_arg_rejected: Expr::func(FuncKind::Arg, vec![cplx(1, 1)]), Opts::new(), Unsupported::OutOfScope("complex_arg_use_polar");
    polar_nonspecial: cplx(3, 4), polar_opts(), Unsupported::OutOfScope("complex_polar_nonspecial_argument");
    roots_irreducible: expr("{x^3-2=0}"), cplx_opts(), Unsupported::OutOfScope("complex_irreducible_deg_gt_2");
    comb_budget: Expr::func(FuncKind::Factorial, vec![Expr::int(501)]), Opts::new(), Unsupported::OutOfScope("combinatorics_budget");
    comb_negative: Expr::func(FuncKind::Factorial, vec![Expr::int(-1)]), Opts::new(), Unsupported::OutOfScope("combinatorics_budget");
    comb_noninteger: Expr::func(FuncKind::Choose, vec![Expr::int(5), Expr::rat(1, 2)]), Opts::new(), Unsupported::OutOfScope("combinatorics_budget");
    binom_seventeen: expr("{(x+y)^17}"), Opts::new().with_method(MethodId::BinomialExpansion), Unsupported::OutOfScope("combinatorics_budget");
}
method_cases! {
    arith_single_value: expr("{(2+3*imag({}))}"), Opts::new().with_method(MethodId::ComplexArith), MethodId::ComplexArith;
    polar_forced_method: expr("{(1+imag({}))}"), Opts::new().with_method(MethodId::ComplexPolar), MethodId::ComplexPolar;
    binom_cube: expr("{(x+y)^3}"), Opts::new().with_method(MethodId::BinomialExpansion), MethodId::BinomialExpansion;
    binom_sixteen: expr("{(x+y)^16}"), Opts::new().with_method(MethodId::BinomialExpansion), MethodId::BinomialExpansion;
    binom_mixed: expr("{(2x+3)^2}"), Opts::new().with_method(MethodId::BinomialExpansion), MethodId::BinomialExpansion;
    binom_forced: expr("{(x+1)^2}"), Opts::new().with_method(MethodId::BinomialExpansion), MethodId::BinomialExpansion;
}
proved_cases! {
    arith_add: expr("{(1+2*imag({}))+(3+4*imag({}))}"), Opts::new(), MethodId::ComplexArith, cplx(4, 6);
    arith_sub: expr("{(5+imag({}))-(2+3*imag({}))}"), Opts::new(), MethodId::ComplexArith, cplx(3, -2);
    arith_mul: expr("{(1+2*imag({}))*(3-4*imag({}))}"), Opts::new(), MethodId::ComplexArith, cplx(11, 2);
    arith_div: expr("{frac({1+imag({})},{1-imag({})})}"), Opts::new(), MethodId::ComplexArith, cplx(0, 1);
    arith_pow: expr("{(1+imag({}))^2}"), Opts::new(), MethodId::ComplexArith, cplx(0, 2);
    arith_ipow: expr("{imag({})^2}"), Opts::new(), MethodId::ComplexArith, Expr::int(-1);
    arith_ipow_three: expr("{imag({})^3}"), Opts::new(), MethodId::ComplexArith, cplx(0, -1);
    arith_re: Expr::func(FuncKind::Re, vec![cplx(3, 4)]), Opts::new(), MethodId::ComplexArith, Expr::int(3);
    arith_im: Expr::func(FuncKind::Im, vec![cplx(3, 4)]), Opts::new(), MethodId::ComplexArith, Expr::int(4);
    arith_conj: Expr::func(FuncKind::Conj, vec![cplx(2, -3)]), Opts::new(), MethodId::ComplexArith, cplx(2, 3);
    arith_abs: Expr::func(FuncKind::Abs, vec![cplx(3, 4)]), Opts::new(), MethodId::ComplexArith, Expr::int(5);
    arith_nested: expr("{(1+imag({}))*(1-imag({}))}"), Opts::new(), MethodId::ComplexArith, Expr::int(2);
    arith_pow_neg: Expr::pow(Expr::add(vec![Expr::int(1), ii()]), Expr::int(-1)), Opts::new(), MethodId::ComplexArith, Expr::add(vec![Expr::rat(1, 2), Expr::mul(vec![Expr::rat(-1, 2), ii()])]);
    arith_sqrt_times_i: expr("{(1+imag({}))*root2({2})}"), Opts::new(), MethodId::ComplexArith, Expr::add(vec![sqrt(2), Expr::mul(vec![sqrt(2), ii()])]);
    comb_fact: expr("{factorial({5})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(120);
    comb_fact_zero: expr("{factorial({0})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(1);
    comb_fact_large: expr("{factorial({20})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::Int(Int::factorial(20).unwrap());
    comb_choose: expr("{choose({5},{2})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(10);
    comb_perm: expr("{permutation({5},{2})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(20);
    comb_choose_zero: expr("{choose({5},{0})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(1);
    comb_choose_all: expr("{choose({5},{5})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(1);
    comb_choose_k_gt_n: expr("{choose({3},{5})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(0);
    comb_expr_sum: expr("{choose({5},{2})+factorial({3})}"), Opts::new(), MethodId::CombinatoricsEval, Expr::int(16);
    binom_square: expr("{(x+1)^2}"), Opts::new().with_method(MethodId::BinomialExpansion), MethodId::BinomialExpansion, Expr::add(vec![Expr::pow(Expr::sym("x"), Expr::int(2)), Expr::mul(vec![Expr::int(2), Expr::sym("x")]), Expr::int(1)]);
    binom_numeric: expr("{(1+2)^3}"), Opts::new().with_method(MethodId::BinomialExpansion), MethodId::BinomialExpansion, Expr::int(27);
}
#[test]
fn polar_basic() {
    let solution = solved(&expr("{(1+imag({}))}"), &polar_opts());
    assert_eq!(solution.method, MethodId::ComplexPolar);
    let (rect, modulus, argument, _, _) = polar_parts(&solution);
    assert_eq!(rect, Expr::add(vec![Expr::int(1), ii()]));
    assert_eq!(modulus, sqrt(2));
    assert_eq!(argument, pi_frac(1, 4));
}
#[test]
fn polar_exp_shapes() {
    let solution = solved(&expr("{(1+imag({}))}"), &polar_opts());
    let (_, _, _, polar, exponential) = polar_parts(&solution);
    let half = Expr::mul(vec![Expr::rat(1, 2), sqrt(2)]);
    let expected_polar = Expr::mul(vec![
        sqrt(2),
        Expr::add(vec![half.clone(), Expr::mul(vec![ii(), half])]),
    ]);
    assert_eq!(polar, expected_polar);
    let expected_exp = Expr::mul(vec![
        sqrt(2),
        Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![ii(), pi_frac(1, 4)]),
        ),
    ]);
    assert_eq!(exponential, expected_exp);
}
#[test]
fn polar_neg_real() {
    let problem = Expr::add(vec![Expr::int(-2), Expr::mul(vec![Expr::int(0), ii()])]);
    let solution = solved(&problem, &polar_opts());
    let (_, modulus, argument, _, _) = polar_parts(&solution);
    assert_eq!(modulus, Expr::func(FuncKind::Sqrt, vec![Expr::int(4)]));
    assert_eq!(argument, pi());
}
#[test]
fn polar_imag_axis() {
    let solution = solved(&Expr::mul(vec![Expr::int(3), ii()]), &polar_opts());
    let (_, modulus, argument, _, _) = polar_parts(&solution);
    assert_eq!(modulus, Expr::func(FuncKind::Sqrt, vec![Expr::int(9)]));
    assert_eq!(argument, pi_frac(1, 2));
}
#[test]
fn polar_zero() {
    let problem = Expr::add(vec![Expr::int(0), Expr::mul(vec![Expr::int(0), ii()])]);
    let solution = solved(&problem, &polar_opts());
    let (_, _, argument, _, _) = polar_parts(&solution);
    assert_eq!(argument, Expr::int(0));
}
#[test]
fn polar_third_quadrant() {
    let solution = solved(&cplx(-1, -1), &polar_opts());
    let (_, _, argument, _, _) = polar_parts(&solution);
    assert_eq!(argument, pi_frac(-3, 4));
}
#[test]
fn roots_quad_imag() {
    let solution = solved(&expr("{x^2+1=0}"), &cplx_opts());
    assert_eq!(solution.method, MethodId::ComplexPolyRoots);
    assert_eq!(
        solution.steps.last().unwrap().obligation,
        Obligation::RootIsolation { degree: 2 }
    );
    assert_roots(&solution, vec![ii(), Expr::mul(vec![Expr::int(-1), ii()])]);
}
#[test]
fn roots_quad_shifted() {
    let solution = solved(&expr("{x^2+2*x+5=0}"), &cplx_opts());
    assert_roots(&solution, vec![cplx(-1, 2), cplx(-1, -2)]);
}
#[test]
fn roots_cubic_unity() {
    let solution = solved(&expr("{x^3-1=0}"), &cplx_opts());
    let roots = root_exprs(&solution);
    assert_eq!(roots.len(), 3);
    assert!(roots.contains(&Expr::int(1)));
}
#[test]
fn roots_cubic_plus() {
    let solution = solved(&expr("{x^3+1=0}"), &cplx_opts());
    let roots = root_exprs(&solution);
    assert_eq!(roots.len(), 3);
    assert!(roots.contains(&Expr::int(-1)));
}
#[test]
fn roots_quartic() {
    let solution = solved(&expr("{x^4-1=0}"), &cplx_opts());
    assert_roots(
        &solution,
        vec![Expr::int(-1), Expr::int(1), ii(), cplx(0, -1)],
    );
}
#[test]
fn roots_biquadratic() {
    let solution = solved(&expr("{x^4+5*x^2+4=0}"), &cplx_opts());
    assert_roots(
        &solution,
        vec![cplx(0, 1), cplx(0, -1), cplx(0, 2), cplx(0, -2)],
    );
}
#[test]
fn roots_real_with_complex() {
    let solution = solved(&expr("{x^2-4=0}"), &cplx_opts());
    assert_eq!(solution.method, MethodId::ComplexPolyRoots);
    assert_eq!(solution.domain.base_set, BaseSet::Complex);
    assert_roots(&solution, vec![Expr::int(-2), Expr::int(2)]);
}
#[test]
fn roots_double() {
    let solution = solved(&expr("{x^2+2*x+1=0}"), &cplx_opts());
    match &solution.answer {
        Answer::RootSet { roots, .. } => {
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(-1));
            assert_eq!(roots[0].multiplicity, 2);
        }
        _ => panic!("expected root set"),
    }
}
#[test]
fn roots_sextic() {
    let solution = solved(&expr("{x^6-1=0}"), &cplx_opts());
    assert_eq!(root_exprs(&solution).len(), 6);
}
#[test]
fn roots_real_gate_preserved() {
    let solution = solve(&expr("{x^2+1=0}"), &Opts::new()).unwrap();
    assert!(matches!(
        solution.answer,
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
}
#[test]
fn roots_forced_method() {
    let solution = solved(
        &expr("{x^2+1=0}"),
        &Opts::new().with_method(MethodId::ComplexPolyRoots),
    );
    assert_eq!(solution.method, MethodId::ComplexPolyRoots);
    assert_roots(&solution, vec![ii(), cplx(0, -1)]);
}
#[test]
fn binom_unit_folds() {
    let solution = solve(&expr("{(x+1)^1}"), &Opts::new()).unwrap();
    assert_eq!(solution.method, MethodId::ArithmeticStandard);
}
#[test]
fn large_powers_of_i_reduce_mod_four() {
    let sum_small = solved(&expr("{(\\i)^22+(\\i)^222}"), &cplx_opts());
    assert_eq!(sum_small.answer, Answer::Expr(Expr::int(-2)));
    let sum_large = solved(
        &expr("{(\\i)^14765+(\\i)^14764+(\\i)^14762+(\\i)^14763}"),
        &cplx_opts(),
    );
    assert_eq!(sum_large.answer, Answer::Expr(Expr::int(0)));
}
#[test]
fn factorial_ratios_and_sums_simplify() {
    let ratio = solved(
        &expr("{frac({factorial({42})},{factorial({40})})}"),
        &Opts::new(),
    );
    assert_eq!(ratio.answer, Answer::Expr(Expr::int(1722)));
    assert!(ratio.steps.len() >= 2);
    let sum_ratio = solved(
        &expr("{frac({(factorial({6})+factorial({7}))},{factorial({5})})}"),
        &Opts::new(),
    );
    assert_eq!(sum_ratio.answer, Answer::Expr(Expr::int(48)));
    let frac_ratio = solved(
        &expr("{frac({(factorial({7})+factorial({8}))},{(factorial({6})+factorial({7}))})}"),
        &Opts::new(),
    );
    assert_eq!(frac_ratio.answer, Answer::Expr(Expr::rat(63, 8)));
    let sqrt_sq = solved(
        &expr("{(root2({factorial({4})*factorial({3})}))^2}"),
        &Opts::new(),
    );
    assert_eq!(sqrt_sq.answer, Answer::Expr(Expr::int(144)));
}
