//! M5-04 textbook intermediate-step depth for M3 and M4.
//
//! Every case pins an unchanged final answer, asserts `verify` passes,
//! checks textbook intermediates travel in step `args`, and forged
//! rewrites are rejected with zero false `Proved`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod m5_depth_support;
use m5_depth_support::{
    add, answer_expr, area_o, chain2, conic_o, depth, depth_anti, dx, eq, expr, i, ksum, mat, meth,
    mul, neg, norm, polar_o, reject_after, sid, solved, sym,
};
use math_core::ast::{
    Answer, Completeness, ComplexForm, Confidence, ConvergenceVerdict, Expr, MethodId, Obligation,
    OdeForm, Opts, SeriesTestKind,
};
use math_core::verify;

macro_rules! depth_cases {
    ($(($name:ident, $opts:expr, $problem:expr, $expected:expr, $min:expr)),* $(,)?) => {
        $(#[test] fn $name() { depth(&$problem, &$opts, &$expected, $min); })*
    };
}
macro_rules! anti_cases {
    ($(($name:ident, $opts:expr, $problem:expr, $expected:expr, $min:expr)),* $(,)?) => {
        $(#[test] fn $name() { depth_anti(&$problem, &$opts, &$expected, $min); })*
    };
}
macro_rules! ode_cases {
    ($(($name:ident, $problem:expr, $form:expr, $complete:expr, $min:expr)),* $(,)?) => {
        $(#[test] fn $name() {
            let solution = solved(&$problem, &Opts::new());
            assert_eq!(solution.confidence, Confidence::Proved);
            match &solution.answer {
                Answer::Ode(value) => {
                    assert_eq!(value.form, $form);
                    assert_eq!(value.completeness, $complete);
                }
                other => panic!("unexpected answer {other:?}"),
            }
            assert!(solution.steps.iter().any(|s| s.args.len() >= $min));
        })*
    };
}
macro_rules! series_cases {
    ($(($name:ident, $problem:expr, $verdict:expr, $test:expr)),* $(,)?) => {
        $(#[test] fn $name() {
            let solution = solved(&$problem, &Opts::new());
            assert_eq!(solution.confidence, Confidence::Proved);
            match &solution.answer {
                Answer::Series(value) => {
                    assert_eq!(value.verdict, $verdict);
                    assert_eq!(value.test, $test);
                }
                other => panic!("unexpected answer {other:?}"),
            }
            assert!(solution.steps.iter().any(|s| !s.args.is_empty()));
        })*
    };
}
macro_rules! forge_cases {
    ($(($name:ident, $opts:expr, $problem:expr, $wrong:expr)),* $(,)?) => {
        $(#[test] fn $name() { reject_after(&$problem, &$opts, $wrong); })*
    };
}
depth_cases! {
    (m3_deriv_sum, Opts::new(), expr("{derivation_diff({x},{x^2+3x})}"), expr("{2x+3}"), 1),
    (m3_deriv_product, Opts::new(), expr("{derivation_diff({x},{x*sin({x})})}"), expr("{sin({x})+x*cos({x})}"), 1),
    (m3_deriv_quotient, Opts::new(), expr("{derivation_diff({x},{frac({x},{x+1})})}"), expr("{frac({1},{(x+1)^2})}"), 1),
    (m3_deriv_chain, Opts::new(), expr("{derivation_diff({x},{sin({2x})})}"), expr("{2*cos({2x})}"), 1),
    (m3_deriv_higher, Opts::new().with_deriv_order(2), expr("{x^3}"), expr("{6x}"), 1),
    (m3_limit_direct, Opts::new(), expr("{lim({2},{x^2})}"), i(4), 1),
    (m3_limit_algebraic, meth(MethodId::LimitAlgebraic), expr("{lim({1},{frac({x^2-1},{x-1})})}"), i(2), 1),
    (m3_limit_lhopital, meth(MethodId::LimitLHopital), expr("{lim({2},{frac({x^2-4},{x-2})})}"), i(4), 2),
    (m3_limit_taylor, meth(MethodId::LimitTaylor), expr("{lim({0},{frac({sin({x})},{x})})}"), i(1), 1),
    (m3_definite_ftc, Opts::new(), expr("{integral_def({0},{2},{x^2})}"), expr("{frac({8},{3})}"), 2),
    (m3_eval_bar, Opts::new(), expr("{integralrightdash({x^2},{0},{1})}"), i(1), 1),
    (m3_area_split, area_o(), expr("{integral_def({-2},{2},{x^2-1})}"), i(4), 2),
    (m3_trig_eval, Opts::new(), expr("{sin({frac({pi},{2})})}"), i(1), 0),
    (m4_complex_arith, Opts::new(), expr("{(1+2*imag({}))+(3+4*imag({}))}"), expr("{(4+6*imag({}))}"), 0),
    (m4_combinatorics_fact, Opts::new(), expr("{factorial({5})}"), i(120), 0),
    (m4_binomial_cube, meth(MethodId::BinomialExpansion), expr("{(x+1)^2}"), expr("{x^2+2x+1}"), 0),
    (m4_matrix_det, Opts::new(), Expr::det(mat(vec![vec![1, 2], vec![3, 4]])), i(-2), 2),
    (m4_matrix_rank, meth(MethodId::MatrixRank), mat(vec![vec![1, 2], vec![2, 4]]), i(1), 2),
    (m4_vector_dot, meth(MethodId::VectorOps), mul(vec![Expr::matrix(vec![vec![i(1), i(2)]]), Expr::matrix(vec![vec![i(3), i(4)]])]), i(11), 0),
    (m4_series_finite, Opts::new(), Expr::sum(sym("k"), sid("k"), i(1), i(4)), i(10), 0),
}
anti_cases! {
    (m3_integral_table, meth(MethodId::IntegralTable), expr("{integral({x^2})}"), expr("{frac({x^3},{3})}"), 0),
    (m3_integral_subst, meth(MethodId::IntegralSubstitution), expr("{integral({sin({x})*cos({x})})}"), expr("{frac({sin({x})^2},{2})}"), 2),
    (m3_integral_parts, meth(MethodId::IntegralByParts), expr("{integral({x*ln({x})})}"), expr("{frac({x^2*ln({x})},{2})-frac({x^2},{4})}"), 2),
    (m3_integral_frac, meth(MethodId::IntegralPartialFractions), expr("{integral({frac({1},{x^2-1})})}"), expr("{frac({ln({abs({x-1})})},{2})-frac({ln({abs({x+1})})},{2})}"), 2),
}
ode_cases! {
    (m4_ode_first_separation, eq(dx(1), sym("y")), OdeForm::Explicit, Completeness::SoundOnly, 1),
    (m4_ode_first_linear_ivp, Expr::system(vec![eq(add(vec![dx(1), sym("y")]), sym("x")), eq(Expr::func_call(sid("y"), 0, vec![i(1)]), i(0))]), OdeForm::Particular, Completeness::Complete, 1),
    (m4_ode_second_char_poly, eq(add(vec![dx(2), neg(sym("y"))]), i(0)), OdeForm::Explicit, Completeness::Complete, 2),
}
series_cases! {
    (m4_series_pseries, ksum(Expr::pow(sym("n"), i(-2)), 1), ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::PSeries),
    (m4_series_ratio, ksum(Expr::pow(Expr::rat(1, 2), sym("n")), 0), ConvergenceVerdict::ConvergesAbsolutely, SeriesTestKind::RootTest),
}
forge_cases! {
    (m3_limit_forged, Opts::new(), expr("{lim({2},{x^2})}"), i(5)),
    (m3_area_forged, area_o(), expr("{integral_def({0},{2},{x^2})}"), i(999)),
    (m4_matrix_forged, Opts::new(), Expr::det(mat(vec![vec![1, 2], vec![3, 4]])), i(0)),
    (m4_complex_forged, polar_o(), expr("{(1+imag({}))}"), i(0)),
}
#[test]
fn m3_deriv_chain_steps_verify() {
    let full = solved(&expr("{derivation_diff({x},{x^2+3x})}"), &Opts::new());
    let raw = full
        .steps
        .iter()
        .find_map(|s| s.args.first().cloned())
        .expect("expansion");
    assert_eq!(norm(&raw), norm(&answer_expr(&full)));
    chain2(&full, raw, Obligation::DerivativeCheck, Vec::new());
}
#[test]
fn m3_limit_chain_steps_verify() {
    let full = solved(&expr("{lim({3},{2x+1})}"), &Opts::new());
    chain2(
        &full,
        add(vec![i(6), i(1)]),
        Obligation::LimitCheck,
        Vec::new(),
    );
}
#[test]
fn m3_definite_chain_steps_verify() {
    let full = solved(&expr("{integral_def({0},{1},{x^2})}"), &Opts::new());
    let primitive = full.steps[0].args.first().cloned().expect("primitive");
    let bar = full.steps[0]
        .args
        .iter()
        .find(|a| **a != primitive)
        .cloned()
        .expect("bar");
    assert_eq!(norm(&bar), norm(&answer_expr(&full)));
    chain2(
        &full,
        bar,
        Obligation::DefiniteIntegralCheck,
        vec![primitive],
    );
}
#[test]
fn m3_limit_no_false_proved() {
    for input in [
        "{lim({2},{x^2})}",
        "{lim({1},{frac({x^2-1},{x-1})})}",
        "{lim({0},{frac({sin({x})},{x})})}",
    ] {
        let solution = solved(&expr(input), &Opts::new());
        let all_proved = solution
            .steps
            .iter()
            .all(|s| s.confidence == Confidence::Proved);
        assert_eq!(
            solution.confidence == Confidence::Proved,
            all_proved,
            "{input}"
        );
    }
}
#[test]
fn m3_integral_forged_rejected() {
    let solution = solved(&expr("{integral({x^2})}"), &Opts::new());
    let mut forged = solution.clone();
    forged.steps[0].after = sym("x");
    forged.answer = match &solution.answer {
        Answer::Antiderivative { var, constant, .. } => Answer::Antiderivative {
            expr: sym("x"),
            var: var.clone(),
            constant: constant.clone(),
        },
        other => panic!("unexpected answer {other:?}"),
    };
    assert!(!verify(&forged).passed());
}
#[test]
fn m3_improper_converges() {
    let solution = solved(
        &expr("{integral_def({1},{inf},{frac({1},{x^2})})}"),
        &Opts::new(),
    );
    assert!(verify(&solution).passed());
    assert_eq!(answer_expr(&solution), i(1));
    assert!(solution.steps.iter().any(|s| !s.args.is_empty()));
}
#[test]
fn m4_complex_polar_depth() {
    let solution = solved(&expr("{(1+imag({}))}"), &polar_o());
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.steps.iter().any(|s| s.args.len() >= 2));
    match &solution.answer {
        Answer::Complex(ComplexForm {
            modulus, argument, ..
        }) => {
            assert_eq!(norm(modulus), norm(&expr("{root2({2})}")));
            assert_eq!(norm(argument), norm(&expr("{frac({pi},{4})}")));
        }
        other => panic!("unexpected answer {other:?}"),
    }
}
#[test]
fn m4_matrix_inverse_depth() {
    let problem = Expr::pow(mat(vec![vec![2, 1], vec![1, 3]]), i(-1));
    let expected = Expr::matrix(vec![
        vec![Expr::rat(3, 5), Expr::rat(-1, 5)],
        vec![Expr::rat(-1, 5), Expr::rat(2, 5)],
    ]);
    let solution = depth(&problem, &Opts::new(), &expected, 3);
    assert_eq!(solution.method, MethodId::MatrixInverse);
}
#[test]
fn m4_matrix_eigen_depth() {
    let solution = solved(
        &mat(vec![vec![2, 0], vec![0, 3]]),
        &meth(MethodId::MatrixEigen),
    );
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.steps.iter().any(|s| !s.args.is_empty()));
    match &solution.answer {
        Answer::Eigen(value) => assert_eq!(value.pairs.len(), 2),
        other => panic!("unexpected answer {other:?}"),
    }
}
#[test]
fn m4_eigen_forged_rejected() {
    let solution = solved(
        &mat(vec![vec![2, 0], vec![0, 3]]),
        &meth(MethodId::MatrixEigen),
    );
    let mut forged = solution.clone();
    if let Answer::Eigen(mut value) = forged.answer.clone() {
        value.char_poly = i(0);
        forged.answer = Answer::Eigen(value);
    } else {
        panic!("expected eigen answer");
    }
    assert!(!verify(&forged).passed());
}
#[test]
fn m4_series_radius_depth() {
    let solution = solved(&ksum(Expr::pow(sym("x"), sym("n")), 0), &Opts::new());
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.steps.iter().any(|s| !s.args.is_empty()));
    match &solution.answer {
        Answer::Series(value) => assert_eq!(value.radius.clone().expect("radius"), i(1)),
        other => panic!("unexpected answer {other:?}"),
    }
}
#[test]
fn m4_series_forged_rejected() {
    let solution = solved(&ksum(Expr::pow(sym("n"), i(-2)), 1), &Opts::new());
    let mut forged = solution.clone();
    if let Answer::Series(mut value) = forged.answer.clone() {
        value.verdict = ConvergenceVerdict::Diverges;
        forged.answer = Answer::Series(value);
    } else {
        panic!("expected series answer");
    }
    assert!(!verify(&forged).passed());
}
#[test]
fn m4_conic_circle_depth() {
    let solution = solved(
        &eq(
            add(vec![
                Expr::pow(sym("x"), i(2)),
                Expr::pow(sym("y"), i(2)),
                i(-1),
            ]),
            i(0),
        ),
        &conic_o(),
    );
    assert_eq!(solution.confidence, Confidence::Proved);
    assert_eq!(solution.method, MethodId::ConicClassify);
    assert!(solution.steps.iter().any(|s| !s.args.is_empty()));
}
#[test]
fn m4_conic_parabola_depth() {
    let solution = solved(&eq(sym("y"), Expr::pow(sym("x"), i(2))), &conic_o());
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(solution.steps.iter().any(|s| !s.args.is_empty()));
    match &solution.answer {
        Answer::Conic(props) => assert_eq!(props.kind, math_core::ast::ConicKind::Parabola),
        other => panic!("unexpected answer {other:?}"),
    }
}
#[test]
fn m4_conic_forged_rejected() {
    let solution = solved(
        &eq(
            add(vec![
                Expr::pow(sym("x"), i(2)),
                Expr::pow(sym("y"), i(2)),
                i(-1),
            ]),
            i(0),
        ),
        &conic_o(),
    );
    let mut forged = solution.clone();
    if let Answer::Conic(mut props) = forged.answer.clone() {
        props.kind = math_core::ast::ConicKind::Hyperbola;
        forged.answer = Answer::Conic(props);
    } else {
        panic!("expected conic answer");
    }
    assert!(!verify(&forged).passed());
}
#[test]
fn m4_ode_forged_rejected() {
    let solution = solved(&eq(dx(1), sym("y")), &Opts::new());
    let mut forged = solution.clone();
    if let Answer::Ode(mut value) = forged.answer.clone() {
        value.relation = eq(sym("y"), i(1));
        forged.answer = Answer::Ode(value);
    } else {
        panic!("expected ODE answer");
    }
    assert!(!verify(&forged).passed());
}
#[test]
fn m5_alt_limit_methods_agree() {
    let problem = expr("{lim({1},{frac({x^2-1},{x-1})})}");
    let algebraic = solved(&problem, &meth(MethodId::LimitAlgebraic));
    let lhopital = solved(&problem, &meth(MethodId::LimitLHopital));
    assert!(verify(&algebraic).passed() && verify(&lhopital).passed());
    assert_eq!(answer_expr(&algebraic), i(2));
    assert_eq!(answer_expr(&algebraic), answer_expr(&lhopital));
}
#[test]
fn m5_alt_definite_eval_bar_agree() {
    let definite = solved(&expr("{integral_def({0},{1},{2x})}"), &Opts::new());
    let bar = solved(&expr("{integralrightdash({x^2},{0},{1})}"), &Opts::new());
    assert!(verify(&definite).passed() && verify(&bar).passed());
    assert_eq!(answer_expr(&definite), answer_expr(&bar));
}
