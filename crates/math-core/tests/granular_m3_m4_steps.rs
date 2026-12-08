//! Granular M3/M4 calculus, matrix, complex and vector calculation chains.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, CalcKind, Confidence, Expr, MathConst, MethodId, Opts, Solution, Step, StepDetail,
};
use math_core::{parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> Solution {
    let solution = solve(&expression(input), opts).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn lines(step: &Step) -> &[math_core::ast::CalcLine] {
    match &step.detail {
        Some(StepDetail::Calculations(lines)) => lines,
        other => panic!("missing calculations on {}: {other:?}", step.rule),
    }
}

fn expr_chain(step: &Step) -> &[Expr] {
    lines(step)
        .iter()
        .find(|line| matches!(line.kind, CalcKind::ExprChain))
        .map(|line| line.chain.as_slice())
        .unwrap_or_else(|| panic!("missing expression chain on {}", step.rule))
}

fn contains(chain: &[Expr], needle: &str) -> bool {
    chain.iter().any(|expr| expr.to_string().contains(needle))
}

#[test]
fn ftc_definite_integral_shows_endpoint_arithmetic() {
    let solution = solved("{integral_def({0},{1},{x^2},{x})}", &Opts::new());
    let chain = expr_chain(step_by_rule(&solution, "integrate_definite"));
    assert!(chain.len() >= 4, "collapsed FTC chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::rat(1, 3)));
    assert!(contains(chain, "1^3"));
    assert!(contains(chain, "0^3"));
}

#[test]
fn direct_limit_shows_substitution_and_arithmetic() {
    let solution = solved("{lim({x},{3},{x^2+2*x-1})}", &Opts::new());
    let step = step_by_rule(&solution, "limit_direct");
    let chain = lines(step)
        .iter()
        .find(|line| matches!(line.kind, CalcKind::Limit { .. }))
        .map(|line| line.chain.as_slice())
        .expect("limit chain");
    assert!(chain.len() >= 4, "collapsed limit chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(14)));
    assert!(contains(chain, "3^2"));
    assert!(contains(chain, "9 + 6"));
}

#[test]
fn two_by_two_determinant_shows_cofactor_arithmetic() {
    let solution = solved(
        "{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}",
        &Opts::new(),
    );
    let step = step_by_rule(&solution, "matrix_det_eval");
    let line = lines(step)
        .iter()
        .find(|line| matches!(line.kind, CalcKind::Det))
        .expect("determinant line");
    assert!(
        line.chain.len() >= 2,
        "collapsed determinant: {:?}",
        line.chain
    );
    assert_eq!(line.chain.last(), Some(&Expr::int(-2)));
    assert!(contains(&line.chain, "*"));
}

#[test]
fn three_by_three_determinant_shows_cofactor_expansion() {
    let solution = solved(
        "{det({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})})})}",
        &Opts::new(),
    );
    let line = lines(step_by_rule(&solution, "matrix_det_eval"))
        .iter()
        .find(|line| matches!(line.kind, CalcKind::Det))
        .expect("determinant line");
    assert!(
        line.chain.len() >= 3,
        "collapsed determinant: {:?}",
        line.chain
    );
    assert_eq!(line.chain.last(), Some(&Expr::int(-3)));
}

#[test]
fn complex_polar_modulus_shows_squares_and_root() {
    let opts = Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar);
    let solution = solved("{3+3*imag({})}", &opts);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "complex_polar_form")
        .expect("polar step");
    let chain = expr_chain(step);
    assert!(chain.len() >= 4, "collapsed modulus chain: {chain:?}");
    assert_eq!(
        chain.last(),
        Some(&Expr::func(
            math_core::ast::FuncKind::Sqrt,
            vec![Expr::int(18)]
        ))
    );
    assert!(contains(chain, "3^2"));
    assert!(contains(chain, "9 + 9"));
}

#[test]
fn complex_product_shows_imaginary_square() {
    let solution = solved("{(1+2*imag({}))*(3-imag({}))}", &Opts::new());
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "complex_arith_eval")
        .expect("complex step");
    let square = Expr::pow(Expr::constant(MathConst::I), Expr::int(2));
    assert!(
        lines(step)
            .iter()
            .any(|line| line.chain.first() == Some(&square)),
        "missing i^2 chain on {}",
        step.rule
    );
}

#[test]
fn vector_norm_shows_products_and_sum() {
    let opts = Opts::new().with_method(MethodId::VectorOps);
    let solution = solved(
        "{abs({mat({mat_row({3})},{mat_row({4})},{mat_row({0})})})}",
        &opts,
    );
    let chain = expr_chain(step_by_rule(&solution, "vector_ops_eval"));
    assert!(chain.len() >= 4, "collapsed norm chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(5)));
    assert!(contains(chain, "3*3"));
    assert!(contains(chain, "4*4"));
}

#[test]
fn vector_dot_shows_products_and_sum() {
    let opts = Opts::new().with_method(MethodId::VectorOps);
    let solution = solved("{mat({mat_row({1},{2})})*mat({mat_row({3},{4})})}", &opts);
    let chain = expr_chain(step_by_rule(&solution, "vector_ops_eval"));
    assert!(chain.len() >= 3, "collapsed dot chain: {chain:?}");
    assert_eq!(chain.last(), Some(&Expr::int(11)));
    assert!(contains(chain, "2*4"));
}
