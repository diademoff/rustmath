//! Shared helpers for the M4 conic and function integration suites.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, dead_code)]

use math_core::ast::{
    AnalysisMode, Answer, AsymptoteKind, ConicProperties, Expr, FuncKind, FunctionAnalysis,
    MethodId, Opts, RelOp, Solution,
};
use math_core::{solve, verify};

pub fn i(value: i64) -> Expr {
    Expr::int(value)
}
pub fn x() -> Expr {
    Expr::sym("x")
}
pub fn y() -> Expr {
    Expr::sym("y")
}
pub fn pow(base: Expr, exponent: i64) -> Expr {
    Expr::pow(base, i(exponent))
}
pub fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
pub fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
pub fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
pub fn sqrt(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![arg])
}
pub fn ln(arg: Expr) -> Expr {
    Expr::func(FuncKind::Ln, vec![arg])
}
pub fn sin(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![arg])
}
pub fn frac(numer: Expr, denom: Expr) -> Expr {
    mul(vec![numer, pow(denom, -1)])
}
pub fn conic_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}
pub fn func_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}
pub fn solved(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    let report = verify(&solution);
    assert!(report.passed(), "verification failed: {report:?}");
    solution
}
pub fn conic(problem: &Expr, opts: &Opts) -> ConicProperties {
    let solution = solved(problem, opts);
    assert_eq!(solution.method, MethodId::ConicClassify);
    match solution.answer {
        Answer::Conic(value) => value,
        other => panic!("expected conic answer, got {other:?}"),
    }
}
pub fn analysis(problem: &Expr, opts: &Opts) -> FunctionAnalysis {
    let solution = solved(problem, opts);
    assert_eq!(solution.method, MethodId::FunctionAnalyze);
    match solution.answer {
        Answer::FunctionAnalysis(value) => value,
        other => panic!("expected function analysis, got {other:?}"),
    }
}
pub fn circle() -> Expr {
    eq(add(vec![pow(x(), 2), pow(y(), 2), i(-4)]), i(0))
}
pub fn ellipse() -> Expr {
    eq(
        add(vec![
            frac(pow(x(), 2), i(4)),
            frac(pow(y(), 2), i(9)),
            i(-1),
        ]),
        i(0),
    )
}
pub fn hyperbola() -> Expr {
    eq(
        add(vec![pow(x(), 2), mul(vec![i(-1), pow(y(), 2)]), i(-1)]),
        i(0),
    )
}
pub fn parabola() -> Expr {
    eq(add(vec![pow(x(), 2), mul(vec![i(-1), y()])]), i(0))
}
pub fn has_vertical(result: &FunctionAnalysis) -> bool {
    result
        .asymptotes
        .iter()
        .any(|item| item.kind == AsymptoteKind::Vertical)
}
pub fn has_horizontal(result: &FunctionAnalysis) -> bool {
    result
        .asymptotes
        .iter()
        .any(|item| item.kind == AsymptoteKind::Horizontal)
}
pub fn has_oblique(result: &FunctionAnalysis) -> bool {
    result
        .asymptotes
        .iter()
        .any(|item| item.kind == AsymptoteKind::Oblique)
}
pub fn total_samples(result: &FunctionAnalysis) -> usize {
    result.graph_samples.iter().map(Vec::len).sum()
}
pub fn crosses(result: &FunctionAnalysis, point: i64) -> bool {
    let point = point * 1_000_000;
    result.graph_samples.iter().any(|segment| {
        segment.windows(2).any(|pair| {
            let (low, high) = (pair[0].0.min(pair[1].0), pair[0].0.max(pair[1].0));
            low < point && point < high
        })
    })
}
