//! Shared helpers for the M5-04 M3/M4 textbook-depth suite.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    AnalysisMode, Answer, Confidence, Expr, MethodId, Obligation, Opts, RelOp, Solution, SymbolId,
};
use math_core::verify::fixtures::verify_trig_equiv;
use math_core::verify::{VerificationContext, fixtures, verify_step};
use math_core::{canon, parse_protocol, solve, to_expr, verify};

/// Parses one protocol expression.
#[must_use]
pub fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

/// Canonicalizes, panicking on out-of-scope input.
#[must_use]
pub fn norm(value: &Expr) -> Expr {
    canon(value).unwrap()
}

/// Trig-aware value equality used to pin unchanged final answers.
#[must_use]
pub fn same_value(actual: &Expr, expected: &Expr) -> bool {
    verify_trig_equiv(actual, expected)
        || matches!((canon(actual), canon(expected)), (Ok(l), Ok(r)) if l == r)
}

/// Solves and asserts the full solution verifies.
#[must_use]
pub fn solved(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed(), "verify failed for {problem}");
    solution
}

/// Extracts an expression answer.
#[must_use]
pub fn answer_expr(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}

/// Pins an expression answer, `Proved` confidence and depth `args`.
pub fn depth(problem: &Expr, opts: &Opts, expected: &Expr, min_args: usize) -> Solution {
    let solution = solved(problem, opts);
    assert_eq!(solution.confidence, Confidence::Proved, "{problem}");
    assert!(same_value(&answer_expr(&solution), expected), "{problem}");
    assert!(
        solution.steps.iter().any(|s| s.args.len() >= min_args),
        "{problem}"
    );
    solution
}

/// Pins an antiderivative answer, `Proved` confidence and depth `args`.
pub fn depth_anti(problem: &Expr, opts: &Opts, expected: &Expr, min_args: usize) {
    let solution = solved(problem, opts);
    assert_eq!(solution.confidence, Confidence::Proved, "{problem}");
    match &solution.answer {
        Answer::Antiderivative { expr: value, .. } => {
            assert!(same_value(value, expected), "{problem}");
        }
        other => panic!("expected antiderivative for {problem}, got {other:?}"),
    }
    assert!(
        solution.steps.iter().any(|s| s.args.len() >= min_args),
        "{problem}"
    );
}

/// Asserts a forged `after` value is rejected by `verify`.
pub fn reject_after(problem: &Expr, opts: &Opts, wrong: Expr) {
    let solution = solved(problem, opts);
    let mut forged = solution.clone();
    let last = forged.steps.len() - 1;
    forged.steps[last].after = wrong.clone();
    if let Answer::Expr(_) = forged.answer {
        forged.answer = Answer::Expr(wrong);
    }
    forged.confidence = Confidence::Proved;
    assert!(!verify(&forged).passed(), "{problem}");
}

/// Asserts a textbook two-step chain verifies step by step.
pub fn chain2(full: &Solution, mid: Expr, obligation: Obligation, args: Vec<Expr>) {
    let domain = math_core::ast::Domain::real();
    let ctx = VerificationContext {
        original_problem: &full.problem,
        target_var: None,
        target_vars: &[],
        active_domain: &domain,
        answer: Some(&full.answer),
    };
    let mut first = fixtures::step(
        "m5_textbook",
        full.problem.clone(),
        mid.clone(),
        obligation.clone(),
    );
    first.args = args.clone();
    let mut second = fixtures::step("m5_textbook", mid, answer_expr(full), obligation);
    second.args = args;
    assert!(verify_step(&ctx, &first, 0).failure.is_none());
    assert!(verify_step(&ctx, &second, 1).failure.is_none());
}

/// Integer literal.
#[must_use]
pub fn i(value: i64) -> Expr {
    Expr::int(value)
}

/// Symbol literal.
#[must_use]
pub fn sym(name: &str) -> Expr {
    Expr::sym(name)
}

/// Symbol identifier.
#[must_use]
pub fn sid(name: &str) -> SymbolId {
    SymbolId::new(name)
}

/// `y` differentiated `order` times in `x`.
#[must_use]
pub fn dx(order: u8) -> Expr {
    Expr::deriv(sym("y"), Some(sid("x")), order)
}

/// Equation literal.
#[must_use]
pub fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}

/// Sum literal.
#[must_use]
pub fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}

/// Product literal.
#[must_use]
pub fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}

/// Negation literal.
#[must_use]
pub fn neg(value: Expr) -> Expr {
    mul(vec![i(-1), value])
}

/// Forced-method options.
#[must_use]
pub fn meth(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}

/// Area-mode options.
#[must_use]
pub fn area_o() -> Opts {
    Opts::new().with_area_mode(true)
}

/// Integer matrix literal.
#[must_use]
pub fn mat(rows: Vec<Vec<i64>>) -> Expr {
    Expr::matrix(
        rows.into_iter()
            .map(|row| row.into_iter().map(i).collect())
            .collect(),
    )
}

/// Infinite `n`-series literal.
#[must_use]
pub fn ksum(body: Expr, lower: i64) -> Expr {
    Expr::sum(body, sid("n"), i(lower), Expr::infinity())
}

/// Conic-analysis options.
#[must_use]
pub fn conic_o() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}

/// Complex-polar options.
#[must_use]
pub fn polar_o() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar)
}
