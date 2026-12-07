//! Shared constructors and runners for the v1.6 M3 gate tests.
#![allow(dead_code)]

use math_core::ast::{
    Answer, Domain, Expr, FuncKind, LimitDir, Obligation, Step, SymbolId, VerifyFailure,
};
use math_core::verify::{VerificationContext, fixtures, verify_step};

pub fn i(value: i64) -> Expr {
    Expr::int(value)
}
pub fn x() -> Expr {
    Expr::sym("x")
}
pub fn u() -> Expr {
    Expr::sym("u")
}
pub fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
pub fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
pub fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
pub fn div(num: Expr, den: Expr) -> Expr {
    mul(vec![num, pow(den, i(-1))])
}
pub fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
pub fn fun(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}
pub fn sin(arg: Expr) -> Expr {
    fun(FuncKind::Sin, arg)
}
pub fn cos(arg: Expr) -> Expr {
    fun(FuncKind::Cos, arg)
}
pub fn integral(body: Expr) -> Expr {
    Expr::integral(body, Some(SymbolId::new("x")), None)
}
pub fn limit(body: Expr, point: Expr) -> Expr {
    Expr::limit(body, Some(SymbolId::new("x")), point, LimitDir::Both)
}
pub fn run(
    problem: &Expr,
    vars: &[&str],
    domain: &Domain,
    answer: Option<&Answer>,
    step: &Step,
) -> Option<VerifyFailure> {
    let vars: Vec<SymbolId> = vars.iter().map(|name| SymbolId::new(*name)).collect();
    let ctx = VerificationContext::new(problem, vars.first(), &vars, domain, answer);
    let report = verify_step(&ctx, step, 0);
    report
        .failure
        .or_else(|| report.detail_failures.first().cloned())
}
#[allow(clippy::too_many_arguments)]
pub fn check(
    problem: &Expr,
    vars: &[&str],
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) -> Option<VerifyFailure> {
    let step = fixtures::step("v16", before, after, obligation);
    run(problem, vars, domain, answer, &step)
}

/// Checks a step whose problem is its own `before` over the real domain in `x`.
pub fn single(before: Expr, after: Expr, obligation: Obligation) -> Option<VerifyFailure> {
    let domain = Domain::real();
    check(
        &before.clone(),
        &["x"],
        &domain,
        None,
        before,
        after,
        obligation,
    )
}

/// Checks a step over the real domain with an explicit problem and variables.
pub fn real(
    problem: &Expr,
    vars: &[&str],
    before: Expr,
    after: Expr,
    obligation: Obligation,
) -> Option<VerifyFailure> {
    check(
        problem,
        vars,
        &Domain::real(),
        None,
        before,
        after,
        obligation,
    )
}
