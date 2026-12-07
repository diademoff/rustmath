//! Adversarial coverage for M2 verification part 1.
#![allow(
    dead_code,
    unused_imports,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::too_many_lines
)]

pub use math_core::ast::{
    Answer, BaseSet, Bound, Constraint, Domain, Expr, FuncKind, InjectiveKind, Interval, MethodId,
    Obligation, RelOp, Root, VerifyFailure,
};
pub use math_core::num::{Int, Rat};
pub use math_core::poly::UniPoly;
pub use math_core::verify::fixtures;
pub use math_core::verify::{VerificationContext, verify, verify_step};

pub fn i(value: i64) -> Expr {
    Expr::int(value)
}
pub fn x() -> Expr {
    Expr::sym("x")
}
pub fn s(name: &str) -> Expr {
    Expr::sym(name)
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
pub fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
pub fn lt(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Lt, left, right)
}
pub fn le(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Le, left, right)
}
pub fn gt(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Gt, left, right)
}
pub fn ge(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Ge, left, right)
}
pub fn neq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Neq, left, right)
}
pub fn sqrt(radicand: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![radicand])
}
pub fn root(degree: i64, radicand: Expr) -> Expr {
    Expr::root(i(degree), radicand)
}
pub fn abs(inner: Expr) -> Expr {
    Expr::func(FuncKind::Abs, vec![inner])
}
pub fn ln(inner: Expr) -> Expr {
    Expr::ln(inner)
}
pub fn log(inner: Expr, base: Expr) -> Expr {
    Expr::log(inner, base)
}
pub fn r(expr: Expr, multiplicity: u8) -> Root {
    fixtures::root(expr, multiplicity)
}
pub fn d0() -> Domain {
    Domain::real()
}
pub fn d_with(constraints: Vec<Constraint>) -> Domain {
    let mut domain = Domain::real();
    for constraint in constraints {
        domain.insert(constraint);
    }
    domain
}
pub fn positive(expr: Expr) -> Constraint {
    Constraint::positive(expr)
}
pub fn non_negative(expr: Expr) -> Constraint {
    Constraint::non_negative(expr)
}
pub fn non_zero(expr: Expr) -> Constraint {
    Constraint::non_zero(expr)
}
pub fn negative(expr: Expr) -> Constraint {
    Constraint::negative(expr)
}

pub fn interval(lower: Bound, upper: Bound) -> Interval {
    Interval::new(lower, upper).unwrap()
}
pub fn closed(value: Expr) -> Bound {
    Bound::closed(value)
}
pub fn open(value: Expr) -> Bound {
    Bound::open(value)
}
pub fn answer_set(roots: Vec<Root>) -> Answer {
    fixtures::root_set(roots)
}
pub fn no_solution() -> Answer {
    fixtures::no_solution(BaseSet::Real)
}

pub fn check(
    problem: &Expr,
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) -> Option<VerifyFailure> {
    let step = fixtures::step("test", before, after, obligation);
    let target = problem.free_symbols().into_iter().next();
    let target_vars = target.iter().cloned().collect::<Vec<_>>();
    let context = VerificationContext::new(problem, target.as_ref(), &target_vars, domain, answer);
    verify_step(&context, &step, 0).failure
}

pub fn pass(
    problem: &Expr,
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) {
    assert_eq!(
        check(problem, domain, answer, before, after, obligation),
        None
    );
}

pub fn fail(
    problem: &Expr,
    domain: &Domain,
    answer: Option<&Answer>,
    before: Expr,
    after: Expr,
    obligation: Obligation,
) -> VerifyFailure {
    check(problem, domain, answer, before, after, obligation)
        .expect("expected a verification failure")
}

pub fn identity_step(expr: Expr, domain: &Domain) -> Option<VerifyFailure> {
    let step = fixtures::conclusion("test", expr.clone(), expr.clone(), Obligation::EqAddSub);
    let target = expr.free_symbols().into_iter().next();
    let target_vars = target.iter().cloned().collect::<Vec<_>>();
    let context = VerificationContext::new(&expr, target.as_ref(), &target_vars, domain, None);
    verify_step(&context, &step, 0).failure
}

pub fn poly(coefficients: &[i64]) -> UniPoly {
    UniPoly::from_coeffs(
        coefficients
            .iter()
            .map(|value| Rat::from_i64(*value))
            .collect(),
    )
    .unwrap()
}
