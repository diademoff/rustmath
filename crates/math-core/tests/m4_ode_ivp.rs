//! M4-10 end-to-end ODE coverage through `solve` and `verify`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, FuncKind, MathConst, OdeForm, OdeSolution, Opts, RelOp,
    Solution, SymbolId, Unsupported,
};
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
fn sid(name: &str) -> SymbolId {
    SymbolId::new(name)
}
fn x() -> Expr {
    sym("x")
}
fn y() -> Expr {
    sym("y")
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
fn e() -> Expr {
    Expr::constant(MathConst::E)
}
fn exp(arg: Expr) -> Expr {
    pow(e(), arg)
}
fn sin(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![arg])
}
fn dx(order: u8) -> Expr {
    Expr::deriv(y(), Some(sid("x")), order)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn ic(order: u8, point: i64, value: Expr) -> Expr {
    eq(Expr::func_call(sid("y"), order, vec![i(point)]), value)
}
fn system(items: Vec<Expr>) -> Expr {
    Expr::system(items)
}

fn solve_ok(problem: &Expr) -> Solution {
    let solution = solve(problem, &Opts::new()).unwrap();
    assert!(
        verify(&solution).passed(),
        "verification failed for {problem}"
    );
    assert_eq!(solution.confidence, Confidence::Proved);
    solution
}
fn ode(solution: &Solution) -> &OdeSolution {
    match &solution.answer {
        Answer::Ode(value) => value,
        other => panic!("expected ODE answer, got {other:?}"),
    }
}
fn assert_ode(problem: &Expr, form: OdeForm, completeness: Completeness) -> OdeSolution {
    let solution = solve_ok(problem);
    let value = ode(&solution).clone();
    assert_eq!(value.form, form);
    assert_eq!(value.completeness, completeness);
    value
}
#[test]
fn ivp_first_flagship_exponential() {
    let solution = solve_ok(&system(vec![
        eq(add(vec![dx(1), mul(vec![i(2), y()])]), exp(x())),
        ic(0, 0, i(1)),
    ]));
    let value = ode(&solution);
    assert_eq!(value.form, OdeForm::Particular);
    assert!(value.constants.is_empty());
}
#[test]
fn ivp_first_homogeneous() {
    let value = assert_ode(
        &system(vec![eq(dx(1), y()), ic(0, 0, i(2))]),
        OdeForm::Particular,
        Completeness::SoundOnly,
    );
    assert_eq!(value.constants.len(), 0);
}
#[test]
fn ivp_first_linear_polynomial() {
    assert_ode(
        &system(vec![eq(add(vec![dx(1), y()]), x()), ic(0, 1, i(0))]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}
#[test]
fn ivp_first_variable() {
    assert_ode(
        &system(vec![
            eq(add(vec![dx(1), mul(vec![i(2), x(), y()])]), x()),
            ic(0, 1, i(1)),
        ]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}
#[test]
fn ivp_first_singular_family() {
    let value = assert_ode(
        &system(vec![eq(dx(1), pow(y(), i(2))), ic(0, 0, i(1))]),
        OdeForm::Particular,
        Completeness::SoundOnly,
    );
    assert_eq!(value.singular_solutions, vec![i(0)]);
}
#[test]
fn ivp_second_distinct_roots() {
    assert_ode(
        &system(vec![
            eq(add(vec![dx(2), neg(y())]), i(0)),
            ic(0, 0, i(1)),
            ic(1, 0, i(0)),
        ]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}
#[test]
fn ivp_second_cosine() {
    assert_ode(
        &system(vec![
            eq(add(vec![dx(2), y()]), i(0)),
            ic(0, 0, i(1)),
            ic(1, 0, i(0)),
        ]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}
#[test]
fn ivp_second_double_root() {
    assert_ode(
        &system(vec![
            eq(add(vec![dx(2), mul(vec![i(2), dx(1)]), y()]), i(0)),
            ic(0, 0, i(1)),
            ic(1, 0, i(0)),
        ]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}
#[test]
fn ivp_second_polynomial_forcing() {
    assert_ode(
        &system(vec![
            eq(add(vec![dx(2), y()]), x()),
            ic(0, 0, i(0)),
            ic(1, 0, i(0)),
        ]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}
#[test]
fn ivp_implicit_solution_is_rejected() {
    let problem = system(vec![
        eq(dx(1), mul(vec![x(), pow(y(), i(-1))])),
        ic(0, 0, i(1)),
    ]);
    let error = solve(&problem, &Opts::new()).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("ode_implicit_ivp"));
}

#[test]
fn ivp_second_resonant_sine() {
    assert_ode(
        &system(vec![
            eq(add(vec![dx(2), y()]), sin(x())),
            ic(0, 0, i(0)),
            ic(1, 0, i(0)),
        ]),
        OdeForm::Particular,
        Completeness::Complete,
    );
}

#[test]
fn ivp_first_singular_equilibrium_clears_excluded_value() {
    let value = assert_ode(
        &system(vec![eq(dx(1), neg(y())), ic(0, 0, i(0))]),
        OdeForm::Particular,
        Completeness::SoundOnly,
    );
    assert_eq!(value.relation, eq(y(), i(0)));
    assert!(
        value.excluded_values.is_empty(),
        "equilibrium y = 0 selected by IVP must not remain in excluded_values: {:?}",
        value.excluded_values
    );
}
