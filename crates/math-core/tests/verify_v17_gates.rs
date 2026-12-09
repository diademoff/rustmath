//! Compositional M4 gate tests: OdeStep, SumStep, hardened OdeCheck, and the
//! cross-step singular-solution audit.

use math_core::ast::{
    Answer, Completeness, Confidence, Constraint, Domain, Expr, FuncKind, MathConst, MethodId,
    Obligation, OdeForm, OdeStepKind, RelOp, Solution, SymbolId, VerifyFailure,
};
use math_core::verify::fixtures::{ode_answer, solution, step};
use math_core::verify::{VerificationContext, verify, verify_step};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn s(name: &str) -> Expr {
    Expr::sym(name)
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pw(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
fn neg(expr: Expr) -> Expr {
    mul(vec![i(-1), expr])
}
fn div(num: Expr, den: Expr) -> Expr {
    mul(vec![num, pw(den, i(-1))])
}
fn e() -> Expr {
    Expr::constant(MathConst::E)
}
fn fun(kind: FuncKind, arg: Expr) -> Expr {
    Expr::func(kind, vec![arg])
}
fn y() -> Expr {
    s("y")
}
fn x() -> Expr {
    s("x")
}
fn dep() -> SymbolId {
    SymbolId::new("y")
}
fn ind() -> SymbolId {
    SymbolId::new("x")
}
fn dy(order: u8) -> Expr {
    Expr::deriv(y(), Some(ind()), order)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn ode(kind: OdeStepKind) -> Obligation {
    Obligation::OdeStep {
        dependent: dep(),
        independent: ind(),
        kind,
    }
}
fn g(before: Expr, after: Expr, kind: OdeStepKind) -> Option<VerifyFailure> {
    gd(before, after, kind, &Domain::real())
}
fn gd(before: Expr, after: Expr, kind: OdeStepKind, domain: &Domain) -> Option<VerifyFailure> {
    let candidate = step("v17", before.clone(), after, ode(kind));
    let ctx = VerificationContext::new(&before, None, &[], domain, None);
    verify_step(&ctx, &candidate, 0).failure
}
fn ga(
    problem: &Expr,
    after: Expr,
    obligation: Obligation,
    answer: &Answer,
) -> Option<VerifyFailure> {
    let candidate = step("v17", problem.clone(), after, obligation);
    let domain = Domain::real();
    let ctx = VerificationContext::new(problem, None, &[], &domain, Some(answer));
    verify_step(&ctx, &candidate, 0).failure
}
fn nonzero_y() -> Domain {
    let mut domain = Domain::real();
    domain.insert(Constraint::non_zero(y()));
    domain
}
fn reject(result: Option<VerifyFailure>) {
    assert_eq!(Some(VerifyFailure::OdeMismatch), result);
}

#[test]
fn algebraic_and_ivp() {
    let before = eq(dy(1), y());
    let scaled = eq(mul(vec![i(2), dy(1)]), mul(vec![i(2), y()]));
    let kind = OdeStepKind::Algebraic { scale: Some(i(2)) };
    assert_eq!(None, g(before.clone(), scaled, kind.clone()));
    reject(g(
        before.clone(),
        eq(mul(vec![i(3), dy(1)]), mul(vec![i(3), y()])),
        kind.clone(),
    ));
    assert_eq!(
        Some(VerifyFailure::NoOpTransform),
        g(
            before.clone(),
            before.clone(),
            OdeStepKind::Algebraic { scale: Some(i(0)) },
        )
    );
    let ic = eq(Expr::func_call(dep(), 0, vec![i(0)]), i(1));
    let system = Expr::system(vec![before, ic.clone()]);
    let kept = Expr::system(vec![eq(mul(vec![i(2), dy(1)]), mul(vec![i(2), y()])), ic]);
    assert_eq!(None, g(system.clone(), kept, kind));
    let changed = eq(Expr::func_call(dep(), 0, vec![i(0)]), i(2));
    let forged = Expr::system(vec![
        eq(mul(vec![i(2), dy(1)]), mul(vec![i(2), y()])),
        changed,
    ]);
    reject(g(
        system,
        forged,
        OdeStepKind::Algebraic { scale: Some(i(2)) },
    ));
}

#[test]
fn integrating_factor() {
    let before = eq(add(vec![dy(1), y()]), i(0));
    let good = eq(
        Expr::deriv(mul(vec![pw(e(), x()), y()]), Some(ind()), 1),
        i(0),
    );
    let mu = pw(e(), x());
    assert_eq!(
        None,
        g(
            before.clone(),
            good,
            OdeStepKind::IntegratingFactor { mu: mu.clone() }
        )
    );
    let forged = eq(
        Expr::deriv(
            mul(vec![pw(e(), mul(vec![i(2), x()])), y()]),
            Some(ind()),
            1,
        ),
        i(0),
    );
    reject(g(before, forged, OdeStepKind::IntegratingFactor { mu }));
}

#[test]
fn separation_requires_guard() {
    let before = eq(dy(1), mul(vec![x(), y()]));
    let after = eq(div(dy(1), y()), x());
    let kind = OdeStepKind::Separate { divisor: y() };
    reject(g(before.clone(), after.clone(), kind.clone()));
    assert_eq!(None, gd(before.clone(), after, kind, &nonzero_y()));
    reject(g(
        before,
        eq(i(1), x()),
        OdeStepKind::Separate { divisor: i(0) },
    ));
}

#[test]
fn integrate_both_sides() {
    let before = eq(dy(1), x());
    let good = eq(y(), mul(vec![div(i(1), i(2)), pw(x(), i(2))]));
    assert_eq!(
        None,
        g(before.clone(), good, OdeStepKind::IntegrateBothSides)
    );
    reject(g(
        before,
        eq(y(), mul(vec![div(i(1), i(3)), pw(x(), i(3))])),
        OdeStepKind::IntegrateBothSides,
    ));
    let formal = eq(
        Expr::integral(y(), Some(dep()), None),
        Expr::integral(x(), Some(ind()), None),
    );
    let swapped = eq(
        Expr::integral(x(), Some(ind()), None),
        Expr::integral(y(), Some(dep()), None),
    );
    let integrated = eq(
        mul(vec![div(i(1), i(2)), pw(y(), i(2))]),
        mul(vec![div(i(1), i(2)), pw(x(), i(2))]),
    );
    let wrong_sign = eq(
        mul(vec![div(i(1), i(2)), pw(y(), i(2))]),
        neg(mul(vec![div(i(1), i(2)), pw(x(), i(2))])),
    );
    assert_eq!(
        None,
        g(
            formal.clone(),
            integrated.clone(),
            OdeStepKind::IntegrateBothSides
        )
    );
    assert_eq!(
        None,
        g(swapped, integrated, OdeStepKind::IntegrateBothSides)
    );
    reject(g(formal, wrong_sign, OdeStepKind::IntegrateBothSides));
    reject(g(
        eq(
            Expr::integral(i(0), Some(dep()), None),
            Expr::integral(i(0), Some(ind()), None),
        ),
        eq(i(0), i(0)),
        OdeStepKind::IntegrateBothSides,
    ));
}

#[test]
fn exp_lift_rejects_forged_exponent() {
    let before = eq(fun(FuncKind::Ln, y()), add(vec![x(), s("C")]));
    let good = eq(y(), mul(vec![s("C"), pw(e(), x())]));
    assert_eq!(None, g(before.clone(), good, OdeStepKind::ExpLift));
    let forged = eq(y(), mul(vec![s("C"), pw(e(), mul(vec![i(2), x()]))]));
    reject(g(before, forged, OdeStepKind::ExpLift));
}

fn homogeneous() -> Expr {
    eq(add(vec![dy(2), neg(y())]), i(0))
}
fn y_h() -> Expr {
    add(vec![
        mul(vec![s("C1"), pw(e(), x())]),
        mul(vec![s("C2"), pw(e(), neg(x()))]),
    ])
}

#[test]
fn characteristic_polynomial() {
    let before = homogeneous();
    assert_eq!(
        None,
        g(
            before.clone(),
            eq(y(), y_h()),
            OdeStepKind::CharPolyHomogeneous { y_h: y_h() }
        )
    );
    let dependent = add(vec![
        mul(vec![s("C1"), pw(e(), x())]),
        mul(vec![s("C2"), pw(e(), x())]),
    ]);
    reject(g(
        before.clone(),
        eq(y(), dependent.clone()),
        OdeStepKind::CharPolyHomogeneous { y_h: dependent },
    ));
    let wrong = add(vec![
        mul(vec![s("C1"), fun(FuncKind::Cos, x())]),
        mul(vec![s("C2"), fun(FuncKind::Sin, x())]),
    ]);
    reject(g(
        before,
        eq(y(), wrong.clone()),
        OdeStepKind::CharPolyHomogeneous { y_h: wrong },
    ));
}

#[test]
fn superposition_requires_matching_particular() {
    let before = eq(add(vec![dy(2), neg(y())]), x());
    let particular = neg(x());
    assert_eq!(
        None,
        g(
            before.clone(),
            eq(y(), add(vec![y_h(), particular.clone()])),
            OdeStepKind::Superposition {
                y_h: y_h(),
                y_p: particular
            },
        )
    );
    let forged = pw(x(), i(2));
    reject(g(
        before,
        eq(y(), add(vec![y_h(), forged.clone()])),
        OdeStepKind::Superposition {
            y_h: y_h(),
            y_p: forged,
        },
    ));
}

fn explicit_answer(relation: Expr) -> Answer {
    ode_answer(
        "y",
        "x",
        OdeForm::Explicit,
        relation,
        vec!["C"],
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    )
}

#[test]
fn ode_check_binds_after_to_relation() {
    let problem = eq(dy(1), y());
    let answer = explicit_answer(eq(y(), pw(e(), x())));
    let form = || Obligation::OdeCheck {
        form: OdeForm::Explicit,
    };
    assert_eq!(None, ga(&problem, eq(y(), pw(e(), x())), form(), &answer));
    reject(ga(
        &problem,
        eq(y(), pw(e(), mul(vec![i(2), x()]))),
        form(),
        &answer,
    ));
}

fn separate_solution(singular: Vec<Expr>) -> Solution {
    let problem = eq(dy(1), y());
    let mut candidate = step(
        "v17",
        problem.clone(),
        eq(div(dy(1), y()), i(1)),
        ode(OdeStepKind::Separate { divisor: y() }),
    );
    candidate.confidence = Confidence::Proved;
    let answer = ode_answer(
        "y",
        "x",
        OdeForm::Implicit,
        mul(vec![y(), pw(e(), neg(x()))]),
        vec!["C"],
        singular,
        Vec::new(),
        Completeness::SoundOnly,
    );
    solution(
        problem,
        MethodId::OdeFirstOrder,
        vec![candidate],
        answer,
        Vec::new(),
        nonzero_y(),
    )
}

#[test]
fn cross_step_singular_solution_audit() {
    let missing = verify(&separate_solution(Vec::new()));
    assert!(
        missing
            .cross_step_failures
            .contains(&VerifyFailure::OdeMismatch)
    );
    let complete = verify(&separate_solution(vec![i(0)]));
    assert!(
        !complete
            .cross_step_failures
            .contains(&VerifyFailure::OdeMismatch)
    );
}

#[path = "verify_v17_gates/global.rs"]
mod global;
