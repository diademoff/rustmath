//! Compositional finite-sum (`SumStep`) gates: direct expansion, Faulhaber,
//! linearity, geometric closed forms, telescoping, and forged forms.

use math_core::ast::{Domain, Expr, Obligation, SymbolId, VerifyFailure};
use math_core::verify::fixtures::step;
use math_core::verify::{VerificationContext, verify_step};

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
fn n() -> Expr {
    s("n")
}
fn k() -> Expr {
    s("k")
}
fn sigma(body: Expr, lower: Expr, upper: Expr) -> Expr {
    Expr::sum(body, SymbolId::new("k"), lower, upper)
}
fn sm(before: Expr, after: Expr) -> Option<VerifyFailure> {
    let candidate = step("v17", before.clone(), after, Obligation::SumStep);
    let domain = Domain::real();
    let ctx = VerificationContext::new(&before, None, &[], &domain, None);
    verify_step(&ctx, &candidate, 0).failure
}
fn reject(result: Option<VerifyFailure>) {
    assert_eq!(Some(VerifyFailure::SeriesMismatch), result);
}

#[test]
fn sums_direct_and_symbolic() {
    let direct = sigma(add(vec![k(), pw(k(), i(2))]), i(1), i(4));
    assert_eq!(None, sm(direct.clone(), i(40)));
    reject(sm(direct, i(41)));
    let square = sigma(pw(k(), i(2)), i(1), n());
    let closed = div(
        mul(vec![
            n(),
            add(vec![n(), i(1)]),
            add(vec![mul(vec![i(2), n()]), i(1)]),
        ]),
        i(6),
    );
    assert_eq!(None, sm(square.clone(), closed.clone()));
    reject(sm(square, pw(n(), i(2))));
    let linear = sigma(add(vec![k(), pw(k(), i(2))]), i(1), n());
    let total = add(vec![
        div(mul(vec![n(), add(vec![n(), i(1)])]), i(2)),
        closed,
    ]);
    assert_eq!(None, sm(linear, total));
}

#[test]
fn sums_geometric_and_telescoping() {
    let geometric = sigma(pw(i(2), k()), i(0), n());
    assert_eq!(
        None,
        sm(geometric, add(vec![pw(i(2), add(vec![n(), i(1)])), i(-1)]))
    );
    let telescoping = sigma(div(i(1), mul(vec![k(), add(vec![k(), i(1)])])), i(1), n());
    assert_eq!(
        None,
        sm(
            telescoping,
            add(vec![i(1), neg(div(i(1), add(vec![n(), i(1)])))])
        )
    );
}

#[test]
fn sums_preserve_outer_context_and_support_linearity_split() {
    let base = sigma(k(), i(1), n());
    let closed = div(mul(vec![n(), add(vec![n(), i(1)])]), i(2));
    // Forged drop of outer addend/factor MUST be rejected.
    reject(sm(add(vec![i(999), base.clone()]), closed.clone()));
    reject(sm(mul(vec![i(5), base.clone()]), closed.clone()));
    // Genuine symbolic linearity split & partial evaluation MUST pass.
    let split_before = sigma(add(vec![mul(vec![i(3), k()]), i(2)]), i(1), n());
    let split_after = add(vec![mul(vec![i(3), base]), sigma(i(2), i(1), n())]);
    assert_eq!(None, sm(split_before, split_after.clone()));
    assert_eq!(
        None,
        sm(
            split_after,
            add(vec![mul(vec![i(3), closed]), mul(vec![i(2), n()])])
        )
    );
}

#[test]
fn ode_soundness_if_and_integrate_both_sides() {
    use math_core::ast::{MathConst, OdeStepKind, RelOp};

    let x = SymbolId::new("x");
    let y = SymbolId::new("y");
    let dy = Expr::deriv(Expr::Symbol(y.clone()), Some(x.clone()), 1);
    let e = Expr::constant(MathConst::E);
    let mu = pw(e, mul(vec![i(2), s("x")]));
    let lin_before = Expr::rel(
        RelOp::Eq,
        add(vec![dy.clone(), mul(vec![i(2), s("y")])]),
        i(6),
    );
    let lin_scaled = Expr::rel(
        RelOp::Eq,
        add(vec![
            mul(vec![mu.clone(), dy]),
            mul(vec![i(2), mu.clone(), s("y")]),
        ]),
        mul(vec![i(6), mu.clone()]),
    );
    let if_step = step(
        "if",
        lin_before.clone(),
        lin_scaled,
        Obligation::OdeStep {
            dependent: y.clone(),
            independent: x.clone(),
            kind: OdeStepKind::IntegratingFactor { mu: mu.clone() },
        },
    );
    let dom = Domain::real();
    let ctx = VerificationContext::new(&lin_before, None, &[], &dom, None);
    assert_eq!(None, verify_step(&ctx, &if_step, 0).failure);

    let prod_lhs = Expr::deriv(mul(vec![mu.clone(), s("y")]), Some(x.clone()), 1);
    let prod_eq = Expr::rel(RelOp::Eq, prod_lhs, mul(vec![i(6), mu.clone()]));
    let int_after = Expr::rel(
        RelOp::Eq,
        mul(vec![mu.clone(), s("y")]),
        add(vec![mul(vec![i(3), mu]), s("C1")]),
    );
    let ibs = step(
        "ibs",
        prod_eq.clone(),
        int_after,
        Obligation::OdeStep {
            dependent: y,
            independent: x,
            kind: OdeStepKind::IntegrateBothSides,
        },
    );
    let ctx2 = VerificationContext::new(&prod_eq, None, &[], &dom, None);
    assert_eq!(None, verify_step(&ctx2, &ibs, 0).failure);
}

#[test]
fn ode_soundness_exp_lift() {
    use math_core::ast::{MathConst, OdeStepKind, RelOp};

    let e = Expr::constant(MathConst::E);
    let check = |before: Expr, after: Expr| {
        let dom = Domain::real();
        let ob = Obligation::OdeStep {
            dependent: SymbolId::new("y"),
            independent: SymbolId::new("x"),
            kind: OdeStepKind::ExpLift,
        };
        let ctx = VerificationContext::new(&before, None, &[], &dom, None);
        verify_step(&ctx, &step("l", before.clone(), after, ob), 0).failure
    };
    let no_c = Expr::rel(RelOp::Eq, Expr::ln(s("y")), mul(vec![i(3), s("x")]));
    let lifted = Expr::rel(
        RelOp::Eq,
        s("y"),
        mul(vec![s("C1"), pw(e.clone(), mul(vec![i(3), s("x")]))]),
    );
    assert_eq!(Some(VerifyFailure::OdeMismatch), check(no_c, lifted));
    let triv_ln = Expr::rel(RelOp::Eq, Expr::ln(s("y")), Expr::ln(s("y")));
    assert_eq!(
        Some(VerifyFailure::OdeMismatch),
        check(
            triv_ln,
            Expr::rel(RelOp::Eq, s("y"), mul(vec![s("C1"), s("y")]))
        )
    );
    let inner = add(vec![mul(vec![i(2), s("y")]), i(1)]);
    let scaled_ln = Expr::rel(
        RelOp::Eq,
        mul(vec![Expr::rat(1, 2), Expr::ln(inner.clone())]),
        add(vec![s("x"), s("C1")]),
    );
    let good = Expr::rel(
        RelOp::Eq,
        inner.clone(),
        mul(vec![s("C1"), pw(e.clone(), mul(vec![i(2), s("x")]))]),
    );
    let bad = Expr::rel(
        RelOp::Eq,
        inner,
        mul(vec![s("C1"), pw(e, mul(vec![i(3), s("x")]))]),
    );
    assert_eq!(None, check(scaled_ln.clone(), good));
    assert_eq!(Some(VerifyFailure::OdeMismatch), check(scaled_ln, bad));
}

#[test]
fn ode_soundness_singular_roots() {
    use math_core::ast::{Completeness, Constraint, MethodId, OdeForm, OdeStepKind, RelOp};
    use math_core::verify::fixtures::{ode_answer, solution};
    use math_core::verify::verify;

    let x = SymbolId::new("x");
    let y = SymbolId::new("y");
    let divisor = add(vec![pw(s("y"), i(2)), mul(vec![i(-2), s("y")])]);
    let dy = Expr::deriv(Expr::Symbol(y.clone()), Some(x.clone()), 1);
    let eq = Expr::rel(RelOp::Eq, dy.clone(), divisor.clone());
    let sep = step(
        "sep",
        eq.clone(),
        Expr::rel(RelOp::Eq, mul(vec![pw(divisor.clone(), i(-1)), dy]), i(1)),
        Obligation::OdeStep {
            dependent: y,
            independent: x,
            kind: OdeStepKind::Separate {
                divisor: divisor.clone(),
            },
        },
    );
    let ans = ode_answer(
        "y",
        "x",
        OdeForm::Implicit,
        eq.clone(),
        vec!["C1"],
        vec![i(0)],
        vec![i(0)],
        Completeness::SoundOnly,
    );
    let mut dom_nz = Domain::real();
    dom_nz.constraints.insert(Constraint::NonZero(divisor));
    let sol = solution(eq, MethodId::OdeFirstOrder, vec![sep], ans, vec![], dom_nz);
    assert!(
        verify(&sol)
            .cross_step_failures
            .contains(&VerifyFailure::OdeMismatch)
    );
}
