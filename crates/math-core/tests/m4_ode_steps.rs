//! Multi-step ODE trace depth, per-class rules, and verified sub-proofs.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Completeness, Confidence, Expr, FuncKind, MathConst, Obligation, OdeForm, OdeStepKind,
    RelOp, Solution, Step, StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn x() -> Expr {
    Expr::sym("x")
}
fn y() -> Expr {
    Expr::sym("y")
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn e() -> Expr {
    Expr::constant(MathConst::E)
}
fn exp(arg: Expr) -> Expr {
    Expr::pow(e(), arg)
}
fn sin(arg: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![arg])
}
fn dx(order: u8) -> Expr {
    Expr::deriv(y(), Some(SymbolId::new("x")), order)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn ic(order: u8, value: Expr) -> Expr {
    eq(
        Expr::func_call(SymbolId::new("y"), order, vec![i(0)]),
        value,
    )
}

fn solved(problem: &Expr) -> Solution {
    let solution = solve(problem, &math_core::ast::Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "verification failed: {problem}");
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(
        solution
            .steps
            .iter()
            .all(|step| !(step.kind == StepKind::Transform && step.before == step.after)),
        "no-op transform step in {problem}"
    );
    solution
}

fn expect_rule(solution: &Solution, rule: &str) {
    assert!(
        solution.steps.iter().any(|step| step.rule.as_str() == rule),
        "missing rule {rule} in {:?}",
        solution
            .steps
            .iter()
            .map(|step| step.rule.as_str())
            .collect::<Vec<_>>()
    );
}

fn find_step(solution: &Solution, predicate: impl Fn(&OdeStepKind) -> bool) -> Option<&Step> {
    solution.steps.iter().find(|step| match &step.obligation {
        Obligation::OdeStep { kind, .. } => predicate(kind),
        _ => false,
    })
}

fn subproof(step: &Step) -> Option<&SubProof> {
    match &step.detail {
        Some(StepDetail::SubProof(proof)) => Some(proof),
        _ => None,
    }
}

fn assert_check(solution: &Solution, form: OdeForm) {
    let last = solution.steps.last().expect("steps");
    assert_eq!(last.obligation, Obligation::OdeCheck { form });
}

#[test]
fn separable_trace_is_multi_step() {
    let solution = solved(&eq(dx(1), mul(vec![i(3), y()])));
    assert!(solution.steps.len() >= 3);
    expect_rule(&solution, "ode_first_separable");
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::Separate { .. }
        ))
        .is_some()
    );
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::IntegrateBothSides
        ))
        .is_some()
    );
    assert!(find_step(&solution, |kind| matches!(kind, OdeStepKind::ExpLift)).is_some());
    assert_check(&solution, OdeForm::Explicit);
}

#[test]
fn linear_trace_uses_integrating_factor() {
    let solution = solved(&eq(add(vec![dx(1), mul(vec![i(2), y()])]), i(6)));
    assert!(solution.steps.len() >= 3);
    expect_rule(&solution, "ode_first_linear");
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::IntegratingFactor { .. }
        ))
        .is_some()
    );
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::IntegrateBothSides
        ))
        .is_some()
    );
    assert_check(&solution, OdeForm::Explicit);
}

#[test]
fn exact_trace_is_multi_step() {
    let problem = eq(
        add(vec![
            mul(vec![i(2), x(), y()]),
            mul(vec![Expr::pow(x(), i(2)), dx(1)]),
        ]),
        i(0),
    );
    let solution = solved(&problem);
    assert!(solution.steps.len() >= 2);
    expect_rule(&solution, "ode_first_exact");
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::IntegrateBothSides
        ))
        .is_some()
    );
    assert_check(&solution, OdeForm::Implicit);
}

#[test]
fn homogeneous_trace_is_multi_step() {
    let slope = add(vec![
        mul(vec![y(), Expr::pow(x(), i(-1))]),
        mul(vec![x(), Expr::pow(y(), i(-1))]),
    ]);
    let solution = solved(&eq(dx(1), slope));
    assert!(solution.steps.len() >= 3);
    expect_rule(&solution, "ode_first_homogeneous");
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::Algebraic { .. }
        ))
        .is_some()
    );
    assert_check(&solution, OdeForm::Implicit);
}

#[test]
fn bernoulli_trace_is_multi_step() {
    let problem = eq(add(vec![dx(1), y()]), mul(vec![x(), Expr::pow(y(), i(2))]));
    let solution = solved(&problem);
    assert!(solution.steps.len() >= 3);
    expect_rule(&solution, "ode_first_bernoulli");
    assert!(
        find_step(&solution, |kind| matches!(
            kind,
            OdeStepKind::Algebraic { .. }
        ))
        .is_some()
    );
    assert_check(&solution, OdeForm::Explicit);
}

#[test]
fn first_ivp_has_ivp_subproof() {
    let problem = Expr::system(vec![
        eq(add(vec![dx(1), mul(vec![i(2), y()])]), i(6)),
        ic(0, i(1)),
    ]);
    let solution = solved(&problem);
    let last = solution.steps.last().expect("steps");
    assert!(matches!(
        solution.steps[solution.steps.len() - 2].after,
        Expr::System(_)
    ));
    assert!(matches!(last.before, Expr::System(_)));
    assert_eq!(
        last.obligation,
        Obligation::OdeCheck {
            form: OdeForm::Particular
        }
    );
    assert_eq!(last.rule.as_str(), "ode_apply_ivp");
    let proof = subproof(last).expect("ivp subproof");
    assert_eq!(proof.role, SubProofRole::OdeIvp);
    let Answer::Ode(value) = &solution.answer else {
        panic!("expected ODE answer");
    };
    assert_eq!(value.form, OdeForm::Particular);
    assert_eq!(value.completeness, Completeness::Complete);
    assert!(solution.steps.len() >= 3);
}

#[test]
fn second_homogeneous_distinct_roots_has_charpoly() {
    let solution = solved(&eq(add(vec![dx(2), mul(vec![i(-1), y()])]), i(0)));
    assert!(solution.steps.len() >= 2);
    expect_rule(&solution, "ode_second_const_coeff");
    let first = find_step(&solution, |kind| {
        matches!(kind, OdeStepKind::CharPolyHomogeneous { .. })
    })
    .expect("charpoly step");
    assert_eq!(
        subproof(first).expect("charpoly proof").role,
        SubProofRole::OdeCharPoly
    );
    assert_check(&solution, OdeForm::Explicit);
}

#[test]
fn second_homogeneous_repeated_and_complex_have_charpoly() {
    for problem in [
        eq(add(vec![dx(2), mul(vec![i(2), dx(1)]), y()]), i(0)),
        eq(add(vec![dx(2), y()]), i(0)),
    ] {
        let solution = solved(&problem);
        let first = find_step(&solution, |kind| {
            matches!(kind, OdeStepKind::CharPolyHomogeneous { .. })
        })
        .expect("charpoly step");
        assert_eq!(
            subproof(first).expect("charpoly proof").role,
            SubProofRole::OdeCharPoly
        );
        assert_check(&solution, OdeForm::Explicit);
    }
}

#[test]
fn second_ivp_has_ivp_subproof() {
    let problem = Expr::system(vec![
        eq(add(vec![dx(2), y()]), i(0)),
        ic(0, i(1)),
        ic(1, i(0)),
    ]);
    let solution = solved(&problem);
    let last = solution.steps.last().expect("steps");
    assert_eq!(
        last.obligation,
        Obligation::OdeCheck {
            form: OdeForm::Particular
        }
    );
    assert_eq!(
        subproof(last).expect("ivp proof").role,
        SubProofRole::OdeIvp
    );
}

#[test]
fn second_forced_uses_superposition() {
    for forcing in [Expr::pow(x(), i(2)), exp(x()), sin(x())] {
        let solution = solved(&eq(add(vec![dx(2), mul(vec![i(-1), y()])]), forcing));
        let step = find_step(&solution, |kind| {
            matches!(kind, OdeStepKind::Superposition { .. })
        })
        .expect("superposition step");
        let char_proof = subproof(step).expect("charpoly proof");
        assert_eq!(char_proof.role, SubProofRole::OdeCharPoly);
        assert!(char_proof.steps.len() >= 2);
        assert_check(&solution, OdeForm::Explicit);
    }
}

#[test]
fn second_ivp_handles_uncanonicalized_negative_slope() {
    let input = "system({=({nderivation_diff({x},{2},{y})+3*derivation_diff({x},{y})-10*y},{0})},{=({function({y},{0})},{4})},{=({eval_expr({y},{1},{0})},{-2})})";
    let node = math_core::parse_protocol(input).expect("parse ivp");
    let problem = math_core::to_expr(&node).expect("convert ivp");
    let solution = solved(&problem);
    assert_check(&solution, OdeForm::Particular);
}
