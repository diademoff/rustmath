//! Focused coverage for the v1.5 verifier foundations.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Completeness, Constraint, Domain, Endpoint, Expr, MatrixCheckKind, MatrixStepKind,
    Obligation, SignValue, Step, StepDetail, SymbolId, VerifyFailure,
};
use math_core::verify::{VerificationContext, fixtures, verify_step};
use math_core::{parse_protocol, to_expr};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
fn matrix(rows: &[&[i64]]) -> Expr {
    Expr::Matrix(
        rows.iter()
            .map(|row| row.iter().map(|value| i(*value)).collect())
            .collect(),
    )
}
fn run(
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
fn matrix_case(
    kind: MatrixStepKind,
    problem: &Expr,
    vars: &[&str],
    before: Expr,
    after: Expr,
) -> Option<VerifyFailure> {
    let step = fixtures::step("matrix", before, after, Obligation::MatrixStep { kind });
    run(problem, vars, &Domain::real(), None, &step)
}

macro_rules! accepts {
    ($kind:expr, $problem:expr, $vars:expr, $before:expr, $after:expr) => {
        assert_eq!(
            matrix_case($kind, $problem, $vars, $before.clone(), $after),
            None
        )
    };
}
macro_rules! rejects {
    ($kind:expr, $problem:expr, $vars:expr, $before:expr, $after:expr) => {
        assert_eq!(
            matrix_case($kind, $problem, $vars, $before.clone(), $after),
            Some(VerifyFailure::MatrixMismatch)
        )
    };
}

#[test]
fn augment_identity_and_system_are_checked_exactly() {
    let a = matrix(&[&[2, 0], &[0, 3]]);
    let good = matrix(&[&[2, 0, 1, 0], &[0, 3, 0, 1]]);
    let bad = matrix(&[&[2, 0, 1, 0], &[0, 3, 0, 2]]);
    let kind = MatrixStepKind::AugmentIdentity;
    accepts!(kind, &a, &[], a, good);
    rejects!(kind, &a, &[], a, bad);
    let system = expr("{system({=({x+2y},{3})},{=({2x-y},{4})})}");
    let kind = MatrixStepKind::AugmentSystem;
    let good = matrix(&[&[1, 2, 3], &[2, -1, 4]]);
    let bad = matrix(&[&[1, 2, 3], &[2, -1, 5]]);
    accepts!(kind, &system, &["x", "y"], system, good);
    rejects!(kind, &system, &["x", "y"], system, bad);
}

#[test]
fn row_op_and_extract_system_are_checked_exactly() {
    let before = matrix(&[&[1, 2], &[3, 4]]);
    let kind = MatrixStepKind::RowOp;
    let equivalent = matrix(&[&[1, 2], &[0, -2]]);
    accepts!(kind, &before, &[], before, equivalent);
    let different_rank = matrix(&[&[1, 2], &[2, 4]]);
    rejects!(kind, &before, &[], before, different_rank);
    let augmented = matrix(&[&[1, 0, 2], &[0, 1, 3]]);
    let kind = MatrixStepKind::ExtractSystem;
    let good = expr("{system({=({x},{2})},{=({y},{3})})}");
    let bad = expr("{system({=({x},{3})},{=({y},{2})})}");
    accepts!(kind, &augmented, &["x", "y"], augmented, good);
    rejects!(kind, &augmented, &["x", "y"], augmented, bad);
}

#[test]
fn inverse_extraction_and_direct_pair_are_checked() {
    let original = matrix(&[&[2, 1], &[1, 1]]);
    let inverse = matrix(&[&[1, -1], &[-1, 2]]);
    let before = matrix(&[&[1, 0, 1, -1], &[0, 1, -1, 2]]);
    let obligation = Obligation::MatrixCheck {
        kind: MatrixCheckKind::Inverse,
    };
    let extraction = fixtures::step("inverse", before, inverse.clone(), obligation.clone());
    assert_eq!(
        run(&original, &[], &Domain::real(), None, &extraction),
        None
    );
    let direct = fixtures::step(
        "inverse",
        original.clone(),
        inverse.clone(),
        obligation.clone(),
    );
    assert_eq!(run(&original, &[], &Domain::real(), None, &direct), None);
    let forged = fixtures::step(
        "inverse",
        matrix(&[&[1, 0, 1, -1], &[0, 1, -1, 2]]),
        matrix(&[&[1, -1], &[-1, 3]]),
        obligation,
    );
    assert_eq!(
        run(&original, &[], &Domain::real(), None, &forged),
        Some(VerifyFailure::MatrixMismatch)
    );
}

fn sound_answer(roots: Vec<Expr>) -> Answer {
    Answer::RootSet {
        roots: roots
            .into_iter()
            .map(|root| fixtures::root(root, 1))
            .collect(),
        completeness: Completeness::SoundOnly,
    }
}
fn filter_step(problem: &Expr) -> Step {
    fixtures::step(
        "filter",
        problem.clone(),
        problem.clone(),
        Obligation::DomainFilter {
            discarded: Vec::new(),
        },
    )
}
fn filtered(problem: &Expr, domain: &Domain, roots: Vec<Expr>) -> Option<VerifyFailure> {
    let answer = sound_answer(roots);
    run(
        problem,
        &["x"],
        domain,
        Some(&answer),
        &filter_step(problem),
    )
}

#[test]
fn symbolic_domain_and_log_roots_hold() {
    let problem = expr("{x^2=a^2}");
    let a = sym("a");
    let mut domain = Domain::real();
    domain.insert(Constraint::NonZero(a.clone()));
    assert_eq!(filtered(&problem, &domain, vec![a.clone()]), None);
    let mut domain = Domain::real();
    domain.insert(Constraint::NonZero(i(0)));
    assert_eq!(
        filtered(&problem, &domain, vec![a.clone()]),
        Some(VerifyFailure::InvalidRoot(a.clone()))
    );
    let mut domain = Domain::real();
    domain.insert(Constraint::NonNegative(i(4)));
    assert_eq!(filtered(&problem, &domain, vec![a.clone()]), None);
    let mut domain = Domain::real();
    domain.insert(Constraint::NonNegative(i(-1)));
    assert_eq!(
        filtered(&problem, &domain, vec![a]),
        Some(VerifyFailure::InvalidRoot(sym("a")))
    );

    let natural = expr("{ln({10})-ln({7-x})=ln({x})}");
    assert_eq!(filtered(&natural, &Domain::real(), vec![i(2), i(5)]), None);
    assert_eq!(
        filtered(&natural, &Domain::real(), vec![i(3)]),
        Some(VerifyFailure::ExtraneousRootKept(i(3)))
    );
    let base_ten = expr("{log({x},{10})+log({x-1},{10})=log({3x+12},{10})}");
    assert_eq!(filtered(&base_ten, &Domain::real(), vec![i(6)]), None);
}

#[test]
fn factor_sign_uses_symbolic_domain_scales() {
    let positive = expr("{2a}");
    let step = fixtures::step(
        "scale",
        expr("{x<1}"),
        expr("{2a*x<2a}"),
        Obligation::InequalityPreserved {
            scale: Some(positive),
            flipped: false,
        },
    );
    let mut domain = Domain::real();
    domain.insert(Constraint::Positive(sym("a")));
    let problem = expr("{x<1}");
    assert_eq!(run(&problem, &["x"], &domain, None, &step), None);
    let negative = sym("a");
    let step = fixtures::step(
        "scale",
        expr("{x<1}"),
        expr("{a*x>a}"),
        Obligation::InequalityPreserved {
            scale: Some(negative),
            flipped: true,
        },
    );
    let mut domain = Domain::real();
    domain.insert(Constraint::Negative(sym("a")));
    assert_eq!(run(&problem, &["x"], &domain, None, &step), None);
}

macro_rules! sig {
    ($l:expr, $u:expr, $p:expr, $v:expr, $s:expr) => {
        fixtures::sign_interval($l, $u, Some($p), Some($v), $s, true)
    };
}

fn sign_chart(test_point: Expr, sign: SignValue) -> StepDetail {
    StepDetail::SignChart {
        var: SymbolId::new("x"),
        points: vec![
            fixtures::critical_point(i(-2), false, false, 1),
            fixtures::critical_point(i(5), false, false, 1),
        ],
        intervals: vec![
            sig!(
                Endpoint::NegInf,
                Endpoint::Finite(i(-2)),
                test_point,
                i(8),
                sign
            ),
            sig!(
                Endpoint::Finite(i(-2)),
                Endpoint::Finite(i(5)),
                i(0),
                i(-10),
                SignValue::Neg
            ),
            sig!(
                Endpoint::Finite(i(5)),
                Endpoint::PosInf,
                i(6),
                i(8),
                SignValue::Pos
            ),
        ],
    }
}

#[test]
fn sign_chart_evaluates_the_full_residual() {
    let problem = expr("{x^2-10<3x}");
    let valid = fixtures::conclusion("chart", i(0), i(0), Obligation::ExprIdentity)
        .with_detail(sign_chart(i(-3), SignValue::Pos));
    assert_eq!(run(&problem, &[], &Domain::real(), None, &valid), None);
    let misplaced = fixtures::conclusion("chart", i(0), i(0), Obligation::ExprIdentity)
        .with_detail(sign_chart(i(0), SignValue::Pos));
    assert_eq!(
        run(&problem, &[], &Domain::real(), None, &misplaced),
        Some(VerifyFailure::InvalidStepDetail(
            "sign_chart_test_point_outside"
        ))
    );
}

#[test]
fn calc_line_det_verifies_and_rejects_forgery() {
    let mat = matrix(&[&[1, 2], &[3, 4]]);
    let ok_line = fixtures::calc_line(
        math_core::ast::CalcKind::Det,
        None,
        Some(Expr::det(mat.clone())),
        vec![i(-2)],
        math_core::ast::Confidence::Proved,
    );
    let ok = fixtures::conclusion("det", i(0), i(0), Obligation::ExprIdentity)
        .with_detail(StepDetail::Calculations(vec![ok_line]));
    assert_eq!(run(&i(0), &[], &Domain::real(), None, &ok), None);
    let bad_line = fixtures::calc_line(
        math_core::ast::CalcKind::Det,
        None,
        Some(Expr::det(mat)),
        vec![i(5)],
        math_core::ast::Confidence::Proved,
    );
    let bad = fixtures::conclusion("det", i(0), i(0), Obligation::ExprIdentity)
        .with_detail(StepDetail::Calculations(vec![bad_line]));
    assert!(run(&i(0), &[], &Domain::real(), None, &bad).is_some());
}
