//! M4 part 1 adversarial soundness tests (split from `verify_m4_pt1`).
#![allow(
    clippy::too_many_lines,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

use math_core::ast::{
    Answer, BaseSet, Confidence, Domain, Expr, MatrixCheckKind, Obligation, RelOp, VerifyFailure,
};
use math_core::verify::fixtures::{expression_answer, root, root_set, step};
use math_core::verify::{VerificationContext, verify_step};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::pow(base, exponent)
}
fn sym(name: &str) -> Expr {
    Expr::sym(name)
}
fn x() -> Expr {
    sym("x")
}
fn matrix(rows: Vec<Vec<Expr>>) -> Expr {
    Expr::matrix(rows)
}
fn row(cells: Vec<Expr>) -> Expr {
    matrix(vec![cells])
}
fn column(cells: Vec<Expr>) -> Expr {
    matrix(cells.into_iter().map(|cell| vec![cell]).collect())
}
fn vec3(values: (i64, i64, i64)) -> Expr {
    row(vec![i(values.0), i(values.1), i(values.2)])
}
fn answer(expr: Expr) -> Answer {
    expression_answer(expr)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn complex_domain() -> Domain {
    let mut domain = Domain::real();
    domain.base_set = BaseSet::Complex;
    domain
}
fn check(
    problem: &Expr,
    answer: Option<&Answer>,
    domain: &Domain,
    obligation: Obligation,
    before: Expr,
    after: Expr,
    args: Vec<Expr>,
) -> Option<VerifyFailure> {
    let mut m4_step = step("m4", before, after, obligation);
    m4_step.confidence = Confidence::Proved;
    m4_step.args = args;
    let ctx = VerificationContext {
        original_problem: problem,
        target_var: None,
        target_vars: &[],
        active_domain: domain,
        answer,
    };
    verify_step(&ctx, &m4_step, 0).failure
}

macro_rules! rejects {
    ($($name:ident: $problem:expr, $answer:expr, $domain:expr, $obligation:expr, $before:expr, $after:expr, $args:expr, $failure:expr;)*) => {
        $(#[test] fn $name() {
            let domain = $domain;
            let expected = $answer;
            assert_eq!(Some($failure), check(&$problem, Some(&expected), &domain, $obligation, $before, $after, $args));
        })*
    };
}

fn rank_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::Rank,
    }
}
fn dot_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::VectorDot,
    }
}
fn cross_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::VectorCross,
    }
}
fn norm_obligation() -> Obligation {
    Obligation::MatrixCheck {
        kind: MatrixCheckKind::VectorNorm,
    }
}

rejects! {
    vector_bad_dot: vec3((1, 2, 3)), answer(i(31)), Domain::real(), dot_obligation(), vec3((1, 2, 3)), i(31), vec![vec3((1, 2, 3)), vec3((4, 5, 6))], VerifyFailure::MatrixMismatch;
    vector_bad_cross: vec3((1, 2, 3)), answer(column(vec![i(-3), i(-6), i(-3)])), Domain::real(), cross_obligation(), vec3((1, 2, 3)), column(vec![i(-3), i(-6), i(-3)]), vec![vec3((1, 2, 3)), vec3((4, 5, 6))], VerifyFailure::MatrixMismatch;
    vector_bad_norm: row(vec![i(3), i(4)]), answer(i(6)), Domain::real(), norm_obligation(), row(vec![i(3), i(4)]), i(6), Vec::new(), VerifyFailure::MatrixMismatch;
    vector_negative_norm: row(vec![i(3), i(4)]), answer(i(-5)), Domain::real(), norm_obligation(), row(vec![i(3), i(4)]), i(-5), Vec::new(), VerifyFailure::MatrixMismatch;
    vector_dimension_mismatch: vec3((1, 2, 3)), answer(i(0)), Domain::real(), dot_obligation(), vec3((1, 2, 3)), i(0), vec![vec3((1, 2, 3)), row(vec![i(1), i(2)])], VerifyFailure::MatrixMismatch;
    symbolic_pivot_rank_rejected: matrix(vec![vec![x(), i(0)], vec![i(0), i(0)]]), answer(i(1)), Domain::real(), rank_obligation(), matrix(vec![vec![x(), i(0)], vec![i(0), i(0)]]), i(1), Vec::new(), VerifyFailure::MatrixMismatch;
    cubic_claims_degree_two: eq(pow(x(), i(3)), i(0)), root_set(vec![root(i(0), 1), root(i(0), 1)]), complex_domain(), Obligation::RootIsolation { degree: 2 }, eq(pow(x(), i(3)), i(0)), i(0), Vec::new(), VerifyFailure::VietaMismatch;
}
