#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! Algebra invariants: scaling, reordering, renaming, sign flip, row scale.

use super::{flip_op, int, record, rename_expr, reorder_expr, scale_rel, solve_ok};
use crate::rename_answer;
use math_core::ast::{Expr, FuncKind, MethodId, Opts, RelOp, SymbolId};

fn x() -> Expr {
    Expr::sym("x")
}
fn y() -> Expr {
    Expr::sym("y")
}
fn param(name: &str) -> Expr {
    Expr::sym(name)
}
fn add(items: Vec<Expr>) -> Expr {
    Expr::add(items)
}
fn mul(items: Vec<Expr>) -> Expr {
    Expr::mul(items)
}
fn pow_int(base: Expr, exp: i64) -> Expr {
    Expr::pow(base, int(exp))
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn gt(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Gt, left, right)
}
fn lt(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Lt, left, right)
}
fn lin() -> Expr {
    eq(add(vec![mul(vec![int(2), x()]), int(3)]), int(7))
}
fn quad() -> Expr {
    eq(
        add(vec![pow_int(x(), 2), mul(vec![int(-5), x()]), int(6)]),
        int(0),
    )
}
fn cubic() -> Expr {
    eq(
        add(vec![
            pow_int(x(), 3),
            mul(vec![int(-6), pow_int(x(), 2)]),
            mul(vec![int(11), x()]),
            int(-6),
        ]),
        int(0),
    )
}
fn system2() -> Expr {
    Expr::system(vec![
        eq(add(vec![x(), y()]), int(3)),
        eq(add(vec![x(), mul(vec![int(-1), y()])]), int(1)),
    ])
}
fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}
fn scale_cases() -> Vec<(MethodId, Expr)> {
    vec![
        (MethodId::LinearStandard, lin()),
        (MethodId::QuadraticFormula, quad()),
        (MethodId::QuadraticFactoring, quad()),
        (MethodId::HigherPolyRationalRoots, cubic()),
        (
            MethodId::InequalityLinear,
            gt(add(vec![mul(vec![int(2), x()]), int(3)]), int(7)),
        ),
        (
            MethodId::InequalitySignChart,
            gt(
                add(vec![pow_int(x(), 2), mul(vec![int(-5), x()]), int(6)]),
                int(0),
            ),
        ),
    ]
}

#[test]
fn scale_preserves_roots() {
    let factors = [2, 3, -2, -1, 5];
    for (method, problem) in scale_cases() {
        for factor in factors {
            let scaled = scale_rel(&problem, factor);
            let base = solve_ok(&problem, &forced(method));
            let other = solve_ok(&scaled, &forced(method));
            record(method, 0, &base.answer, &other.answer);
        }
    }
}

#[test]
fn reorder_preserves_answer() {
    let cases: Vec<(MethodId, Expr, Opts)> = vec![
        (
            MethodId::ArithmeticStandard,
            add(vec![int(2), int(3), int(4)]),
            forced(MethodId::ArithmeticStandard),
        ),
        (
            MethodId::LinearStandard,
            lin(),
            forced(MethodId::LinearStandard),
        ),
        (
            MethodId::QuadraticFormula,
            quad(),
            forced(MethodId::QuadraticFormula),
        ),
        (
            MethodId::PolyStandard,
            mul(vec![add(vec![x(), int(1)]), add(vec![x(), int(2)])]),
            forced(MethodId::PolyStandard),
        ),
        (
            MethodId::RationalStandard,
            add(vec![
                mul(vec![int(1), pow_int(x(), -1)]),
                mul(vec![int(1), pow_int(add(vec![x(), int(1)]), -1)]),
            ]),
            forced(MethodId::RationalStandard),
        ),
        (
            MethodId::SystemGaussian,
            system2(),
            forced(MethodId::SystemGaussian),
        ),
        (
            MethodId::SystemSubstitution,
            system2(),
            forced(MethodId::SystemSubstitution),
        ),
        (
            MethodId::SystemElimination,
            system2(),
            forced(MethodId::SystemElimination),
        ),
    ];
    for (method, problem, opts) in &cases {
        let base = solve_ok(problem, opts);
        let other = solve_ok(&reorder_expr(problem), opts);
        record(*method, 1, &base.answer, &other.answer);
        record(
            *method,
            1,
            &base.answer,
            &solve_ok(&reorder_expr(&reorder_expr(problem)), opts).answer,
        );
    }
}

#[test]
fn reorder_extra_methods() {
    let cases: Vec<(MethodId, Expr, Opts)> = vec![
        (
            MethodId::QuadraticFactoring,
            quad(),
            forced(MethodId::QuadraticFactoring),
        ),
        (
            MethodId::PolyFactoring,
            add(vec![pow_int(x(), 2), int(-9)]),
            forced(MethodId::PolyFactoring),
        ),
        (
            MethodId::PowersLogsStandard,
            Expr::func(FuncKind::Log, vec![int(8), int(2)]),
            forced(MethodId::PowersLogsStandard),
        ),
        (
            MethodId::HigherPolyRationalRoots,
            cubic(),
            forced(MethodId::HigherPolyRationalRoots),
        ),
        (
            MethodId::SystemCramer,
            system2(),
            forced(MethodId::SystemCramer),
        ),
        (
            MethodId::SystemMatrixInverse,
            system2(),
            forced(MethodId::SystemMatrixInverse),
        ),
        (
            MethodId::ParametricStandard,
            eq(add(vec![mul(vec![param("a"), x()]), param("b")]), int(0)),
            Opts::new()
                .with_method(MethodId::ParametricStandard)
                .with_target_var(SymbolId::new("x")),
        ),
        (
            MethodId::InequalityLinear,
            gt(add(vec![mul(vec![int(2), x()]), int(3)]), int(7)),
            forced(MethodId::InequalityLinear),
        ),
    ];
    for (method, problem, opts) in &cases {
        let base = solve_ok(problem, opts);
        let other = solve_ok(&reorder_expr(problem), opts);
        record(*method, 1, &base.answer, &other.answer);
    }
}

fn rename_one(method: MethodId, problem: &Expr) {
    let pairs = vec![(SymbolId::new("x"), SymbolId::new("t"))];
    let back = vec![(SymbolId::new("t"), SymbolId::new("x"))];
    let base = solve_ok(problem, &forced(method));
    let other = solve_ok(&rename_expr(problem, &pairs), &forced(method));
    record(
        method,
        4,
        &base.answer,
        &rename_answer(&other.answer, &back),
    );
}

fn rename_sys(method: MethodId) {
    let pairs = vec![
        (SymbolId::new("x"), SymbolId::new("u")),
        (SymbolId::new("y"), SymbolId::new("v")),
    ];
    let back = vec![
        (SymbolId::new("u"), SymbolId::new("x")),
        (SymbolId::new("v"), SymbolId::new("y")),
    ];
    let base = solve_ok(&system2(), &forced(method));
    let other = solve_ok(&rename_expr(&system2(), &pairs), &forced(method));
    record(
        method,
        4,
        &base.answer,
        &rename_answer(&other.answer, &back),
    );
}

#[test]
fn rename_single_variable() {
    rename_one(MethodId::LinearStandard, &lin());
    rename_one(MethodId::QuadraticFormula, &quad());
    rename_one(MethodId::HigherPolyRationalRoots, &cubic());
    rename_one(
        MethodId::InequalityLinear,
        &gt(add(vec![mul(vec![int(2), x()]), int(3)]), int(7)),
    );
    rename_one(MethodId::QuadraticFactoring, &quad());
    rename_one(
        MethodId::RationalEqStandard,
        &eq(mul(vec![x(), pow_int(add(vec![x(), int(-2)]), -1)]), int(3)),
    );
    rename_one(
        MethodId::AbsoluteEqSplit,
        &eq(Expr::func(FuncKind::Abs, vec![x()]), int(3)),
    );
    rename_one(
        MethodId::InequalitySignChart,
        &gt(
            add(vec![pow_int(x(), 2), mul(vec![int(-5), x()]), int(6)]),
            int(0),
        ),
    );
    rename_one(
        MethodId::InequalityAbsSplit,
        &lt(Expr::func(FuncKind::Abs, vec![x()]), int(3)),
    );
    rename_one(
        MethodId::InequalityTranscendental,
        &lt(Expr::pow(int(2), x()), int(8)),
    );
}

#[test]
fn rename_systems() {
    rename_sys(MethodId::SystemGaussian);
    rename_sys(MethodId::SystemSubstitution);
    rename_sys(MethodId::SystemElimination);
    rename_sys(MethodId::SystemCramer);
    rename_sys(MethodId::SystemMatrixInverse);
}

#[test]
fn sign_flip_preserves_set() {
    let mut cases = scale_cases().into_iter().take(4).collect::<Vec<_>>();
    cases.push((
        MethodId::RationalEqStandard,
        eq(mul(vec![x(), pow_int(add(vec![x(), int(-2)]), -1)]), int(3)),
    ));
    for (method, problem) in cases {
        let base = solve_ok(&problem, &forced(method));
        if let Expr::Rel(op, left, right) = &problem {
            let flipped = Expr::rel(
                flip_op(*op),
                mul(vec![int(-1), (**left).clone()]),
                mul(vec![int(-1), (**right).clone()]),
            );
            let other = solve_ok(&flipped, &forced(method));
            record(method, 5, &base.answer, &other.answer);
        }
    }
}

#[test]
fn row_scaling_preserves_system() {
    for method in [
        MethodId::SystemGaussian,
        MethodId::SystemSubstitution,
        MethodId::SystemElimination,
        MethodId::SystemCramer,
        MethodId::SystemMatrixInverse,
    ] {
        for factor in [2, 3, -2] {
            let rows = match &system2() {
                Expr::System(rows) => rows.clone(),
                _ => continue,
            };
            let mut scaled = rows.clone();
            scaled[0] = scale_rel(&scaled[0], factor);
            let problem = Expr::system(scaled);
            let base = solve_ok(&system2(), &forced(method));
            let other = solve_ok(&problem, &forced(method));
            record(method, 6, &base.answer, &other.answer);
        }
    }
}
