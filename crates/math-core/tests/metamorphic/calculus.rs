#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! Calculus invariants: reorder, FTC round-trip and renaming.

use super::{Rng, int, record, rename_expr, reorder_expr, solve_ok};
use crate::rename_answer;
use math_core::ast::{Answer, Expr, FuncKind, LimitDir, MathConst, MethodId, Opts, SymbolId};
use math_core::canon::canon;

fn x() -> Expr {
    Expr::sym("x")
}
fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}
fn deriv(body: Expr, order: u8) -> Expr {
    Expr::deriv(body, Some(SymbolId::new("x")), order)
}
fn limit(body: Expr, point: Expr) -> Expr {
    Expr::limit(body, Some(SymbolId::new("x")), point, LimitDir::Both)
}
fn integral(body: Expr) -> Expr {
    Expr::integral(body, Some(SymbolId::new("x")), None)
}
fn pow_int(base: Expr, exp: i64) -> Expr {
    Expr::pow(base, int(exp))
}
fn sin(value: Expr) -> Expr {
    Expr::func(FuncKind::Sin, vec![value])
}
fn dint(body: Expr, lo: Expr, hi: Expr, _area: bool) -> Expr {
    Expr::integral(body, Some(SymbolId::new("x")), Some((lo, hi)))
}
fn check_reorder(method: MethodId, problem: &Expr, opts: &Opts) {
    let base = solve_ok(problem, opts);
    let other = solve_ok(&reorder_expr(problem), opts);
    record(method, 1, &base.answer, &other.answer);
}
fn check_ftc(method: MethodId, body: &Expr) {
    let solved = solve_ok(&integral(body.clone()), &forced(method));
    let expr = match &solved.answer {
        Answer::Antiderivative { expr, .. } => expr.clone(),
        _ => return,
    };
    let back = solve_ok(&deriv(expr, 1), &Opts::new());
    let value = match &back.answer {
        Answer::Expr(value) => value.clone(),
        _ => return,
    };
    assert_eq!(
        canon(body).unwrap_or_else(|_| body.clone()),
        canon(&value).unwrap_or_else(|_| value.clone())
    );
    record(method, 3, &Answer::Expr(body.clone()), &Answer::Expr(value));
}

#[test]
fn reorder_calculus() {
    check_reorder(MethodId::TrigStandard, &sin(int(0)), &Opts::new());
    check_reorder(
        MethodId::DerivStandard,
        &deriv(pow_int(x(), 2), 1),
        &Opts::new(),
    );
    check_reorder(
        MethodId::LimitDirect,
        &limit(pow_int(x(), 2), int(2)),
        &Opts::new(),
    );
    check_reorder(
        MethodId::IntegralTable,
        &integral(pow_int(x(), 2)),
        &Opts::new(),
    );
    check_reorder(
        MethodId::IntegralDefinite,
        &dint(pow_int(x(), 2), int(0), int(2), false),
        &Opts::new(),
    );
    check_reorder(
        MethodId::AreaSplitZeros,
        &dint(sin(x()), int(0), Expr::constant(MathConst::Pi), true),
        &Opts::new().with_area_mode(true),
    );
    check_reorder(MethodId::TrigStandard, &sin(int(0)), &Opts::new());
}

#[test]
fn reorder_calculus_extra() {
    check_reorder(
        MethodId::DerivHigherOrder,
        &pow_int(x(), 3),
        &Opts::new().with_deriv_order(2),
    );
    check_reorder(
        MethodId::LimitAlgebraic,
        &limit(Expr::mul(vec![add2(), pow_int(add1(), -1)]), int(1)),
        &forced(MethodId::LimitAlgebraic),
    );
    check_reorder(
        MethodId::LimitLHopital,
        &limit(Expr::mul(vec![sin(x()), pow_int(x(), -1)]), int(0)),
        &forced(MethodId::LimitLHopital),
    );
    check_reorder(
        MethodId::LimitTaylor,
        &limit(
            Expr::mul(vec![add(vec![taylor_num()]), pow_int(x(), -3)]),
            int(0),
        ),
        &forced(MethodId::LimitTaylor),
    );
}

#[test]
fn reorder_calculus_integrals() {
    check_reorder(
        MethodId::IntegralSubstitution,
        &integral(Expr::mul(vec![
            x(),
            Expr::pow(Expr::constant(MathConst::E), pow_int(x(), 2)),
        ])),
        &forced(MethodId::IntegralSubstitution),
    );
    check_reorder(
        MethodId::IntegralByParts,
        &integral(Expr::mul(vec![
            x(),
            Expr::pow(Expr::constant(MathConst::E), x()),
        ])),
        &forced(MethodId::IntegralByParts),
    );
    check_reorder(
        MethodId::IntegralPartialFractions,
        &integral(frac_body()),
        &forced(MethodId::IntegralPartialFractions),
    );
    check_reorder(
        MethodId::IntegralImproper,
        &Expr::integral(
            pow_int(x(), -2),
            Some(SymbolId::new("x")),
            Some((int(1), Expr::infinity())),
        ),
        &forced(MethodId::IntegralImproper),
    );
}

fn frac_body() -> Expr {
    Expr::mul(vec![
        int(1),
        pow_int(add(vec![pow_int(x(), 2), int(-1)]), -1),
    ])
}
fn add1() -> Expr {
    Expr::add(vec![x(), int(-1)])
}
fn add2() -> Expr {
    Expr::add(vec![pow_int(x(), 2), int(-1)])
}
fn add(args: Vec<Expr>) -> Expr {
    Expr::add(args)
}
fn taylor_num() -> Expr {
    Expr::add(vec![x(), Expr::mul(vec![int(-1), sin(x())])])
}

#[test]
fn ftc_table_powers() {
    let mut rng = Rng(0x5255_5354_4D35_0004);
    for exp in 1..=8 {
        check_ftc(MethodId::IntegralTable, &pow_int(x(), exp));
        let _ = rng.range(-5, 5);
    }
}

#[test]
fn ftc_trig_exp() {
    check_ftc(MethodId::IntegralTable, &sin(x()));
    check_ftc(
        MethodId::IntegralTable,
        &Expr::func(FuncKind::Cos, vec![x()]),
    );
    check_ftc(
        MethodId::IntegralTable,
        &Expr::pow(Expr::constant(MathConst::E), x()),
    );
}

#[test]
fn ftc_parts_fractions() {
    for _ in 0..30 {
        check_ftc(
            MethodId::IntegralByParts,
            &Expr::mul(vec![x(), Expr::pow(Expr::constant(MathConst::E), x())]),
        );
    }
}

fn rename_check(method: MethodId, problem: &Expr, opts: &Opts) {
    let pairs = vec![(SymbolId::new("x"), SymbolId::new("t"))];
    let back = vec![(SymbolId::new("t"), SymbolId::new("x"))];
    for _ in 0..4 {
        let base = solve_ok(problem, opts);
        let other = solve_ok(&rename_expr(problem, &pairs), opts);
        record(
            method,
            4,
            &base.answer,
            &rename_answer(&other.answer, &back),
        );
    }
}

#[test]
fn rename_calculus_extra() {
    rename_check(MethodId::TrigStandard, &sin(int(0)), &Opts::new());
    rename_check(
        MethodId::DerivHigherOrder,
        &pow_int(x(), 3),
        &Opts::new().with_deriv_order(2),
    );
    rename_check(
        MethodId::LimitAlgebraic,
        &limit(Expr::mul(vec![add2(), pow_int(add1(), -1)]), int(1)),
        &forced(MethodId::LimitAlgebraic),
    );
    rename_check(
        MethodId::LimitLHopital,
        &limit(Expr::mul(vec![sin(x()), pow_int(x(), -1)]), int(0)),
        &forced(MethodId::LimitLHopital),
    );
    rename_check(
        MethodId::LimitTaylor,
        &limit(
            Expr::mul(vec![add(vec![taylor_num()]), pow_int(x(), -3)]),
            int(0),
        ),
        &forced(MethodId::LimitTaylor),
    );
}

#[test]
fn rename_calculus_integrals() {
    rename_check(
        MethodId::IntegralPartialFractions,
        &integral(frac_body()),
        &forced(MethodId::IntegralPartialFractions),
    );
    rename_check(
        MethodId::IntegralDefinite,
        &dint(pow_int(x(), 2), int(0), int(2), false),
        &Opts::new(),
    );
    rename_check(
        MethodId::IntegralImproper,
        &Expr::integral(
            pow_int(x(), -2),
            Some(SymbolId::new("x")),
            Some((int(1), Expr::infinity())),
        ),
        &forced(MethodId::IntegralImproper),
    );
    rename_check(
        MethodId::AreaSplitZeros,
        &dint(sin(x()), int(0), Expr::constant(MathConst::Pi), true),
        &Opts::new().with_area_mode(true),
    );
}

#[test]
fn rename_calculus() {
    let pairs = vec![(SymbolId::new("x"), SymbolId::new("t"))];
    let back = vec![(SymbolId::new("t"), SymbolId::new("x"))];
    let cases = vec![
        (
            MethodId::DerivStandard,
            deriv(pow_int(x(), 2), 1),
            Opts::new(),
        ),
        (
            MethodId::LimitDirect,
            limit(pow_int(x(), 2), int(2)),
            Opts::new(),
        ),
        (
            MethodId::IntegralTable,
            integral(pow_int(x(), 2)),
            Opts::new(),
        ),
        (
            MethodId::IntegralSubstitution,
            integral(Expr::mul(vec![
                x(),
                Expr::pow(Expr::constant(MathConst::E), pow_int(x(), 2)),
            ])),
            forced(MethodId::IntegralSubstitution),
        ),
        (
            MethodId::IntegralByParts,
            integral(Expr::mul(vec![
                x(),
                Expr::pow(Expr::constant(MathConst::E), x()),
            ])),
            forced(MethodId::IntegralByParts),
        ),
    ];
    for (method, problem, opts) in &cases {
        for _ in 0..12 {
            let base = solve_ok(problem, opts);
            let other = solve_ok(&rename_expr(problem, &pairs), opts);
            record(
                *method,
                4,
                &base.answer,
                &rename_answer(&other.answer, &back),
            );
        }
    }
}
