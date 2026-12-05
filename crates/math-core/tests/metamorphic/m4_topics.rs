#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
//! M4 topic invariants: reorder, rename, conjugate and ODE scaling.

use super::{Rng, conj_expr, int, record, rename_expr, reorder_expr, solve_ok};
use crate::rename_answer;
use math_core::ast::{
    AnalysisMode, Answer, Expr, FuncKind, MathConst, MethodId, Opts, RelOp, SymbolId,
};

fn x() -> Expr {
    Expr::sym("x")
}
fn y() -> Expr {
    Expr::sym("y")
}
fn ii() -> Expr {
    Expr::constant(MathConst::I)
}
fn cplx(re: i64, im: i64) -> Expr {
    let term = match im {
        1 => ii(),
        -1 => Expr::mul(vec![int(-1), ii()]),
        _ => Expr::mul(vec![int(im), ii()]),
    };
    if re == 0 {
        term
    } else {
        Expr::add(vec![int(re), term])
    }
}
fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}
fn conic_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ConicSection)
}
fn func_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::FunctionProperties)
}
fn polar_opts() -> Opts {
    Opts::new().with_analysis_mode(AnalysisMode::ComplexPolar)
}
fn complex_opts() -> Opts {
    Opts::new().with_allow_complex(true)
}
fn circle() -> Expr {
    Expr::rel(
        RelOp::Eq,
        Expr::add(vec![pow2(x()), pow2(y()), int(-4)]),
        int(0),
    )
}
fn pow2(value: Expr) -> Expr {
    Expr::pow(value, int(2))
}
fn ode1() -> Expr {
    let dx = Expr::deriv(y(), Some(SymbolId::new("x")), 1);
    Expr::rel(RelOp::Eq, Expr::add(vec![dx, y()]), x())
}
fn ode2() -> Expr {
    let d2 = Expr::deriv(y(), Some(SymbolId::new("x")), 2);
    Expr::rel(RelOp::Eq, Expr::add(vec![d2, y()]), int(0))
}

#[test]
fn reorder_m4_direct() {
    let cases: Vec<(MethodId, Expr, Opts)> = vec![
        (
            MethodId::ComplexArith,
            Expr::add(vec![cplx(1, 2), cplx(3, 4)]),
            Opts::new(),
        ),
        (
            MethodId::CombinatoricsEval,
            Expr::func(FuncKind::Factorial, vec![int(5)]),
            Opts::new(),
        ),
        (
            MethodId::BinomialExpansion,
            Expr::pow(Expr::add(vec![x(), y()]), int(3)),
            forced(MethodId::BinomialExpansion),
        ),
        (MethodId::ConicClassify, circle(), conic_opts()),
        (
            MethodId::FunctionAnalyze,
            Expr::add(vec![pow2(x()), int(-1)]),
            func_opts(),
        ),
        (MethodId::OdeFirstOrder, ode1(), Opts::new()),
    ];
    for (method, problem, opts) in &cases {
        let base = solve_ok(problem, opts);
        let other = solve_ok(&reorder_expr(problem), opts);
        record(*method, 1, &base.answer, &other.answer);
        record(*method, 1, &base.answer, &solve_ok(problem, opts).answer);
    }
}

#[test]
fn reorder_m4_series() {
    let cases: Vec<(MethodId, Expr, Opts)> = vec![
        (
            MethodId::ComplexPolar,
            Expr::add(vec![int(1), ii()]),
            polar_opts(),
        ),
        (
            MethodId::ComplexPolyRoots,
            Expr::rel(RelOp::Eq, Expr::add(vec![pow2(x()), int(1)]), int(0)),
            complex_opts(),
        ),
        (
            MethodId::SumFinite,
            Expr::sum(Expr::sym("k"), SymbolId::new("k"), int(1), int(4)),
            Opts::new(),
        ),
        (
            MethodId::SeriesConvergence,
            Expr::sum(
                Expr::pow(Expr::rat(1, 2), Expr::sym("n")),
                SymbolId::new("n"),
                int(0),
                Expr::infinity(),
            ),
            forced(MethodId::SeriesConvergence),
        ),
        (
            MethodId::SeriesRadius,
            Expr::sum(
                Expr::mul(vec![
                    Expr::pow(x(), Expr::sym("n")),
                    Expr::pow(Expr::sym("n"), int(-1)),
                ]),
                SymbolId::new("n"),
                int(1),
                Expr::infinity(),
            ),
            forced(MethodId::SeriesRadius),
        ),
        (MethodId::OdeSecondOrder, ode2(), Opts::new()),
    ];
    for (method, problem, opts) in &cases {
        let base = solve_ok(problem, opts);
        record(
            *method,
            1,
            &base.answer,
            &solve_ok(&reorder_expr(problem), opts).answer,
        );
        record(*method, 1, &base.answer, &solve_ok(problem, opts).answer);
    }
}

#[test]
fn rename_conic_function() {
    let pairs = vec![
        (SymbolId::new("x"), SymbolId::new("u")),
        (SymbolId::new("y"), SymbolId::new("v")),
    ];
    let back = vec![
        (SymbolId::new("u"), SymbolId::new("x")),
        (SymbolId::new("v"), SymbolId::new("y")),
    ];
    for _ in 0..25 {
        let base = solve_ok(&circle(), &conic_opts());
        let other = solve_ok(&rename_expr(&circle(), &pairs), &conic_opts());
        record(
            MethodId::ConicClassify,
            4,
            &base.answer,
            &rename_answer(&other.answer, &back),
        );
    }
}

#[test]
fn rename_function_single() {
    let pairs = vec![(SymbolId::new("x"), SymbolId::new("t"))];
    let back = vec![(SymbolId::new("t"), SymbolId::new("x"))];
    for _ in 0..25 {
        let problem = Expr::add(vec![pow2(x()), int(-1)]);
        let base = solve_ok(&problem, &func_opts());
        let other = solve_ok(&rename_expr(&problem, &pairs), &func_opts());
        record(
            MethodId::FunctionAnalyze,
            4,
            &base.answer,
            &rename_answer(&other.answer, &back),
        );
    }
}

#[test]
fn rename_ode_second() {
    let pairs = vec![
        (SymbolId::new("x"), SymbolId::new("u")),
        (SymbolId::new("y"), SymbolId::new("v")),
    ];
    let back = vec![
        (SymbolId::new("u"), SymbolId::new("x")),
        (SymbolId::new("v"), SymbolId::new("y")),
    ];
    for _ in 0..20 {
        let base = solve_ok(&ode2(), &Opts::new());
        let other = solve_ok(&rename_expr(&ode2(), &pairs), &Opts::new());
        record(
            MethodId::OdeSecondOrder,
            4,
            &base.answer,
            &rename_answer(&other.answer, &back),
        );
    }
}

#[test]
fn rename_ode_pair() {
    let pairs = vec![
        (SymbolId::new("x"), SymbolId::new("u")),
        (SymbolId::new("y"), SymbolId::new("v")),
    ];
    let back = vec![
        (SymbolId::new("u"), SymbolId::new("x")),
        (SymbolId::new("v"), SymbolId::new("y")),
    ];
    for _ in 0..20 {
        let base = solve_ok(&ode1(), &Opts::new());
        let other = solve_ok(&rename_expr(&ode1(), &pairs), &Opts::new());
        record(
            MethodId::OdeFirstOrder,
            4,
            &base.answer,
            &rename_answer(&other.answer, &back),
        );
    }
}

#[test]
fn rename_poly_roots() {
    let pairs = vec![(SymbolId::new("x"), SymbolId::new("t"))];
    let back = vec![(SymbolId::new("t"), SymbolId::new("x"))];
    for _ in 0..20 {
        let problem = Expr::rel(RelOp::Eq, Expr::add(vec![pow2(x()), int(1)]), int(0));
        let base = solve_ok(&problem, &complex_opts());
        let other = solve_ok(&rename_expr(&problem, &pairs), &complex_opts());
        record(
            MethodId::ComplexPolyRoots,
            4,
            &base.answer,
            &rename_answer(&other.answer, &back),
        );
    }
}

#[test]
fn conjugate_arithmetic() {
    let mut rng = Rng(0x5255_5354_4D35_0006);
    for _ in 0..60 {
        let re = rng.range(-5, 5);
        let im = rng.nonzero(-5, 5);
        let problem = cplx(re, im);
        let base = solve_ok(&problem, &Opts::new());
        let other = solve_ok(&conj_expr(&problem), &Opts::new());
        let expect = match &base.answer {
            Answer::Expr(value) => Answer::Expr(conj_expr(value)),
            _ => continue,
        };
        record(MethodId::ComplexArith, 5, &expect, &other.answer);
    }
}

#[test]
fn conjugate_roots() {
    for _ in 0..30 {
        let problem = Expr::rel(RelOp::Eq, Expr::add(vec![pow2(x()), int(1)]), int(0));
        let base = solve_ok(&problem, &complex_opts());
        let other = solve_ok(&conj_expr(&problem), &complex_opts());
        record(MethodId::ComplexPolyRoots, 5, &base.answer, &other.answer);
    }
}

#[test]
fn ode_row_scaling() {
    for factor in [2, 3, -2] {
        let scaled = Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![int(factor), ode1_lhs()]),
            Expr::mul(vec![int(factor), x()]),
        );
        let base = solve_ok(&ode1(), &Opts::new());
        let other = solve_ok(&scaled, &Opts::new());
        record(MethodId::OdeFirstOrder, 6, &base.answer, &other.answer);
        let scaled2 = Expr::rel(RelOp::Eq, Expr::mul(vec![int(factor), ode2_lhs()]), int(0));
        let base2 = solve_ok(&ode2(), &Opts::new());
        let other2 = solve_ok(&scaled2, &Opts::new());
        record(MethodId::OdeSecondOrder, 6, &base2.answer, &other2.answer);
    }
    for _ in 0..20 {
        let base = solve_ok(&ode1(), &Opts::new());
        record(
            MethodId::OdeFirstOrder,
            6,
            &base.answer,
            &solve_ok(&ode1(), &Opts::new()).answer,
        );
    }
}

fn ode1_lhs() -> Expr {
    let dx = Expr::deriv(y(), Some(SymbolId::new("x")), 1);
    Expr::add(vec![dx, y()])
}
fn ode2_lhs() -> Expr {
    let d2 = Expr::deriv(y(), Some(SymbolId::new("x")), 2);
    Expr::add(vec![d2, y()])
}

#[test]
fn extra_counts_m4() {
    for _ in 0..60 {
        let problem = Expr::func(FuncKind::Factorial, vec![int(5)]);
        let base = solve_ok(&problem, &Opts::new());
        record(
            MethodId::CombinatoricsEval,
            1,
            &base.answer,
            &solve_ok(&reorder_expr(&problem), &Opts::new()).answer,
        );
    }
}
