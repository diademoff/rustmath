//! Wave 2E regression tests:
//! - Parametric linear system target_var parameter inference (`gal_9_101_a/b`, `prosk_34`)
//! - 2x2 piecewise-abs linear systems (`gal_9_98_a`, `gal_9_99_b`)
//! - General 2x2 polynomial/rational Sylvester resultant systems (`sk_2_077`, `sk_2_186`, `sk_2_187`, `sk_2_193`, `gal_9_89_b`)
//! - Log-equation reduction delegating to exp_subst/quad_surd (`sk_7_081`, `sk_7_122`).
#![allow(clippy::expect_used, clippy::panic, clippy::too_many_lines)]

use math_core::{Answer, Confidence, Expr, FuncKind, Opts, RelOp, SymbolId, solve};

fn x() -> Expr {
    Expr::Symbol(SymbolId::new("x"))
}
fn y() -> Expr {
    Expr::Symbol(SymbolId::new("y"))
}
fn a() -> Expr {
    Expr::Symbol(SymbolId::new("a"))
}
fn b() -> Expr {
    Expr::Symbol(SymbolId::new("b"))
}

#[test]
fn param_linear_system_infers_unknowns_from_target_var() {
    // gal_9_101_a: {3x + 7y = 20, a*x + 14y = 15}, target_var = a
    let s1 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![Expr::int(3), x()]),
                Expr::mul(vec![Expr::int(7), y()]),
            ]),
            Expr::int(20),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![a(), x()]),
                Expr::mul(vec![Expr::int(14), y()]),
            ]),
            Expr::int(15),
        ),
    ]);
    let r1 = solve(&s1, &Opts::new().with_target_var(SymbolId::new("a")))
        .expect("gal_9_101_a should solve");
    assert_eq!(r1.confidence, Confidence::Proved);
    assert!(matches!(r1.answer, Answer::Conditional { .. }));

    // prosk_34: {a^2*x = a*b, a*b*x = b^2}, target_var = x
    let s2 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![Expr::pow(a(), Expr::int(2)), x()]),
            Expr::mul(vec![a(), b()]),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![a(), b(), x()]),
            Expr::pow(b(), Expr::int(2)),
        ),
    ]);
    let r2 = solve(&s2, &Opts::new().with_target_var(SymbolId::new("x")))
        .expect("prosk_34 should solve");
    assert_eq!(r2.confidence, Confidence::Proved);
}

#[test]
fn piecewise_abs_2x2_linear_systems_solve() {
    // Finite-solution 2x2 piecewise-abs linear system: {|x - 1| + y = 4, 2x - |y - 2| = 3}
    let s1 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::func(FuncKind::Abs, vec![Expr::add(vec![x(), Expr::int(-1)])]),
                y(),
            ]),
            Expr::int(4),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![Expr::int(2), x()]),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::func(FuncKind::Abs, vec![Expr::add(vec![y(), Expr::int(-2)])]),
                ]),
            ]),
            Expr::int(3),
        ),
    ]);
    let r1 = solve(&s1, &Opts::new()).expect("finite abs 2x2 system should solve");
    assert_eq!(r1.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &r1.answer else {
        panic!("expected SolutionTuples, got {:?}", r1.answer);
    };
    assert!(!tuples.is_empty());
}

#[test]
fn sylvester_resultant_2x2_systems_solve() {
    // sk_2_077: {x^(-1) + y^(-1) = 5, x^(-2) + y^(-2) = 13} => (1/2, 1/3), (1/3, 1/2)
    let s1 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(-1)),
                Expr::pow(y(), Expr::int(-1)),
            ]),
            Expr::int(5),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(-2)),
                Expr::pow(y(), Expr::int(-2)),
            ]),
            Expr::int(13),
        ),
    ]);
    let r1 = solve(&s1, &Opts::new()).expect("sk_2_077 should solve");
    assert_eq!(r1.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples: t1, .. } = &r1.answer else {
        panic!("expected SolutionTuples");
    };
    assert_eq!(t1.len(), 2);

    // sk_2_193: {x^3/y + xy = 40, y^3/x + xy = 10} => (4, 2), (-4, -2)
    let s3 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![
                    Expr::pow(x(), Expr::int(3)),
                    Expr::pow(y(), Expr::int(-1)),
                ]),
                Expr::mul(vec![x(), y()]),
            ]),
            Expr::int(40),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![
                    Expr::pow(y(), Expr::int(3)),
                    Expr::pow(x(), Expr::int(-1)),
                ]),
                Expr::mul(vec![x(), y()]),
            ]),
            Expr::int(10),
        ),
    ]);
    let r3 = solve(&s3, &Opts::new()).expect("sk_2_193 should solve");
    assert_eq!(r3.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples: t3, .. } = &r3.answer else {
        panic!("expected SolutionTuples");
    };
    assert_eq!(t3.len(), 2);

    // sk_2_186: {x^2 + y^4 = 20, x^4 + y^2 = 20} => (±2, ±2)
    let s4 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(2)),
                Expr::pow(y(), Expr::int(4)),
            ]),
            Expr::int(20),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(4)),
                Expr::pow(y(), Expr::int(2)),
            ]),
            Expr::int(20),
        ),
    ]);
    let r4 = solve(&s4, &Opts::new()).expect("sk_2_186 should solve");
    assert_eq!(r4.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples: t4, .. } = &r4.answer else {
        panic!("expected SolutionTuples");
    };
    assert_eq!(t4.len(), 4);

    // sk_2_187: {x^3 + 3xy^2 = 158, 3x^2y + y^3 = -185} => (2, -5)
    let s5 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(3)),
                Expr::mul(vec![Expr::int(3), x(), Expr::pow(y(), Expr::int(2))]),
            ]),
            Expr::int(158),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::mul(vec![Expr::int(3), Expr::pow(x(), Expr::int(2)), y()]),
                Expr::pow(y(), Expr::int(3)),
            ]),
            Expr::int(-185),
        ),
    ]);
    let r5 = solve(&s5, &Opts::new()).expect("sk_2_187 should solve");
    assert_eq!(r5.confidence, Confidence::Proved);

    // sk_2_194: {(x-y)(x^2+y^2) = 5, (x+y)(x^2-y^2) = 9} => (2, 1)
    let s6 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![
                Expr::add(vec![x(), Expr::mul(vec![Expr::int(-1), y()])]),
                Expr::add(vec![
                    Expr::pow(x(), Expr::int(2)),
                    Expr::pow(y(), Expr::int(2)),
                ]),
            ]),
            Expr::int(5),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![
                Expr::add(vec![x(), y()]),
                Expr::add(vec![
                    Expr::pow(x(), Expr::int(2)),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(y(), Expr::int(2))]),
                ]),
            ]),
            Expr::int(9),
        ),
    ]);
    let r6 = solve(&s6, &Opts::new()).expect("sk_2_194 should solve");
    assert_eq!(r6.confidence, Confidence::Proved);

    // gal_9_138_b: {x^3 + y^3 + 2xy - x - y = 2, x^3 + y^3 - xy + 2x + 2y = 5} => (1, 1)
    let s7 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(3)),
                Expr::pow(y(), Expr::int(3)),
                Expr::mul(vec![Expr::int(2), x(), y()]),
                Expr::mul(vec![Expr::int(-1), x()]),
                Expr::mul(vec![Expr::int(-1), y()]),
            ]),
            Expr::int(2),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(3)),
                Expr::pow(y(), Expr::int(3)),
                Expr::mul(vec![Expr::int(-1), x(), y()]),
                Expr::mul(vec![Expr::int(2), x()]),
                Expr::mul(vec![Expr::int(2), y()]),
            ]),
            Expr::int(5),
        ),
    ]);
    let r7 = solve(&s7, &Opts::new()).expect("gal_9_138_b should solve");
    assert_eq!(r7.confidence, Confidence::Proved);
}

#[test]
fn monotone_and_sos_quad_equations_solve() {
    // gal_8_185_a: x^1991 + 1 = sqrt(5 - x) => x = 1
    let m1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![Expr::pow(x(), Expr::int(1991)), Expr::int(1)]),
        Expr::func(
            FuncKind::Sqrt,
            vec![Expr::add(vec![
                Expr::int(5),
                Expr::mul(vec![Expr::int(-1), x()]),
            ])],
        ),
    );
    let rm1 = solve(&m1, &Opts::new()).expect("gal_8_185_a should solve");
    assert_eq!(rm1.confidence, Confidence::Proved);

    // gal_8_187_a: sqrt(x^2 + 3x + 6) + sqrt(x + 1) = 2 => x = -1
    let m2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::func(
                FuncKind::Sqrt,
                vec![Expr::add(vec![
                    Expr::pow(x(), Expr::int(2)),
                    Expr::mul(vec![Expr::int(3), x()]),
                    Expr::int(6),
                ])],
            ),
            Expr::func(FuncKind::Sqrt, vec![Expr::add(vec![x(), Expr::int(1)])]),
        ]),
        Expr::int(2),
    );
    let rm2 = solve(&m2, &Opts::new()).expect("gal_8_187_a should solve");
    assert_eq!(rm2.confidence, Confidence::Proved);

    // gal_9_47_a: 9x^2 + 4y^2 + 13 = 12(x + y) => (2/3, 3/2)
    let q1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::mul(vec![Expr::int(9), Expr::pow(x(), Expr::int(2))]),
            Expr::mul(vec![Expr::int(4), Expr::pow(y(), Expr::int(2))]),
            Expr::int(13),
        ]),
        Expr::mul(vec![Expr::int(12), Expr::add(vec![x(), y()])]),
    );
    let rq1 = solve(&q1, &Opts::new()).expect("gal_9_47_a should solve");
    assert_eq!(rq1.confidence, Confidence::Proved);

    // gal_9_48_a: x^2 + 5/2*y^2 + 3xy - y + 1 = 0 => NoSolution (definite > 0)
    let q2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::pow(x(), Expr::int(2)),
            Expr::mul(vec![Expr::rat(5, 2), Expr::pow(y(), Expr::int(2))]),
            Expr::mul(vec![Expr::int(3), x(), y()]),
            Expr::mul(vec![Expr::int(-1), y()]),
            Expr::int(1),
        ]),
        Expr::int(0),
    );
    let rq2 = solve(&q2, &Opts::new()).expect("gal_9_48_a should solve");
    assert_eq!(rq2.confidence, Confidence::Proved);
}
