//! Wave 2D regression tests:
//! - 2x2 exponential/logarithmic systems (row-wise algebraic reduction + log-atom maps)
//! - Parametric ray systems with closed equality branch (`gal_6_158_g`)
//! - Union of chained inequality systems (`gal_6_184_a`)
//! - Different-base exp inequalities, nested log root endpoints, and two-base log inequalities.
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

#[test]
fn exp_log_2x2_systems_solve_and_verify() {
    // sk_7_157: log_4(x) + log_4(y) = 1 + log_4(9), x + y - 20 = 0  =>  (2, 18), (18, 2)
    let s1 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::func(FuncKind::Log, vec![x(), Expr::int(4)]),
                Expr::func(FuncKind::Log, vec![y(), Expr::int(4)]),
            ]),
            Expr::add(vec![
                Expr::int(1),
                Expr::func(FuncKind::Log, vec![Expr::int(9), Expr::int(4)]),
            ]),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![x(), y(), Expr::int(-20)]),
            Expr::int(0),
        ),
    ]);
    let sol1 = solve(&s1, &Opts::new()).expect("sk_7_157 should solve");
    assert_eq!(sol1.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &sol1.answer else {
        panic!("expected SolutionTuples, got {:?}", sol1.answer);
    };
    assert_eq!(tuples.len(), 2);

    // sk_7_164: log_2(x) + log_4(y) = 4, log_4(x) + log_2(y) = 5  =>  (4, 16)
    let s2 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::func(FuncKind::Log, vec![x(), Expr::int(2)]),
                Expr::func(FuncKind::Log, vec![y(), Expr::int(4)]),
            ]),
            Expr::int(4),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::func(FuncKind::Log, vec![x(), Expr::int(4)]),
                Expr::func(FuncKind::Log, vec![y(), Expr::int(2)]),
            ]),
            Expr::int(5),
        ),
    ]);
    let sol2 = solve(&s2, &Opts::new()).expect("sk_7_164 should solve");
    assert_eq!(sol2.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &sol2.answer else {
        panic!("expected SolutionTuples, got {:?}", sol2.answer);
    };
    assert_eq!(tuples.len(), 1);
    assert_eq!(tuples[0].get(&SymbolId::new("x")), Some(&Expr::int(4)));
    assert_eq!(tuples[0].get(&SymbolId::new("y")), Some(&Expr::int(16)));

    // sk_7_155: 10^(1 + log10(x+y)) = 50, log10(x-y) + log10(x+y) = 2 - log10(5) => (9/2, 1/2)
    let xpy = Expr::add(vec![x(), y()]);
    let xmy = Expr::add(vec![x(), Expr::mul(vec![Expr::int(-1), y()])]);
    let s3 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::pow(
                Expr::int(10),
                Expr::add(vec![
                    Expr::int(1),
                    Expr::func(FuncKind::Log10, vec![xpy.clone()]),
                ]),
            ),
            Expr::int(50),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::func(FuncKind::Log10, vec![xmy]),
                Expr::func(FuncKind::Log10, vec![xpy]),
            ]),
            Expr::add(vec![
                Expr::int(2),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::func(FuncKind::Log10, vec![Expr::int(5)]),
                ]),
            ]),
        ),
    ]);
    let sol3 = solve(&s3, &Opts::new()).expect("sk_7_155 should solve");
    assert_eq!(sol3.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &sol3.answer else {
        panic!("expected SolutionTuples, got {:?}", sol3.answer);
    };
    assert_eq!(tuples.len(), 1);

    // sk_7_165: 3^y * 9^x = 81, log10((y+x)^2) - log10(x) = 2*log10(3)
    let s4 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::mul(vec![
                Expr::pow(Expr::int(3), y()),
                Expr::pow(Expr::int(9), x()),
            ]),
            Expr::int(81),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::func(
                    FuncKind::Log10,
                    vec![Expr::pow(Expr::add(vec![y(), x()]), Expr::int(2))],
                ),
                Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Log10, vec![x()])]),
            ]),
            Expr::mul(vec![
                Expr::int(2),
                Expr::func(FuncKind::Log10, vec![Expr::int(3)]),
            ]),
        ),
    ]);
    let sol4 = solve(&s4, &Opts::new()).expect("sk_7_165 should solve");
    assert_eq!(sol4.confidence, Confidence::Proved);

    // sk_7_145: 3^(2x) - 2^y = 725, 3^x - 2^(y/2) = 25 => (3, 4)
    let s5 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(Expr::int(3), Expr::mul(vec![Expr::int(2), x()])),
                Expr::mul(vec![Expr::int(-1), Expr::pow(Expr::int(2), y())]),
            ]),
            Expr::int(725),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(Expr::int(3), x()),
                Expr::mul(vec![
                    Expr::int(-1),
                    Expr::pow(Expr::int(2), Expr::mul(vec![Expr::rat(1, 2), y()])),
                ]),
            ]),
            Expr::int(25),
        ),
    ]);
    let sol5 = solve(&s5, &Opts::new()).expect("sk_7_145 should solve");
    assert_eq!(sol5.confidence, Confidence::Proved);

    // sk_7_149: 2^((x+y)/3) + 2^((x+y)/6) = 6, x^2 + 5y^2 = 6xy => (5,1), (3,3)
    let xpy2 = Expr::add(vec![x(), y()]);
    let s6 = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(Expr::int(2), Expr::mul(vec![Expr::rat(1, 3), xpy2.clone()])),
                Expr::pow(Expr::int(2), Expr::mul(vec![Expr::rat(1, 6), xpy2])),
            ]),
            Expr::int(6),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(2)),
                Expr::mul(vec![Expr::int(5), Expr::pow(y(), Expr::int(2))]),
            ]),
            Expr::mul(vec![Expr::int(6), x(), y()]),
        ),
    ]);
    let sol6 = solve(&s6, &Opts::new()).expect("sk_7_149 should solve");
    assert_eq!(sol6.confidence, Confidence::Proved);
}

#[test]
fn param_ray_closed_eq_and_chained_union_ineq_solve() {
    // gal_6_158_g: {x <= a, x >= 2} solved for a
    let sys = Expr::system(vec![
        Expr::rel(RelOp::Le, x(), a()),
        Expr::rel(RelOp::Ge, x(), Expr::int(2)),
    ]);
    let sol = solve(&sys, &Opts::new().with_target_var(SymbolId::new("a")))
        .expect("gal_6_158_g should solve for a");
    assert_eq!(sol.confidence, Confidence::Proved);

    // gal_6_184_a: union_ineq(system(2 < x, x < 5), x <= 2)  =>  (-inf, 5)
    let u = Expr::func_call(
        SymbolId::new("union_ineq"),
        0,
        vec![
            Expr::system(vec![
                Expr::rel(RelOp::Lt, Expr::int(2), x()),
                Expr::rel(RelOp::Lt, x(), Expr::int(5)),
            ]),
            Expr::rel(RelOp::Le, x(), Expr::int(2)),
        ],
    );
    let sol_u = solve(&u, &Opts::new()).expect("chained union_ineq should solve");
    assert_eq!(sol_u.confidence, Confidence::Proved);
    let Answer::IntervalSet { intervals, .. } = &sol_u.answer else {
        panic!("expected IntervalSet, got {:?}", sol_u.answer);
    };
    assert_eq!(intervals.len(), 1);

    // gal_6_179: {x + y = a, 2x + y = 3, x < 0, y > 0} solved for a  =>  (3, +inf)
    let lin_sys = Expr::system(vec![
        Expr::rel(RelOp::Eq, Expr::add(vec![x(), y()]), a()),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![Expr::mul(vec![Expr::int(2), x()]), y()]),
            Expr::int(3),
        ),
        Expr::rel(RelOp::Lt, x(), Expr::int(0)),
        Expr::rel(RelOp::Gt, y(), Expr::int(0)),
    ]);
    let sol_lin = solve(&lin_sys, &Opts::new().with_target_var(SymbolId::new("a")))
        .expect("gal_6_179 should solve for a");
    assert_eq!(sol_lin.confidence, Confidence::Proved);
    let Answer::IntervalSet { intervals: iv2, .. } = &sol_lin.answer else {
        panic!("expected IntervalSet, got {:?}", sol_lin.answer);
    };
    assert_eq!(iv2.len(), 1);
}

#[test]
fn diff_base_exp_and_nested_log_root_ineq_solve() {
    // sk_8_087: (1/2)^(x^2 - 2) > 6  =>  NoSolution
    let eq1 = Expr::rel(
        RelOp::Gt,
        Expr::pow(
            Expr::rat(1, 2),
            Expr::add(vec![Expr::pow(x(), Expr::int(2)), Expr::int(-2)]),
        ),
        Expr::int(6),
    );
    let s1 = solve(&eq1, &Opts::new()).expect("sk_8_087 should solve");
    assert_eq!(s1.confidence, Confidence::Proved);
    assert!(matches!(s1.answer, Answer::NoSolution { .. }));

    // sk_8_040: (2/5)^(x^2 - 1) > (3/5)^(x^2 + 6)
    let eq2 = Expr::rel(
        RelOp::Gt,
        Expr::pow(
            Expr::rat(2, 5),
            Expr::add(vec![Expr::pow(x(), Expr::int(2)), Expr::int(-1)]),
        ),
        Expr::pow(
            Expr::rat(3, 5),
            Expr::add(vec![Expr::pow(x(), Expr::int(2)), Expr::int(6)]),
        ),
    );
    let s2 = solve(&eq2, &Opts::new()).expect("sk_8_040 should solve");
    assert_eq!(s2.confidence, Confidence::Proved);
    assert!(matches!(s2.answer, Answer::IntervalSet { .. }));

    // sk_8_086: log_2(log_{1/3}(log_5(x))) > 0  =>  (1, root(3, 5))
    let eq3 = Expr::rel(
        RelOp::Gt,
        Expr::func(
            FuncKind::Log,
            vec![
                Expr::func(
                    FuncKind::Log,
                    vec![
                        Expr::func(FuncKind::Log, vec![x(), Expr::int(5)]),
                        Expr::rat(1, 3),
                    ],
                ),
                Expr::int(2),
            ],
        ),
        Expr::int(0),
    );
    let s3 = solve(&eq3, &Opts::new()).expect("sk_8_086 should solve");
    assert_eq!(s3.confidence, Confidence::Proved);
    assert!(matches!(s3.answer, Answer::IntervalSet { .. }));

    // sk_8_165: log_{1/5}(x) + log_4(x) > 1
    let eq4 = Expr::rel(
        RelOp::Gt,
        Expr::add(vec![
            Expr::func(FuncKind::Log, vec![x(), Expr::rat(1, 5)]),
            Expr::func(FuncKind::Log, vec![x(), Expr::int(4)]),
        ]),
        Expr::int(1),
    );
    let s4 = solve(&eq4, &Opts::new()).expect("sk_8_165 should solve");
    assert_eq!(s4.confidence, Confidence::Proved);
    assert!(matches!(s4.answer, Answer::IntervalSet { .. }));
    assert!(s4.steps.iter().any(|st| st.detail.is_some()));
}

#[test]
fn general_parametric_quadratic_ineq_and_quad_surd_details() {
    // gal_8_113_a: x^2 - a*x + 3 <= 0  (target: x)
    let p1 = Expr::rel(
        RelOp::Le,
        Expr::add(vec![
            Expr::pow(x(), Expr::int(2)),
            Expr::mul(vec![Expr::int(-1), a(), x()]),
            Expr::int(3),
        ]),
        Expr::int(0),
    );
    let r1 = solve(&p1, &Opts::new().with_target_var(SymbolId::new("x")))
        .expect("gal_8_113_a should solve");
    assert_eq!(r1.confidence, Confidence::Proved);
    assert!(matches!(r1.answer, Answer::Conditional { .. }));

    // gal_8_113_v: a*x^2 + 3*x - 4 >= 0  (target: x)
    let p2 = Expr::rel(
        RelOp::Ge,
        Expr::add(vec![
            Expr::mul(vec![a(), Expr::pow(x(), Expr::int(2))]),
            Expr::mul(vec![Expr::int(3), x()]),
            Expr::int(-4),
        ]),
        Expr::int(0),
    );
    let r2 = solve(&p2, &Opts::new().with_target_var(SymbolId::new("x")))
        .expect("gal_8_113_v should solve");
    assert_eq!(r2.confidence, Confidence::Proved);

    // gal_8_114_a: x^2 - 2*a*x + 2*a^2 - 2*a + 1 > 0  (D = -4*(a-1)^2 <= 0)
    let p3 = Expr::rel(
        RelOp::Gt,
        Expr::add(vec![
            Expr::pow(x(), Expr::int(2)),
            Expr::mul(vec![Expr::int(-2), a(), x()]),
            Expr::mul(vec![Expr::int(2), Expr::pow(a(), Expr::int(2))]),
            Expr::mul(vec![Expr::int(-2), a()]),
            Expr::int(1),
        ]),
        Expr::int(0),
    );
    let r3 = solve(&p3, &Opts::new().with_target_var(SymbolId::new("x")))
        .expect("gal_8_114_a should solve");
    assert_eq!(r3.confidence, Confidence::Proved);

    // gal_5_24_a: x^2 - 3*sqrt(2)*x + 4 = 0  (must have Calculations detail so 0 lints)
    let q = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::pow(x(), Expr::int(2)),
            Expr::mul(vec![
                Expr::int(-3),
                Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]),
                x(),
            ]),
            Expr::int(4),
        ]),
        Expr::int(0),
    );
    let rq = solve(&q, &Opts::new()).expect("gal_5_24_a should solve");
    assert_eq!(rq.confidence, Confidence::Proved);
    assert!(rq.steps.iter().any(|st| st.detail.is_some()));

    // gal_8_112_g: (4 - b^2)*x^2 + 2*(b + 2)*x - 1 > 0  (target: b, lead = -x^2)
    let b = || Expr::Symbol(SymbolId::new("b"));
    let p4 = Expr::rel(
        RelOp::Gt,
        Expr::add(vec![
            Expr::mul(vec![
                Expr::add(vec![
                    Expr::int(4),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(b(), Expr::int(2))]),
                ]),
                Expr::pow(x(), Expr::int(2)),
            ]),
            Expr::mul(vec![Expr::int(2), Expr::add(vec![b(), Expr::int(2)]), x()]),
            Expr::int(-1),
        ]),
        Expr::int(0),
    );
    let r4 = solve(&p4, &Opts::new().with_target_var(SymbolId::new("b")))
        .expect("gal_8_112_g should solve for b");
    assert_eq!(r4.confidence, Confidence::Proved);
}
