//! Wave 3 calculus integration tests: dominant asymptotic limits (symbolic, abs,
//! divergent), ExpLog `0^0`/`inf^0` limits, reciprocal `1/x` limits, `0*inf`/`inf/inf` L'Hopital,
//! second-order implicit derivatives, point `asin`, and definite/indefinite integral extensions.
#![forbid(unsafe_code)]
#![allow(clippy::expect_used)]

use math_core::{
    Answer, Confidence, DivergenceKind, Expr, FuncKind, LimitDir, MathConst, Opts, RelOp, SymbolId,
    solve_with_report,
};

fn solve_proved(expr: &Expr) -> Answer {
    let (sol, rep) = solve_with_report(expr, &Opts::default()).expect("expected solution");
    assert!(rep.passed(), "verification failed: {:?}", rep);
    assert_eq!(
        sol.confidence,
        Confidence::Proved,
        "expected Proved: {sol:?}"
    );
    sol.answer
}

#[test]
fn solves_symbolic_and_abs_dominant_limits() {
    let (x, n, a, inf) = (
        Expr::sym("x"),
        Expr::sym("n"),
        Expr::sym("a"),
        Expr::infinity(),
    );
    let l1 = Expr::limit(
        Expr::add(vec![
            Expr::func(
                FuncKind::Sqrt,
                vec![Expr::add(vec![
                    x.clone(),
                    Expr::mul(vec![Expr::int(-1), a.clone()]),
                ])],
            ),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Sqrt, vec![x.clone()]),
            ]),
        ]),
        Some(SymbolId::new("x")),
        inf.clone(),
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&l1), Answer::Expr(Expr::int(0)));

    let l2 = Expr::limit(
        Expr::mul(vec![
            Expr::func(FuncKind::Sqrt, vec![n.clone()]),
            Expr::add(vec![
                Expr::func(FuncKind::Sqrt, vec![Expr::add(vec![n.clone(), a])]),
                Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Sqrt, vec![n])]),
            ]),
        ]),
        Some(SymbolId::new("n")),
        inf.clone(),
        LimitDir::Both,
    );
    assert!(matches!(solve_proved(&l2), Answer::Expr(_)));

    let l3 = Expr::limit(
        Expr::mul(vec![
            Expr::add(vec![
                Expr::func(
                    FuncKind::Sqrt,
                    vec![Expr::add(vec![
                        Expr::pow(x.clone(), Expr::int(2)),
                        Expr::mul(vec![Expr::int(3), x.clone()]),
                        Expr::int(5),
                    ])],
                ),
                Expr::func(FuncKind::Abs, vec![x.clone()]),
            ]),
            Expr::pow(x, Expr::int(-1)),
        ]),
        Some(SymbolId::new("x")),
        inf,
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&l3), Answer::Expr(Expr::int(2)));
}

#[test]
fn solves_divergent_dominant_and_recip_conjugate_limits() {
    let (x, n, inf) = (Expr::sym("x"), Expr::sym("n"), Expr::infinity());
    let l4 = Expr::limit(
        Expr::mul(vec![
            Expr::func(
                FuncKind::Root,
                vec![
                    Expr::int(3),
                    Expr::add(vec![
                        Expr::pow(n.clone(), Expr::int(4)),
                        Expr::mul(vec![Expr::int(3), n.clone()]),
                        Expr::int(1),
                    ]),
                ],
            ),
            Expr::pow(Expr::add(vec![n.clone(), Expr::int(-1)]), Expr::int(-1)),
        ]),
        Some(SymbolId::new("n")),
        inf.clone(),
        LimitDir::Both,
    );
    assert_eq!(
        solve_proved(&l4),
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );

    let l5 = Expr::limit(
        Expr::mul(vec![
            Expr::pow(Expr::int(2), x.clone()),
            Expr::pow(x, Expr::int(-10)),
        ]),
        Some(SymbolId::new("x")),
        inf.clone(),
        LimitDir::Both,
    );
    assert_eq!(
        solve_proved(&l5),
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
}

#[test]
fn solves_recip_conjugate_limit() {
    let (n, inf) = (Expr::sym("n"), Expr::infinity());
    let recip_conj = Expr::limit(
        Expr::pow(
            Expr::add(vec![
                Expr::func(
                    FuncKind::Sqrt,
                    vec![Expr::add(vec![
                        Expr::pow(n.clone(), Expr::int(2)),
                        Expr::int(1),
                    ])],
                ),
                Expr::mul(vec![Expr::int(-1), n]),
            ]),
            Expr::int(-1),
        ),
        Some(SymbolId::new("n")),
        inf,
        LimitDir::Both,
    );
    assert_eq!(
        solve_proved(&recip_conj),
        Answer::Diverges {
            kind: DivergenceKind::PosInfinity
        }
    );
}

#[test]
fn solves_exp_log_zero_pow_and_inf_pow_limits() {
    let x = Expr::sym("x");
    let l1 = Expr::limit(
        Expr::mul(vec![x.clone(), Expr::ln(x.clone())]),
        Some(SymbolId::new("x")),
        Expr::int(0),
        LimitDir::Right,
    );
    assert_eq!(solve_proved(&l1), Answer::Expr(Expr::int(0)));

    let l2 = Expr::limit(
        Expr::pow(x.clone(), x.clone()),
        Some(SymbolId::new("x")),
        Expr::int(0),
        LimitDir::Right,
    );
    assert_eq!(solve_proved(&l2), Answer::Expr(Expr::int(1)));

    let l3 = Expr::limit(
        Expr::pow(x.clone(), Expr::func(FuncKind::Sin, vec![x.clone()])),
        Some(SymbolId::new("x")),
        Expr::int(0),
        LimitDir::Right,
    );
    assert_eq!(solve_proved(&l3), Answer::Expr(Expr::int(1)));

    let l4 = Expr::limit(
        Expr::pow(x.clone(), Expr::pow(x, Expr::int(-1))),
        Some(SymbolId::new("x")),
        Expr::infinity(),
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&l4), Answer::Expr(Expr::int(1)));
}

#[test]
fn solves_one_sided_lhopital_limits() {
    let x = Expr::sym("x");
    let l5 = Expr::limit(
        Expr::mul(vec![
            Expr::ln(x.clone()),
            Expr::pow(
                Expr::add(vec![
                    Expr::int(1),
                    Expr::mul(vec![
                        Expr::int(2),
                        Expr::ln(Expr::func(FuncKind::Sin, vec![x.clone()])),
                    ]),
                ]),
                Expr::int(-1),
            ),
        ]),
        Some(SymbolId::new("x")),
        Expr::int(0),
        LimitDir::Right,
    );
    assert_eq!(solve_proved(&l5), Answer::Expr(Expr::rat(1, 2)));

    let l6 = Expr::limit(
        Expr::mul(vec![
            Expr::ln(Expr::add(vec![
                Expr::int(1),
                Expr::pow(Expr::Const(MathConst::E), x.clone()),
            ])),
            Expr::pow(Expr::add(vec![Expr::int(1), x]), Expr::int(-1)),
        ]),
        Some(SymbolId::new("x")),
        Expr::infinity(),
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&l6), Answer::Expr(Expr::int(1)));
}

#[test]
fn solves_reciprocal_inf_and_atan_exp_limits() {
    let (n, pi) = (Expr::sym("n"), Expr::Const(MathConst::Pi));
    let l7 = Expr::limit(
        Expr::mul(vec![
            Expr::int(2),
            n.clone(),
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![pi.clone(), Expr::pow(n, Expr::int(-1))])],
            ),
        ]),
        Some(SymbolId::new("n")),
        Expr::infinity(),
        LimitDir::Both,
    );
    assert!(matches!(solve_proved(&l7), Answer::Expr(_)));

    let l8 = Expr::limit(
        Expr::mul(vec![
            Expr::add(vec![
                pi,
                Expr::mul(vec![
                    Expr::int(-2),
                    Expr::func(FuncKind::Atan, vec![Expr::sym("x")]),
                ]),
            ]),
            Expr::pow(
                Expr::add(vec![
                    Expr::pow(
                        Expr::Const(MathConst::E),
                        Expr::mul(vec![Expr::int(3), Expr::pow(Expr::sym("x"), Expr::int(-1))]),
                    ),
                    Expr::int(-1),
                ]),
                Expr::int(-1),
            ),
        ]),
        Some(SymbolId::new("x")),
        Expr::infinity(),
        LimitDir::Both,
    );
    assert_eq!(solve_proved(&l8), Answer::Expr(Expr::rat(2, 3)));
}

#[test]
fn solves_second_order_implicit_and_point_asin_derivatives() {
    let (x, y, a) = (Expr::sym("x"), Expr::sym("y"), Expr::sym("a"));
    let eval_asin = Expr::func_call(
        SymbolId::new("eval_at"),
        0,
        vec![
            Expr::deriv(
                Expr::func(
                    FuncKind::Asin,
                    vec![Expr::mul(vec![x.clone(), Expr::rat(1, 3)])],
                ),
                Some(SymbolId::new("x")),
                1,
            ),
            x.clone(),
            Expr::int(0),
        ],
    );
    assert_eq!(solve_proved(&eval_asin), Answer::Expr(Expr::rat(1, 3)));

    let imp1 = Expr::deriv(
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x.clone(), Expr::int(2)),
                Expr::pow(y.clone(), Expr::int(2)),
            ]),
            Expr::pow(a, Expr::int(2)),
        ),
        Some(SymbolId::new("x")),
        2,
    );
    assert!(matches!(solve_proved(&imp1), Answer::Expr(_)));

    let imp2 = Expr::deriv(
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x, Expr::int(3)),
                Expr::mul(vec![Expr::int(-1), Expr::pow(y, Expr::int(3))]),
            ]),
            Expr::int(1),
        ),
        Some(SymbolId::new("x")),
        2,
    );
    assert!(matches!(solve_proved(&imp2), Answer::Expr(_)));
}

#[test]
fn solves_embedded_and_trig_usub_definite_integrals() {
    let (x, pi) = (Expr::sym("x"), Expr::Const(MathConst::Pi));
    let d1 = Expr::mul(vec![
        Expr::int(2),
        pi.clone(),
        Expr::integral(
            Expr::ln(x.clone()),
            Some(SymbolId::new("x")),
            Some((Expr::int(1), Expr::Const(MathConst::E))),
        ),
    ]);
    assert_eq!(
        solve_proved(&d1),
        Answer::Expr(Expr::mul(vec![Expr::int(2), pi.clone()]))
    );

    let d2 = Expr::integral(
        Expr::mul(vec![
            Expr::func(FuncKind::Cos, vec![x.clone()]),
            Expr::pow(
                Expr::add(vec![
                    Expr::int(2),
                    Expr::mul(vec![
                        Expr::int(-1),
                        Expr::func(FuncKind::Sin, vec![x.clone()]),
                    ]),
                ]),
                Expr::int(-1),
            ),
        ]),
        Some(SymbolId::new("x")),
        Some((
            Expr::mul(vec![Expr::rat(1, 6), pi.clone()]),
            Expr::mul(vec![Expr::rat(1, 2), pi.clone()]),
        )),
    );
    assert_eq!(solve_proved(&d2), Answer::Expr(Expr::ln(Expr::rat(3, 2))));

    let d3 = Expr::integral(
        Expr::mul(vec![
            Expr::func(
                FuncKind::Sqrt,
                vec![Expr::add(vec![
                    Expr::func(FuncKind::Sin, vec![x.clone()]),
                    Expr::int(1),
                ])],
            ),
            Expr::func(FuncKind::Cos, vec![x]),
        ]),
        Some(SymbolId::new("x")),
        Some((Expr::int(0), Expr::mul(vec![Expr::rat(1, 2), pi]))),
    );
    assert!(matches!(solve_proved(&d3), Answer::Expr(_)));
}

#[test]
fn solves_sqrt_exp_and_trig_combine_integrals() {
    let (x, alpha) = (Expr::sym("x"), Expr::sym("α"));
    let int_sqrt_e = Expr::integral(
        Expr::func(
            FuncKind::Sqrt,
            vec![Expr::pow(Expr::Const(MathConst::E), x.clone())],
        ),
        Some(SymbolId::new("x")),
        None,
    );
    assert!(matches!(
        solve_proved(&int_sqrt_e),
        Answer::Antiderivative { .. }
    ));

    let apx = Expr::add(vec![alpha.clone(), x.clone()]);
    let amx = Expr::add(vec![alpha, Expr::mul(vec![Expr::int(-1), x.clone()])]);
    let i1 = Expr::integral(
        Expr::add(vec![
            Expr::mul(vec![
                Expr::func(FuncKind::Cos, vec![apx.clone()]),
                Expr::func(FuncKind::Cos, vec![amx.clone()]),
            ]),
            Expr::mul(vec![
                Expr::func(FuncKind::Sin, vec![apx]),
                Expr::func(FuncKind::Sin, vec![amx]),
            ]),
        ]),
        Some(SymbolId::new("x")),
        None,
    );
    assert!(matches!(solve_proved(&i1), Answer::Antiderivative { .. }));
}

#[test]
fn solves_diff_of_squares_and_split_usub_integrals() {
    let (x, a, b) = (Expr::sym("x"), Expr::sym("a"), Expr::sym("b"));
    let i4 = Expr::integral(
        Expr::mul(vec![
            x.clone(),
            Expr::pow(
                Expr::add(vec![
                    Expr::mul(vec![
                        Expr::pow(a, Expr::int(2)),
                        Expr::pow(x.clone(), Expr::int(4)),
                    ]),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(b, Expr::int(2))]),
                ]),
                Expr::int(-1),
            ),
        ]),
        Some(SymbolId::new("x")),
        None,
    );
    assert!(matches!(solve_proved(&i4), Answer::Antiderivative { .. }));

    let i5 = Expr::integral(
        Expr::mul(vec![
            Expr::add(vec![
                Expr::pow(
                    Expr::Const(MathConst::E),
                    Expr::func(FuncKind::Asin, vec![x.clone()]),
                ),
                x.clone(),
                Expr::int(1),
            ]),
            Expr::pow(
                Expr::func(
                    FuncKind::Sqrt,
                    vec![Expr::add(vec![
                        Expr::int(1),
                        Expr::mul(vec![Expr::int(-1), Expr::pow(x, Expr::int(2))]),
                    ])],
                ),
                Expr::int(-1),
            ),
        ]),
        Some(SymbolId::new("x")),
        None,
    );
    assert!(matches!(solve_proved(&i5), Answer::Antiderivative { .. }));
}

#[test]
fn wave3_limit_regressions_never_verif_fail() {
    use math_core::{Unsupported, parse_protocol, to_expr_for_solve};
    for proto in [
        "{lim({x},{\\infty},{x*(a^(frac({1},{x}))-1)})}",
        "{lim({x},{0},{frac({ln({sin({a x})})},{ln({sin({b x})})})})}",
        "{lim({x},{frac({\\pi},{2})},{frac({x},{cot({x})})-frac({\\pi},{2 cos({x})})})}",
    ] {
        let node = parse_protocol(proto).expect("parse");
        let expr = to_expr_for_solve(&node).expect("to_expr");
        let res = solve_with_report(&expr, &Opts::default());
        assert!(
            !matches!(res, Err(Unsupported::VerificationFailed { .. })),
            "unexpected VerificationFailed for {proto}: {res:?}"
        );
        if let Ok((sol, rep)) = res {
            assert!(rep.passed(), "verify failed for {proto}: {rep:?}");
            if proto.contains("cot") {
                assert_eq!(sol.answer, Answer::Expr(Expr::int(-1)), "{proto}");
            }
        }
    }
}
