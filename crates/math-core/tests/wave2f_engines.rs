//! Wave 2F integration tests: multi-abs equations, constant-lead parametric
//! linear inequalities, sqrt-base & algebraic-term log reductions, and factored
//! log-exponent exponential substitutions.
#![forbid(unsafe_code)]
#![allow(clippy::expect_used)]

use math_core::{Answer, Expr, FuncKind, Opts, RelOp, SymbolId, solve_with_report};

fn solve_ok(expr: &Expr, opts: &Opts) -> Answer {
    let (sol, rep) = solve_with_report(expr, opts).expect("expected verified solution");
    assert!(rep.passed(), "verification failed: {:?}", rep);
    sol.answer
}

#[test]
fn solves_two_abs_polynomial_and_rational_equations() {
    let x = Expr::sym("x");
    // |3x^2 - 6x - 1| = 2|3 - x|
    let lhs = Expr::func(
        FuncKind::Abs,
        vec![Expr::add(vec![
            Expr::mul(vec![Expr::int(3), Expr::pow(x.clone(), Expr::int(2))]),
            Expr::mul(vec![Expr::int(-6), x.clone()]),
            Expr::int(-1),
        ])],
    );
    let rhs = Expr::mul(vec![
        Expr::int(2),
        Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![
                Expr::int(3),
                Expr::mul(vec![Expr::int(-1), x.clone()]),
            ])],
        ),
    ]);
    let ans = solve_ok(&Expr::rel(RelOp::Eq, lhs, rhs), &Opts::default());
    assert!(matches!(ans, Answer::RootSet { roots, .. } if roots.len() == 4));

    // (|x + 2| - 3) / (|x| - 1) = 3  (finite roots)
    let num = Expr::add(vec![
        Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![x.clone(), Expr::int(2)])],
        ),
        Expr::int(-3),
    ]);
    let den = Expr::add(vec![
        Expr::func(FuncKind::Abs, vec![x.clone()]),
        Expr::int(-1),
    ]);
    let rat_eq = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]),
        Expr::int(3),
    );
    let ans2 = solve_ok(&rat_eq, &Opts::default());
    assert!(matches!(ans2, Answer::RootSet { roots, .. } if !roots.is_empty()));
}

#[test]
fn solves_constant_lead_parametric_linear_inequality() {
    let x = Expr::sym("x");
    let a = Expr::sym("a");
    // (x - 2)^2 > a for target a
    let ineq = Expr::rel(
        RelOp::Gt,
        Expr::pow(Expr::add(vec![x, Expr::int(-2)]), Expr::int(2)),
        a,
    );
    let opts = Opts::new().with_target_var(SymbolId::new("a"));
    let ans = solve_ok(&ineq, &opts);
    assert!(matches!(ans, Answer::IntervalSet { .. }));
}

#[test]
fn solves_sqrt_base_and_algebraic_term_log_equations() {
    let x = Expr::sym("x");
    // log_{sqrt(5)}(4^x - 6) - log_{sqrt(5)}(2^x - 2) = 2
    let b = Expr::func(FuncKind::Sqrt, vec![Expr::int(5)]);
    let eq1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::func(
                FuncKind::Log,
                vec![
                    Expr::add(vec![Expr::pow(Expr::int(4), x.clone()), Expr::int(-6)]),
                    b.clone(),
                ],
            ),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(
                    FuncKind::Log,
                    vec![
                        Expr::add(vec![Expr::pow(Expr::int(2), x.clone()), Expr::int(-2)]),
                        b,
                    ],
                ),
            ]),
        ]),
        Expr::int(2),
    );
    let ans1 = solve_ok(&eq1, &Opts::default());
    assert!(matches!(ans1, Answer::RootSet { roots, .. } if roots.len() == 1));

    // log_2(4^x + 4) = x + log_2(2^(x+1) - 3)
    let eq2 = Expr::rel(
        RelOp::Eq,
        Expr::func(
            FuncKind::Log,
            vec![
                Expr::add(vec![Expr::pow(Expr::int(4), x.clone()), Expr::int(4)]),
                Expr::int(2),
            ],
        ),
        Expr::add(vec![
            x.clone(),
            Expr::func(
                FuncKind::Log,
                vec![
                    Expr::add(vec![
                        Expr::pow(Expr::int(2), Expr::add(vec![x.clone(), Expr::int(1)])),
                        Expr::int(-3),
                    ]),
                    Expr::int(2),
                ],
            ),
        ]),
    );
    let ans2 = solve_ok(&eq2, &Opts::default());
    assert!(matches!(ans2, Answer::RootSet { roots, .. } if roots.len() == 1));
}

#[test]
fn solves_factored_log_exponent_exp_subst() {
    let x = Expr::sym("x");
    // 27^(log10(x)) - 7*9^(log10(x)) - 21*3^(log10(x)) + 27 = 0
    let lx = Expr::func(FuncKind::Log10, vec![x]);
    let eq3 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::pow(Expr::int(27), lx.clone()),
            Expr::mul(vec![Expr::int(-7), Expr::pow(Expr::int(9), lx.clone())]),
            Expr::mul(vec![Expr::int(-21), Expr::pow(Expr::int(3), lx)]),
            Expr::int(27),
        ]),
        Expr::int(0),
    );
    let ans3 = solve_ok(&eq3, &Opts::default());
    assert!(matches!(ans3, Answer::RootSet { roots, .. } if roots.len() == 2));
}

#[test]
fn solves_parametric_linear_abs_inequalities() {
    let x = Expr::sym("x");
    let a = Expr::sym("a");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    // |x - 3| < a
    let q1 = Expr::rel(
        RelOp::Lt,
        Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![x.clone(), Expr::int(-3)])],
        ),
        a.clone(),
    );
    assert!(
        matches!(solve_ok(&q1, &opts), Answer::Conditional { branches } if branches.len() == 2)
    );
    // |x - 2| <= a
    let q2 = Expr::rel(
        RelOp::Le,
        Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![x.clone(), Expr::int(-2)])],
        ),
        a.clone(),
    );
    assert!(
        matches!(solve_ok(&q2, &opts), Answer::Conditional { branches } if branches.len() == 3)
    );
    // |3 - 2x| >= a
    let q3 = Expr::rel(
        RelOp::Ge,
        Expr::func(
            FuncKind::Abs,
            vec![Expr::add(vec![
                Expr::int(3),
                Expr::mul(vec![Expr::int(-2), x.clone()]),
            ])],
        ),
        a.clone(),
    );
    assert!(
        matches!(solve_ok(&q3, &opts), Answer::Conditional { branches } if branches.len() == 2)
    );
    // a|x| - 1 < 0
    let q4 = Expr::rel(
        RelOp::Lt,
        Expr::add(vec![
            Expr::mul(vec![a, Expr::func(FuncKind::Abs, vec![x])]),
            Expr::int(-1),
        ]),
        Expr::int(0),
    );
    assert!(
        matches!(solve_ok(&q4, &opts), Answer::Conditional { branches } if branches.len() == 3)
    );
}

#[test]
fn solves_quarter_pi_squared_trig_equation() {
    let x = Expr::sym("x");
    let pi = Expr::Const(math_core::MathConst::Pi);
    // cot(x) = (sin^2(x) - 2*sin^2(pi/4 - x)) / (cos^2(x) + 2*cos^2(pi/4 + x))
    let qpi = Expr::mul(vec![Expr::rat(1, 4), pi]);
    let s_shift = Expr::pow(
        Expr::func(
            FuncKind::Sin,
            vec![Expr::add(vec![
                qpi.clone(),
                Expr::mul(vec![Expr::int(-1), x.clone()]),
            ])],
        ),
        Expr::int(2),
    );
    let c_shift = Expr::pow(
        Expr::func(FuncKind::Cos, vec![Expr::add(vec![qpi, x.clone()])]),
        Expr::int(2),
    );
    let num = Expr::add(vec![
        Expr::pow(Expr::func(FuncKind::Sin, vec![x.clone()]), Expr::int(2)),
        Expr::mul(vec![Expr::int(-2), s_shift]),
    ]);
    let den = Expr::add(vec![
        Expr::pow(Expr::func(FuncKind::Cos, vec![x.clone()]), Expr::int(2)),
        Expr::mul(vec![Expr::int(2), c_shift]),
    ]);
    let eq = Expr::rel(
        RelOp::Eq,
        Expr::func(FuncKind::Cot, vec![x]),
        Expr::mul(vec![num, Expr::pow(den, Expr::int(-1))]),
    );
    assert!(matches!(
        solve_ok(&eq, &Opts::default()),
        Answer::PeriodicSet { .. }
    ));
}
