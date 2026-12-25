//! Wave 2C regression tests:
//! - Single-prime radical-exponent exponential equations
//! - Power-log equations with irrational/fractional-power `B^t` roots
//! - Extended 2x2 nonlinear systems (QuadSurd linear, isolated subst, 2-atom maps + forgery check)
//! - Projective `(sin, cos)` polynomial & shifted-angle trigonometric equations.
#![allow(clippy::expect_used, clippy::panic, clippy::too_many_lines)]

use math_core::{Answer, Confidence, Expr, FuncKind, Opts, RelOp, SymbolId, solve, verify};

fn x() -> Expr {
    Expr::Symbol(SymbolId::new("x"))
}

fn y() -> Expr {
    Expr::Symbol(SymbolId::new("y"))
}

#[test]
fn single_prime_radical_exponent_exp_eq_solves() {
    // 2^(sqrt(x) + 1) = 8  =>  sqrt(x) + 1 = 3  =>  x = 4
    let eq = Expr::rel(
        RelOp::Eq,
        Expr::pow(
            Expr::int(2),
            Expr::add(vec![Expr::func(FuncKind::Sqrt, vec![x()]), Expr::int(1)]),
        ),
        Expr::int(8),
    );
    let sol = solve(&eq, &Opts::new()).expect("single-prime radical exp should solve");
    assert_eq!(sol.confidence, Confidence::Proved);
    let Answer::RootSet { roots, .. } = &sol.answer else {
        panic!("expected RootSet, got {:?}", sol.answer);
    };
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].expr, Expr::int(4));
}

#[test]
fn power_log_irrational_t_roots_solve() {
    // x^(2 * log_2(x)) = 8  =>  2 t^2 = 3  =>  x = 2^(+-sqrt(6)/2)
    let log2_x = Expr::func(FuncKind::Log, vec![x(), Expr::int(2)]);
    let eq = Expr::rel(
        RelOp::Eq,
        Expr::pow(x(), Expr::mul(vec![Expr::int(2), log2_x])),
        Expr::int(8),
    );
    let sol = solve(&eq, &Opts::new()).expect("power-log irrational t should solve");
    assert_eq!(sol.confidence, Confidence::Proved);
    let Answer::RootSet { roots, .. } = &sol.answer else {
        panic!("expected RootSet, got {:?}", sol.answer);
    };
    assert_eq!(roots.len(), 2, "got roots {:?}", roots);
}

#[test]
fn surd_linear_2x2_system_solves() {
    // sqrt(2)*x + y = 3, x - sqrt(2)*y = 1
    let s2 = Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
    let eq1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![Expr::mul(vec![s2.clone(), x()]), y()]),
        Expr::int(3),
    );
    let eq2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![x(), Expr::mul(vec![Expr::int(-1), s2, y()])]),
        Expr::int(1),
    );
    let sys = Expr::system(vec![eq1, eq2]);
    let sol = solve(&sys, &Opts::new()).expect("surd linear 2x2 should solve");
    assert_eq!(sol.confidence, Confidence::Proved);
    match &sol.answer {
        Answer::SolutionTuples { tuples, .. } => assert_eq!(tuples.len(), 1),
        Answer::SystemSolution { assignments, .. } => assert_eq!(assignments.len(), 2),
        other => panic!("expected system solution, got {:?}", other),
    }
}

#[test]
fn isolated_subst_and_forgery_rejection() {
    // y - sqrt(x) = 1, x + y = 7  =>  x + sqrt(x) + 1 = 7  =>  x = 4, y = 3
    let eq1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            y(),
            Expr::mul(vec![Expr::int(-1), Expr::func(FuncKind::Sqrt, vec![x()])]),
        ]),
        Expr::int(1),
    );
    let eq2 = Expr::rel(RelOp::Eq, Expr::add(vec![x(), y()]), Expr::int(7));
    let sys = Expr::system(vec![eq1, eq2]);
    let sol = solve(&sys, &Opts::new()).expect("isolated subst 2x2 should solve");
    assert_eq!(sol.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &sol.answer else {
        panic!("expected SolutionTuples, got {:?}", sol.answer);
    };
    assert_eq!(tuples.len(), 1);
    assert_eq!(tuples[0].get(&SymbolId::new("x")), Some(&Expr::int(4)));
    assert_eq!(tuples[0].get(&SymbolId::new("y")), Some(&Expr::int(3)));

    // Forgery test: removing the SubProof step must fail verification!
    let mut forged = sol.clone();
    forged
        .steps
        .retain(|s| s.rule.as_str() != "system_nonlinear_solve_reduced");
    assert!(
        !verify(&forged).passed(),
        "forged nonlinear system skipping SubProof must be rejected"
    );
}

#[test]
fn two_atom_recip_power_radical_systems_solve() {
    // Recip: 1/x + 1/y = 5/6, 1/x - 1/y = 1/6  =>  x = 2, y = 3
    let recip = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(-1)),
                Expr::pow(y(), Expr::int(-1)),
            ]),
            Expr::rat(5, 6),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(-1)),
                Expr::mul(vec![Expr::int(-1), Expr::pow(y(), Expr::int(-1))]),
            ]),
            Expr::rat(1, 6),
        ),
    ]);
    let s1 = solve(&recip, &Opts::new()).expect("recip system should solve");
    assert_eq!(s1.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &s1.answer else {
        panic!("expected SolutionTuples, got {:?}", s1.answer);
    };
    assert_eq!(tuples.len(), 1);
    assert_eq!(tuples[0].get(&SymbolId::new("x")), Some(&Expr::int(2)));
    assert_eq!(tuples[0].get(&SymbolId::new("y")), Some(&Expr::int(3)));

    // Power: x^3 + y^3 = 9, x^3 - y^3 = 7  =>  x = 2, y = 1
    let pow_sys = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(3)),
                Expr::pow(y(), Expr::int(3)),
            ]),
            Expr::int(9),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(3)),
                Expr::mul(vec![Expr::int(-1), Expr::pow(y(), Expr::int(3))]),
            ]),
            Expr::int(7),
        ),
    ]);
    let s2 = solve(&pow_sys, &Opts::new()).expect("power system should solve");
    assert_eq!(s2.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &s2.answer else {
        panic!("expected SolutionTuples, got {:?}", s2.answer);
    };
    assert_eq!(tuples.len(), 1);
    assert_eq!(tuples[0].get(&SymbolId::new("x")), Some(&Expr::int(2)));
    assert_eq!(tuples[0].get(&SymbolId::new("y")), Some(&Expr::int(1)));

    // Radicals: sqrt(x+y) + sqrt(x-y) = 5, sqrt(x+y) - sqrt(x-y) = 1  =>  x = 13/2, y = 5/2
    let r1 = Expr::func(FuncKind::Sqrt, vec![Expr::add(vec![x(), y()])]);
    let r2 = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![x(), Expr::mul(vec![Expr::int(-1), y()])])],
    );
    let rad_sys = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![r1.clone(), r2.clone()]),
            Expr::int(5),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![r1, Expr::mul(vec![Expr::int(-1), r2])]),
            Expr::int(1),
        ),
    ]);
    let s3 = solve(&rad_sys, &Opts::new()).expect("radical pair system should solve");
    assert_eq!(s3.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &s3.answer else {
        panic!("expected SolutionTuples, got {:?}", s3.answer);
    };
    assert_eq!(tuples.len(), 1);
    assert_eq!(tuples[0].get(&SymbolId::new("x")), Some(&Expr::rat(13, 2)));
    assert_eq!(tuples[0].get(&SymbolId::new("y")), Some(&Expr::rat(5, 2)));

    // 8-tuple symmetric power system (sk_2_196): x^4 + y^4 = 17, x^2 + y^2 = 5
    let oct = Expr::system(vec![
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(4)),
                Expr::pow(y(), Expr::int(4)),
            ]),
            Expr::int(17),
        ),
        Expr::rel(
            RelOp::Eq,
            Expr::add(vec![
                Expr::pow(x(), Expr::int(2)),
                Expr::pow(y(), Expr::int(2)),
            ]),
            Expr::int(5),
        ),
    ]);
    let s4 = solve(&oct, &Opts::new()).expect("8-tuple power system should solve");
    assert_eq!(s4.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &s4.answer else {
        panic!("expected SolutionTuples, got {:?}", s4.answer);
    };
    assert_eq!(tuples.len(), 8);

    // Reciprocal symmetric system (sk_2_077): x^-1 + y^-1 = 5, x^-2 + y^-2 = 13
    let rsym = Expr::system(vec![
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
    let s5 = solve(&rsym, &Opts::new()).expect("recip symmetric system should solve");
    assert_eq!(s5.confidence, Confidence::Proved);
    let Answer::SolutionTuples { tuples, .. } = &s5.answer else {
        panic!("expected SolutionTuples, got {:?}", s5.answer);
    };
    assert_eq!(tuples.len(), 2);
}

#[test]
fn trig_sc_poly_and_shifted_harmonic_solve() {
    // 6*cot^2(x) - 2*cos^2(x) = 3  (sk_5_088)
    let cot_x = Expr::func(FuncKind::Cot, vec![x()]);
    let cos_x = Expr::func(FuncKind::Cos, vec![x()]);
    let eq1 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::mul(vec![Expr::int(6), Expr::pow(cot_x, Expr::int(2))]),
            Expr::mul(vec![Expr::int(-2), Expr::pow(cos_x.clone(), Expr::int(2))]),
        ]),
        Expr::int(3),
    );
    let s1 = solve(&eq1, &Opts::new()).expect("6*cot^2(x) - 2*cos^2(x) = 3 should solve");
    assert_eq!(s1.confidence, Confidence::Proved);
    assert!(matches!(s1.answer, Answer::PeriodicSet { .. }));

    // tan(3x/2) - tan(x/2) = 2*sin(x)  (sk_5_189)
    let eq2 = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![
            Expr::func(FuncKind::Tan, vec![Expr::mul(vec![Expr::rat(3, 2), x()])]),
            Expr::mul(vec![
                Expr::int(-1),
                Expr::func(FuncKind::Tan, vec![Expr::mul(vec![Expr::rat(1, 2), x()])]),
            ]),
        ]),
        Expr::mul(vec![Expr::int(2), Expr::func(FuncKind::Sin, vec![x()])]),
    );
    let s2 = solve(&eq2, &Opts::new()).expect("tan(3x/2) - tan(x/2) = 2*sin(x) should solve");
    assert_eq!(s2.confidence, Confidence::Proved);
    let Answer::PeriodicSet { families, .. } = &s2.answer else {
        panic!("expected PeriodicSet, got {:?}", s2.answer);
    };
    assert!(
        families.len() >= 3,
        "expected sin(x/2)=0 and +-acos families, got {:?}",
        families
    );

    // cos(x+1)*sin(2*(x+1)) = cos(3*(x+1))*sin(4*(x+1))  (sk_5_067)
    let xp1 = Expr::add(vec![x(), Expr::int(1)]);
    let eq3 = Expr::rel(
        RelOp::Eq,
        Expr::mul(vec![
            Expr::func(FuncKind::Cos, vec![xp1.clone()]),
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![Expr::int(2), xp1.clone()])],
            ),
        ]),
        Expr::mul(vec![
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![Expr::int(3), xp1.clone()])],
            ),
            Expr::func(FuncKind::Sin, vec![Expr::mul(vec![Expr::int(4), xp1])]),
        ]),
    );
    let s3 = solve(&eq3, &Opts::new()).expect("shifted harmonic should solve");
    assert_eq!(s3.confidence, Confidence::Proved);
    assert!(matches!(s3.answer, Answer::PeriodicSet { .. }));
}
