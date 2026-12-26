#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, AssignRole, CalcKind, CaseSplitKind, Confidence, Constraint, Domain, Endpoint, Expr,
    Obligation, RelOp, SignValue, Step, StepDetail, StepReport, SubProof, SubProofRole,
};
use math_core::verify::{VerificationContext, fixtures, verify_step};
fn x() -> Expr {
    Expr::sym("x")
}
fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn eq(left: Expr, right: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, right)
}
fn sub(left: Expr, right: Expr) -> Expr {
    Expr::add(vec![left, Expr::mul(vec![i(-1), right])])
}
fn run(problem: &Expr, step: &Step, answer: Option<&Answer>, domain: &Domain) -> StepReport {
    let target = problem.free_symbols().into_iter().next();
    let target_vars: Vec<_> = target.iter().cloned().collect();
    let ctx = VerificationContext::new(problem, target.as_ref(), &target_vars, domain, answer);
    verify_step(&ctx, step, 0)
}
fn eq_step(problem: &Expr, detail: StepDetail) -> Step {
    fixtures::conclusion(
        "detail",
        problem.clone(),
        problem.clone(),
        Obligation::EqAddSub,
    )
    .with_detail(detail)
}
fn plain_step(detail: StepDetail) -> Step {
    fixtures::conclusion("detail", i(0), i(0), Obligation::ExprIdentity).with_detail(detail)
}
fn calc_line(kind: CalcKind, lhs: Option<Expr>, chain: Vec<Expr>) -> math_core::ast::CalcLine {
    fixtures::calc_line(kind, lhs, None, chain, Confidence::Proved)
}
fn assign(role: AssignRole, name: &str, value: Expr) -> math_core::ast::CalcLine {
    let lhs = Some(Expr::sym(name));
    fixtures::calc_line(
        CalcKind::Assign { role },
        lhs,
        None,
        vec![value],
        Confidence::Proved,
    )
}
fn factor_proof(root: i64, role: SubProofRole) -> SubProof {
    let problem = eq(sub(x(), i(root)), i(0));
    let step = fixtures::conclusion(
        "root",
        problem.clone(),
        eq(x(), i(root)),
        Obligation::RootIsolation { degree: 1 },
    );
    fixtures::subproof(
        role,
        problem,
        vec![math_core::ast::SymbolId::new("x")],
        Domain::real(),
        vec![step],
        fixtures::root_set(vec![fixtures::root(i(root), 1)]),
        Confidence::Proved,
    )
}
#[test]
fn valid_and_forged_calculation_chains() {
    let problem = eq(x(), i(0));
    let valid = StepDetail::Calculations(vec![calc_line(
        CalcKind::ExprChain,
        None,
        vec![Expr::add(vec![x(), i(1)]), Expr::add(vec![i(1), x()])],
    )]);
    assert!(run(&problem, &eq_step(&problem, valid), None, &Domain::real()).passed());
    let forged = StepDetail::Calculations(vec![calc_line(
        CalcKind::ExprChain,
        None,
        vec![x(), Expr::add(vec![x(), i(1)])],
    )]);
    assert!(!run(&problem, &eq_step(&problem, forged), None, &Domain::real()).passed());
}
#[test]
fn valid_and_forged_poly_coeff_and_vieta() {
    let problem = eq(
        Expr::add(vec![Expr::pow(x(), i(2)), Expr::mul(vec![i(3), x()]), i(2)]),
        i(0),
    );
    let valid = StepDetail::Calculations(vec![
        assign(AssignRole::PolyCoeff { degree: 1 }, "c1", i(3)),
        assign(AssignRole::VietaSum, "s", i(-3)),
        assign(AssignRole::VietaProduct, "p", i(2)),
    ]);
    assert!(run(&problem, &eq_step(&problem, valid), None, &Domain::real()).passed());
    let forged_coeff = assign(AssignRole::PolyCoeff { degree: 1 }, "c1", i(4));
    let detail = StepDetail::Calculations(vec![forged_coeff]);
    assert!(!run(&problem, &eq_step(&problem, detail), None, &Domain::real()).passed());
    let forged_sum = StepDetail::Calculations(vec![assign(AssignRole::VietaSum, "s", i(4))]);
    assert!(
        !run(
            &problem,
            &eq_step(&problem, forged_sum),
            None,
            &Domain::real()
        )
        .passed()
    );
}
#[test]
fn rejects_binding_collisions_and_conflicting_rebinding() {
    let problem = eq(x(), i(0));
    let collision = StepDetail::Calculations(vec![assign(AssignRole::SubExpr, "x", x())]);
    assert!(
        !run(
            &problem,
            &eq_step(&problem, collision),
            None,
            &Domain::real()
        )
        .passed()
    );
    let conflict = StepDetail::Calculations(vec![
        assign(AssignRole::SubExpr, "a", x()),
        assign(AssignRole::SubExpr, "a", i(1)),
    ]);
    assert!(
        !run(
            &problem,
            &eq_step(&problem, conflict),
            None,
            &Domain::real()
        )
        .passed()
    );
}
#[test]
fn domain_guards_must_be_required_and_equivalent() {
    let problem = eq(Expr::pow(x(), i(-1)), i(1));
    let mut domain = Domain::real();
    domain.insert(Constraint::non_zero(x()));
    let valid = StepDetail::DomainGuards(vec![fixtures::domain_guard(
        Constraint::non_zero(x()),
        Vec::new(),
    )]);
    assert!(run(&problem, &eq_step(&problem, valid), None, &domain).passed());
    let unrequired = StepDetail::DomainGuards(vec![fixtures::domain_guard(
        Constraint::non_negative(x()),
        Vec::new(),
    )]);
    assert!(!run(&problem, &eq_step(&problem, unrequired), None, &domain).passed());
    let bad_simplification = StepDetail::DomainGuards(vec![fixtures::domain_guard(
        Constraint::non_zero(x()),
        vec![i(1)],
    )]);
    assert!(
        !run(
            &problem,
            &eq_step(&problem, bad_simplification),
            None,
            &domain
        )
        .passed()
    );
}
#[test]
fn subproof_role_and_body_are_verified() {
    let problem = eq(x(), i(0));
    let passes = |detail| {
        let step = plain_step(detail);
        run(&problem, &step, None, &Domain::real()).passed()
    };
    let good = factor_proof(1, SubProofRole::FactorBranch);
    assert!(passes(StepDetail::SubProof(Box::new(good))));
    let bad = factor_proof(1, SubProofRole::HigherOrderDeriv);
    assert!(!passes(StepDetail::SubProof(Box::new(bad))));
}
fn nested_substeps(levels: usize) -> Step {
    let base = fixtures::conclusion("nested", i(0), i(0), Obligation::ExprIdentity);
    if levels == 0 {
        base
    } else {
        base.with_substeps(vec![nested_substeps(levels - 1)])
    }
}
#[test]
fn recursive_substeps_accept_four_levels_and_reject_five() {
    let step = nested_substeps(4);
    assert!(run(&eq(x(), i(0)), &step, None, &Domain::real()).passed());
    let too_deep = nested_substeps(5);
    assert!(!run(&eq(x(), i(0)), &too_deep, None, &Domain::real()).passed());
}
#[test]
fn subproof_and_substeps_cannot_be_combined() {
    let step = plain_step(StepDetail::SubProof(Box::new(factor_proof(
        1,
        SubProofRole::FactorBranch,
    ))))
    .with_substeps(vec![fixtures::step(
        "sub",
        i(0),
        i(0),
        Obligation::ExprIdentity,
    )]);
    let report = run(&eq(x(), i(0)), &step, None, &Domain::real());
    assert_eq!(
        report.failure,
        Some(math_core::ast::VerifyFailure::InvalidStepDetail(
            "substeps_with_subproof_or_case_split"
        ))
    );
}
#[test]
fn zero_product_checks_factors_multiplicities_and_roots() {
    let problem = eq(Expr::mul(vec![sub(x(), i(1)), sub(x(), i(2))]), i(0));
    let branches = || StepDetail::CaseSplit {
        kind: CaseSplitKind::ZeroProduct {
            multiplicities: vec![1, 1],
        },
        connector: math_core::ast::BranchConnector::Or,
        items: vec![
            fixtures::case_branch(None, Box::new(factor_proof(1, SubProofRole::FactorBranch))),
            fixtures::case_branch(None, Box::new(factor_proof(2, SubProofRole::FactorBranch))),
        ],
    };
    let answer = fixtures::root_set(vec![fixtures::root(i(1), 1), fixtures::root(i(2), 1)]);
    assert!(
        run(
            &problem,
            &eq_step(&problem, branches()),
            Some(&answer),
            &Domain::real()
        )
        .passed()
    );
    let forged = match branches() {
        StepDetail::CaseSplit {
            items, connector, ..
        } => StepDetail::CaseSplit {
            kind: CaseSplitKind::ZeroProduct {
                multiplicities: vec![2, 1],
            },
            connector,
            items,
        },
        other => other,
    };
    assert!(
        !run(
            &problem,
            &eq_step(&problem, forged),
            Some(&answer),
            &Domain::real()
        )
        .passed()
    );
}
#[test]
fn root_checks_compare_verdict_and_evaluations() {
    let problem = eq(Expr::pow(x(), i(2)), i(4));
    let valid = StepDetail::RootChecks(vec![fixtures::root_check(
        i(2),
        Some(i(4)),
        Some(i(4)),
        None,
        math_core::ast::RootVerdict::Valid,
    )]);
    assert!(run(&problem, &plain_step(valid), None, &Domain::real()).passed());
    let forged = StepDetail::RootChecks(vec![fixtures::root_check(
        i(3),
        Some(i(9)),
        Some(i(4)),
        None,
        math_core::ast::RootVerdict::Valid,
    )]);
    assert!(!run(&problem, &plain_step(forged), None, &Domain::real()).passed());
}
#[test]
fn sign_chart_checks_partition_and_signs() {
    let problem = Expr::rel(RelOp::Gt, x(), i(0));
    let point = || fixtures::critical_point(i(0), false, false, 1);
    let intervals = |second_negative: bool| {
        vec![
            fixtures::sign_interval(
                Endpoint::NegInf,
                Endpoint::Finite(i(0)),
                Some(i(-1)),
                Some(i(-1)),
                SignValue::Neg,
                true,
            ),
            fixtures::sign_interval(
                Endpoint::Finite(i(0)),
                Endpoint::PosInf,
                Some(i(1)),
                Some(i(1)),
                if second_negative {
                    SignValue::Neg
                } else {
                    SignValue::Pos
                },
                true,
            ),
        ]
    };
    let valid = || StepDetail::SignChart {
        var: math_core::ast::SymbolId::new("x"),
        points: vec![point()],
        intervals: intervals(false),
    };
    assert!(run(&problem, &plain_step(valid()), None, &Domain::real()).passed());
    let forged = StepDetail::SignChart {
        var: math_core::ast::SymbolId::new("x"),
        points: vec![point()],
        intervals: intervals(true),
    };
    assert!(!run(&problem, &plain_step(forged), None, &Domain::real()).passed());
}

#[test]
fn system_elimination_rechecks_conditional_answers_at_depth() {
    let problem = math_core::to_expr(&math_core::parse_protocol("{a*x=1}").unwrap()).unwrap();
    let opts = math_core::Opts::new().with_target_var(math_core::SymbolId::new("x"));
    let sol = math_core::solve(&problem, &opts).unwrap();
    let mut proof = fixtures::subproof(
        SubProofRole::SystemEliminated,
        problem.clone(),
        sol.target_vars,
        sol.domain,
        sol.steps,
        sol.answer,
        sol.confidence,
    );
    proof.method = sol.method;
    let check = |proof| {
        let step = eq_step(&problem, StepDetail::SubProof(Box::new(proof)));
        run(&problem, &step, None, &Domain::real())
    };
    let good = check(proof.clone());
    assert!(good.passed(), "{good:?}");
    let Answer::Conditional { branches } = &mut proof.answer else {
        unreachable!()
    };
    let root = branches
        .iter_mut()
        .find_map(|b| match b.answer.as_mut() {
            Answer::RootSet { roots, .. } => roots.first_mut(),
            _ => None,
        })
        .expect("nonzero coefficient");
    root.expr = i(17);
    let bad = check(proof);
    assert!(!bad.passed(), "{bad:?}");
    assert!(
        bad.detail_failures
            .iter()
            .any(|f| matches!(f, math_core::VerifyFailure::ParametricBranchInvalid { .. }))
    );
}
