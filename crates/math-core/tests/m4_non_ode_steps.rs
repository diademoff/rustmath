//! Multi-step M4 derivations for complex, combinatorics, series, conics and
//! function analysis, each independently verified.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, Confidence, ConicKind, Expr, FuncKind, MathConst, MethodId, Obligation, Opts, Solution,
    StepDetail, StepKind, SubProofRole, SymbolId,
};
use math_core::{solve, verify};

fn i(value: i64) -> Expr {
    Expr::int(value)
}
fn sym(name: &str) -> Expr {
    Expr::Symbol(SymbolId::new(name))
}
fn ii() -> Expr {
    Expr::constant(MathConst::I)
}
fn inf() -> Expr {
    Expr::infinity()
}
fn forced(method: MethodId) -> Opts {
    Opts::new().with_method(method)
}
fn solved(problem: &Expr, opts: &Opts) -> Solution {
    let solution = solve(problem, opts).unwrap();
    assert!(verify(&solution).passed(), "verify failed for {problem}");
    assert_eq!(solution.confidence, Confidence::Proved, "{problem}");
    for step in &solution.steps {
        assert!(
            !(step.kind == StepKind::Transform
                && step.before.to_string() == step.after.to_string()),
            "visual no-op transform for {problem}"
        );
    }
    solution
}
fn expr_answer(solution: &Solution) -> Expr {
    match &solution.answer {
        Answer::Expr(value) => value.clone(),
        other => panic!("expected expression answer, got {other:?}"),
    }
}
fn has_obligation(solution: &Solution, probe: impl Fn(&Obligation) -> bool) -> bool {
    solution.steps.iter().any(|step| probe(&step.obligation))
}
fn has_subproof(solution: &Solution, role: SubProofRole) -> bool {
    solution
        .steps
        .iter()
        .any(|step| matches!(&step.detail, Some(StepDetail::SubProof(proof)) if proof.role == role))
}
fn has_deriv_calc(solution: &Solution) -> bool {
    solution.steps.iter().any(|step| {
        matches!(
            &step.detail,
            Some(StepDetail::Calculations(lines))
                if lines.iter().any(|line| line.kind == math_core::ast::CalcKind::Deriv)
        )
    })
}

#[test]
fn complex_arithmetic_groups_foils_and_rationalizes() {
    let add = Expr::add(vec![
        Expr::add(vec![i(1), Expr::mul(vec![i(2), ii()])]),
        Expr::add(vec![i(3), Expr::mul(vec![i(4), ii()])]),
    ]);
    let summed = solved(&add, &forced(MethodId::ComplexArith));
    assert_eq!(
        expr_answer(&summed),
        Expr::add(vec![i(4), Expr::mul(vec![i(6), ii()])])
    );
    assert!(summed.steps.len() >= 2);

    let product = Expr::mul(vec![
        Expr::add(vec![i(1), Expr::mul(vec![i(2), ii()])]),
        Expr::add(vec![i(3), Expr::mul(vec![i(4), ii()])]),
    ]);
    let multiplied = solved(&product, &forced(MethodId::ComplexArith));
    assert_eq!(
        expr_answer(&multiplied),
        Expr::add(vec![i(-5), Expr::mul(vec![i(10), ii()])])
    );
    assert!(multiplied.steps.len() >= 2);

    let quotient = Expr::mul(vec![
        Expr::add(vec![i(3), Expr::mul(vec![i(4), ii()])]),
        Expr::pow(Expr::add(vec![i(1), Expr::mul(vec![i(-2), ii()])]), i(-1)),
    ]);
    let divided = solved(&quotient, &forced(MethodId::ComplexArith));
    assert_eq!(
        expr_answer(&divided),
        Expr::add(vec![i(-1), Expr::mul(vec![i(2), ii()])])
    );
    assert!(divided.steps.len() >= 3);
    assert!(has_obligation(&divided, |obligation| matches!(
        obligation,
        Obligation::ComplexIdentity { .. }
    )));
}

#[test]
fn complex_polar_shows_modulus_and_argument() {
    let problem = Expr::add(vec![i(1), ii()]);
    let solution = solved(&problem, &forced(MethodId::ComplexPolar));
    assert!(matches!(solution.answer, Answer::Complex(_)));
    assert!(solution.steps.len() >= 2);
    assert!(has_obligation(&solution, |obligation| matches!(
        obligation,
        Obligation::ComplexIdentity { check_polar: true }
    )));
}

#[test]
fn complex_roots_show_discriminant_then_conjugate_pair() {
    let problem = Expr::rel(
        math_core::ast::RelOp::Eq,
        Expr::add(vec![
            Expr::pow(sym("x"), i(2)),
            Expr::mul(vec![i(2), sym("x")]),
        ]),
        i(-5),
    );
    let solution = solved(
        &problem,
        &forced(MethodId::ComplexPolyRoots).with_allow_complex(true),
    );
    assert!(matches!(solution.answer, Answer::RootSet { .. }));
    assert!(solution.steps.len() >= 2);
    assert!(solution.steps.iter().any(|step| step.detail.is_some()));
}

#[test]
fn combinatorics_expands_factorial_choose_and_perm() {
    for (problem, expected) in [
        (Expr::func(FuncKind::Factorial, vec![i(5)]), i(120)),
        (Expr::func(FuncKind::Choose, vec![i(5), i(2)]), i(10)),
        (Expr::func(FuncKind::Perm, vec![i(5), i(2)]), i(20)),
    ] {
        let solution = solved(&problem, &forced(MethodId::CombinatoricsEval));
        assert_eq!(expr_answer(&solution), expected);
        assert!(solution.steps.len() >= 2);
        assert!(has_obligation(&solution, |obligation| matches!(
            obligation,
            Obligation::CombinatoricsCheck
        )));
    }
}

#[test]
fn binomial_expansion_lists_terms_before_collecting() {
    let problem = Expr::pow(Expr::add(vec![sym("x"), i(1)]), i(3));
    let solution = solved(&problem, &forced(MethodId::BinomialExpansion));
    assert!(solution.steps.len() >= 2);
    assert!(solution.steps[0].detail.is_some());
}

#[test]
fn finite_sum_uses_a_sum_step() {
    let problem = Expr::sum(Expr::pow(sym("i"), i(2)), SymbolId::new("i"), i(1), i(5));
    let solution = solved(&problem, &forced(MethodId::SumFinite));
    assert_eq!(expr_answer(&solution), i(55));
    assert!(solution.steps.len() >= 2);
    assert!(has_obligation(&solution, |obligation| matches!(
        obligation,
        Obligation::SumStep
    )));
}

#[test]
fn series_convergence_carries_a_verified_limit_subproof() {
    let problem = Expr::sum(Expr::pow(sym("n"), i(-2)), SymbolId::new("n"), i(1), inf());
    let solution = solved(&problem, &forced(MethodId::SeriesConvergence));
    assert!(matches!(solution.answer, Answer::Series(_)));
    assert!(has_subproof(&solution, SubProofRole::SeriesTestLimit));
}

#[test]
fn series_radius_carries_a_ratio_limit_subproof() {
    let problem = Expr::sum(
        Expr::mul(vec![
            Expr::pow(sym("x"), sym("n")),
            Expr::pow(sym("n"), i(-1)),
        ]),
        SymbolId::new("n"),
        i(1),
        inf(),
    );
    let solution = solved(&problem, &forced(MethodId::SeriesRadius));
    assert!(matches!(solution.answer, Answer::Series(_)));
    assert!(has_subproof(&solution, SubProofRole::SeriesTestLimit));
}

#[test]
fn conics_classify_circle_ellipse_parabola_and_hyperbola() {
    for (problem, kind) in [
        (
            Expr::add(vec![
                Expr::pow(sym("x"), i(2)),
                Expr::pow(sym("y"), i(2)),
                i(-4),
            ]),
            ConicKind::Circle,
        ),
        (
            Expr::add(vec![
                Expr::mul(vec![Expr::rat(1, 4), Expr::pow(sym("x"), i(2))]),
                Expr::mul(vec![Expr::rat(1, 9), Expr::pow(sym("y"), i(2))]),
                i(-1),
            ]),
            ConicKind::Ellipse,
        ),
        (
            Expr::add(vec![
                Expr::pow(sym("y"), i(2)),
                Expr::mul(vec![i(-4), sym("x")]),
            ]),
            ConicKind::Parabola,
        ),
        (
            Expr::add(vec![
                Expr::pow(sym("x"), i(2)),
                Expr::mul(vec![i(-1), Expr::pow(sym("y"), i(2))]),
                i(-1),
            ]),
            ConicKind::Hyperbola,
        ),
    ] {
        let equation = Expr::rel(math_core::ast::RelOp::Eq, problem, i(0));
        let solution = solved(&equation, &forced(MethodId::ConicClassify));
        match &solution.answer {
            Answer::Conic(properties) => assert_eq!(properties.kind, kind),
            other => panic!("expected conic answer, got {other:?}"),
        }
        assert!(has_obligation(&solution, |obligation| matches!(
            obligation,
            Obligation::ConicCheck
        )));
    }
}

#[test]
fn conic_ellipse_completes_the_square_before_classifying() {
    let equation = Expr::rel(
        math_core::ast::RelOp::Eq,
        Expr::add(vec![
            Expr::pow(sym("x"), i(2)),
            Expr::mul(vec![i(3), Expr::pow(sym("x"), i(2))]),
            Expr::mul(vec![i(9), Expr::pow(sym("y"), i(2))]),
            i(-36),
        ]),
        i(0),
    );
    let solution = solved(&equation, &forced(MethodId::ConicClassify));
    assert!(solution.steps.len() >= 3);
    assert!(
        solution
            .steps
            .iter()
            .any(|step| step.kind == StepKind::Transform)
    );
}

#[test]
fn function_analysis_accepts_dependent_variable_target() {
    let equation = Expr::rel(
        math_core::ast::RelOp::Eq,
        sym("y"),
        Expr::add(vec![Expr::pow(sym("x"), i(2)), i(-4)]),
    );
    let opts = forced(MethodId::FunctionAnalyze).with_target_var(SymbolId::new("y"));
    let solution = solved(&equation, &opts);
    assert!(matches!(solution.answer, Answer::FunctionAnalysis(_)));
    assert!(has_deriv_calc(&solution));
    assert!(
        solution
            .steps
            .iter()
            .all(|step| !(step.kind == StepKind::Transform && step.before == step.after))
    );
    assert_eq!(solution.confidence, Confidence::Proved);
}

#[test]
fn power_series_geometric_and_shifted_endpoints_verify() {
    for raw in [
        "{sigma_def({n},{1},{inf},{frac({(x+3)^n},{n})})}",
        "{sigma_def({n},{0},{inf},{frac({x^n},{2^n})})}",
    ] {
        let problem =
            math_core::to_expr(&math_core::parse_protocol(raw).expect("parse")).expect("to_expr");
        let solution = solved(&problem, &Opts::new());
        assert!(solution.steps.len() >= 2);
    }
    let pure_imag = math_core::to_expr(&math_core::parse_protocol("{x^2+9=0}").expect("parse"))
        .expect("to_expr");
    let quad = solved(&pure_imag, &Opts::new().with_allow_complex(true));
    assert!(quad.steps.len() >= 2);
}
