#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, BaseSet, Condition, ConditionalBranch, Confidence, Domain, Expr, MethodId, Obligation,
    Opts, RelOp, Solution, SymbolId, VerifyFailure,
};
use math_core::verify::fixtures;
use math_core::{parse_protocol, solve_with_report, to_expr, verify};

fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str, opts: &Opts) -> (Solution, math_core::ast::Report) {
    solve_with_report(&expr(input), opts).unwrap()
}

#[test]
fn solve_with_report_matches_solution_confidence() {
    let (solution, report) = solved("{x^2-5x+6=0}", &Opts::new());
    assert!(report.passed());
    assert_eq!(report.overall_confidence(), Some(solution.confidence));
}

#[test]
fn preview_matches_full_solve_and_reports_eligibility() {
    let cases = [
        ("{x^2-5x+6=0}", false, 4),
        ("{system({=({x+y},{5})},{=({x-y},{1})})}", false, 5),
        ("{x^2-1}", false, 2),
        ("{2x+3=7}", false, 1),
        ("{x^2+1=0}", true, 1),
    ];
    for (input, allow_complex, expected) in cases {
        let full_opts = Opts::new().with_allow_complex(allow_complex);
        let preview_opts = full_opts.clone().with_preview_only(true);
        let (full, _) = solved(input, &full_opts);
        let (preview, report) = solved(input, &preview_opts);
        assert_eq!(preview.answer, full.answer, "{input}");
        assert_eq!(preview.method, full.method, "{input}");
        assert_eq!(preview.confidence, full.confidence, "{input}");
        assert!(preview.alternatives.is_empty(), "{input}");
        assert_eq!(preview.alternative_eligible_count, expected, "{input}");
        assert!(report.passed(), "{input}");
    }
}

#[test]
fn reports_align_with_steps_and_alternatives() {
    let (solution, report) = solved("{x^2-5x+6=0}", &Opts::new());
    assert!(!solution.alternatives.is_empty());
    assert_eq!(report.step_reports.len(), solution.steps.len());
    assert_eq!(
        report.alternative_reports.len(),
        solution.alternatives.len()
    );
}

#[test]
fn last_step_must_be_an_answer_step() {
    let problem = Expr::rel(RelOp::Eq, Expr::sym("x"), Expr::int(2));
    let isolate = fixtures::step(
        "isolate",
        problem.clone(),
        problem.clone(),
        Obligation::RootIsolation { degree: 1 },
    );
    let appended = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![Expr::sym("x"), Expr::int(1)]),
        Expr::add(vec![Expr::int(2), Expr::int(1)]),
    );
    let extra = fixtures::step("append", problem.clone(), appended, Obligation::EqAddSub);
    let solution = fixtures::solution(
        problem,
        MethodId::LinearStandard,
        vec![isolate, extra],
        fixtures::root_set(vec![fixtures::root(Expr::int(2), 1)]),
        Vec::new(),
        Domain::real(),
    );
    let report = verify(&solution);
    assert!(!report.passed());
    assert!(
        report
            .cross_step_failures
            .contains(&VerifyFailure::NonZeroResidual)
    );
}

#[test]
fn parametric_branch_requires_implication_closure() {
    let problem = Expr::rel(RelOp::Gt, Expr::sym("x"), Expr::int(0));
    let imply = fixtures::step(
        "imply",
        problem.clone(),
        problem.clone(),
        Obligation::ImplicationStep,
    );
    let branch = ConditionalBranch::new(
        Condition::empty(),
        vec![imply],
        Answer::NoSolution {
            base_set: BaseSet::Real,
        },
        Domain::real(),
        Confidence::Proved,
    );
    let split = fixtures::step(
        "split",
        problem.clone(),
        problem.clone(),
        Obligation::ParametricCaseSplit,
    );
    let mut solution = fixtures::solution(
        problem,
        MethodId::ParametricStandard,
        vec![split],
        fixtures::conditional(vec![branch]),
        Vec::new(),
        Domain::real(),
    );
    solution.target_vars = vec![SymbolId::new("x")];
    let report = verify(&solution);
    assert!(!report.passed());
    assert!(
        report.branch_reports[0]
            .cross_step_failures
            .contains(&VerifyFailure::UnfilteredImplication)
    );
}

#[test]
fn confidence_combine_truth_table() {
    use Confidence::{Numeric, Proved};
    assert_eq!(Proved.combine(Proved), Proved);
    assert_eq!(Proved.combine(Numeric), Numeric);
    assert_eq!(Numeric.combine(Proved), Numeric);
    assert_eq!(Numeric.combine(Numeric), Numeric);
}
