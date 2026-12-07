//! Textbook-step coverage for all five numeric linear-system methods.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, CalcKind, Confidence, Expr, MatrixCheckKind, MatrixStepKind, MethodId, Obligation,
    Opts, Solution, StepDetail, StepKind, SubProofRole, SymbolId,
};
use math_core::display_ast::expr_to_display;
use math_core::{parse_protocol, solve, to_expr, verify};

const UNIQUE_2X2: &str = "{system({=({3x-y},{7})},{=({2x+3y},{1})})}";
const UNIQUE_3X3: &str = "{system({=({x-2y+3z},{7})},{=({2x+y+z},{4})},{=({-3x+2y-2z},{-10})})}";
const INCONSISTENT_2X2: &str = "{system({=({x+y},{1})},{=({x+y},{2})})}";
const INCONSISTENT_3X3: &str = "{system({=({x+y+z},{1})},{=({x+y+z},{2})},{=({x-y},{0})})}";
const UNDERDETERMINED: &str = "{system({=({x+y+z},{3})},{=({x-y},{1})})}";
const RECTANGULAR: &str = "{system({=({x+y},{3})},{=({x-y},{1})},{=({2x+y},{5})})}";

const METHODS: [MethodId; 5] = [
    MethodId::SystemGaussian,
    MethodId::SystemSubstitution,
    MethodId::SystemElimination,
    MethodId::SystemCramer,
    MethodId::SystemMatrixInverse,
];

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_with(input: &str, vars: &[&str], method: MethodId) -> Solution {
    let opts = Opts::new()
        .with_method(method)
        .with_system_vars(vars.iter().map(|name| SymbolId::new(*name)).collect());
    solve(&expression(input), &opts).unwrap()
}

fn solve_default(input: &str) -> Solution {
    solve(&expression(input), &Opts::default()).unwrap()
}

fn assert_passed(solution: &Solution) {
    let report = verify(solution);
    assert!(report.passed(), "{:?} {:?}", solution.method, report);
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(report.step_reports.iter().all(|step| step.passed()));
    assert!(
        report
            .alternative_reports
            .iter()
            .all(math_core::ast::AlternativeReport::passed)
    );
}

fn assert_no_visual_noops(solution: &Solution) {
    for step in &solution.steps {
        assert_transform_changes(step);
    }
    for alternative in &solution.alternatives {
        for step in &alternative.steps {
            assert_transform_changes(step);
        }
    }
}

fn assert_transform_changes(step: &math_core::ast::Step) {
    if step.kind != StepKind::Transform {
        return;
    }
    assert_ne!(step.before, step.after, "{}", step.rule.as_str());
    assert_ne!(
        expr_to_display(&step.before),
        expr_to_display(&step.after),
        "{}",
        step.rule.as_str()
    );
}

fn assignments(solution: &Solution) -> &BTreeMap<SymbolId, Expr> {
    match &solution.answer {
        Answer::SystemSolution { assignments, .. } => assignments,
        other => panic!("expected system solution, got {other:?}"),
    }
}

fn value(solution: &Solution, name: &str) -> Expr {
    assignments(solution)
        .get(&SymbolId::new(name))
        .cloned()
        .unwrap_or_else(|| panic!("missing {name}"))
}

fn assert_values(solution: &Solution, expected: &[(&str, Expr)]) {
    for (name, expected) in expected {
        assert_eq!(&value(solution, name), expected, "{name}");
    }
}

fn free_vars(solution: &Solution) -> Vec<&str> {
    match &solution.answer {
        Answer::SystemSolution { free_vars, .. } => {
            free_vars.iter().map(SymbolId::as_str).collect()
        }
        other => panic!("expected system solution, got {other:?}"),
    }
}

fn assert_no_solution(solution: &Solution) {
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
    assert!(matches!(
        solution.steps.last().map(|step| &step.obligation),
        Some(Obligation::NoSolutionProof)
    ));
}

fn matrix_kinds(solution: &Solution) -> Vec<MatrixStepKind> {
    solution
        .steps
        .iter()
        .filter_map(|step| match &step.obligation {
            Obligation::MatrixStep { kind } => Some(*kind),
            _ => None,
        })
        .collect()
}

fn find_subproof(solution: &Solution, role: SubProofRole) -> Option<&math_core::ast::SubProof> {
    solution.steps.iter().find_map(|step| match &step.detail {
        Some(StepDetail::SubProof(proof)) if proof.role == role => Some(proof.as_ref()),
        _ => None,
    })
}

#[test]
fn unique_2x2_all_five_methods_and_alternatives_verify() {
    let solution = solve_default(UNIQUE_2X2);
    assert_eq!(solution.method, MethodId::SystemGaussian);
    assert_eq!(solution.alternatives.len(), 4);
    assert_passed(&solution);
    assert_no_visual_noops(&solution);
    assert_values(&solution, &[("x", Expr::int(2)), ("y", Expr::int(-1))]);
    for alternative in &solution.alternatives {
        assert_eq!(alternative.answer, solution.answer);
        assert_eq!(alternative.confidence, Confidence::Proved);
    }
}

#[test]
fn unique_3x3_all_five_methods_and_alternatives_verify() {
    let solution = solve_default(UNIQUE_3X3);
    assert_eq!(solution.alternatives.len(), 4);
    assert_passed(&solution);
    assert_no_visual_noops(&solution);
    assert_values(
        &solution,
        &[
            ("x", Expr::int(2)),
            ("y", Expr::int(-1)),
            ("z", Expr::int(1)),
        ],
    );
}

#[test]
fn each_forced_method_solves_the_unique_2x2() {
    for method in METHODS {
        let solution = solve_with(UNIQUE_2X2, &["x", "y"], method);
        assert_eq!(solution.method, method);
        assert_passed(&solution);
        assert_no_visual_noops(&solution);
        assert_values(&solution, &[("x", Expr::int(2)), ("y", Expr::int(-1))]);
    }
}

#[test]
fn each_forced_method_solves_the_unique_3x3() {
    for method in METHODS {
        let solution = solve_with(UNIQUE_3X3, &["x", "y", "z"], method);
        assert_eq!(solution.method, method);
        assert_passed(&solution);
        assert_no_visual_noops(&solution);
        assert_values(
            &solution,
            &[
                ("x", Expr::int(2)),
                ("y", Expr::int(-1)),
                ("z", Expr::int(1)),
            ],
        );
    }
}

#[test]
fn gaussian_emits_augment_rowops_and_extract() {
    let solution = solve_with(UNIQUE_2X2, &["x", "y"], MethodId::SystemGaussian);
    let kinds = matrix_kinds(&solution);
    assert_eq!(kinds.first(), Some(&MatrixStepKind::AugmentSystem));
    assert!(kinds.contains(&MatrixStepKind::RowOp));
    assert_eq!(kinds.last(), Some(&MatrixStepKind::ExtractSystem));
}

#[test]
fn substitution_and_elimination_emit_reduced_subproofs() {
    for method in [MethodId::SystemSubstitution, MethodId::SystemElimination] {
        let solution = solve_with(UNIQUE_3X3, &["x", "y", "z"], method);
        let proof = find_subproof(&solution, SubProofRole::SystemEliminated)
            .unwrap_or_else(|| panic!("missing reduced sub-proof for {method:?}"));
        assert!(!proof.steps.is_empty(), "{method:?}");
        assert_eq!(proof.confidence, Confidence::Proved);
    }
}

#[test]
fn cramer_records_determinant_lines() {
    let solution = solve_with(UNIQUE_2X2, &["x", "y"], MethodId::SystemCramer);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "system_cramer")
        .expect("cramer step");
    assert_eq!(step.args.len(), 3);
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        panic!("missing determinant calculations");
    };
    assert_eq!(lines.len(), 3);
    assert!(lines.iter().all(|line| matches!(line.kind, CalcKind::Det)));
    assert!(lines.iter().all(|line| line.formula.is_some()));
}

#[test]
fn matrix_inverse_records_the_inverse_certificate() {
    let solution = solve_with(UNIQUE_2X2, &["x", "y"], MethodId::SystemMatrixInverse);
    let step = solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == "system_matrix_inverse")
        .expect("inverse step");
    assert_eq!(step.args.len(), 4);
    let proof = find_subproof(&solution, SubProofRole::SystemMatrixInv).expect("inverse proof");
    assert!(proof.steps.iter().any(|inner| matches!(
        inner.obligation,
        Obligation::MatrixCheck {
            kind: MatrixCheckKind::Inverse
        }
    )));
    assert!(proof.steps.iter().any(|inner| matches!(
        inner.obligation,
        Obligation::MatrixStep {
            kind: MatrixStepKind::AugmentIdentity
        }
    )));
}

#[test]
fn inconsistent_systems_are_verified_by_all_methods() {
    for input in [INCONSISTENT_2X2, INCONSISTENT_3X3] {
        let vars: &[&str] = if input == INCONSISTENT_2X2 {
            &["x", "y"]
        } else {
            &["x", "y", "z"]
        };
        for method in METHODS {
            let solution = solve_with(input, vars, method);
            assert_passed(&solution);
            assert_no_solution(&solution);
        }
    }
}

#[test]
fn underdetermined_and_rectangular_systems_are_verified() {
    for method in METHODS {
        let solution = solve_with(UNDERDETERMINED, &["x", "y", "z"], method);
        assert_passed(&solution);
        assert_eq!(free_vars(&solution), vec!["z"]);
        let rectangular = solve_with(RECTANGULAR, &["x", "y"], method);
        assert_passed(&rectangular);
        assert_values(&rectangular, &[("x", Expr::int(2)), ("y", Expr::int(1))]);
    }
}
