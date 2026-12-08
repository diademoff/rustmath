//! Granular M2 radical, rational and linear-system step coverage.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, CalcKind, Confidence, Expr, MethodId, Obligation, Opts, RootVerdict, Solution, Step,
    StepDetail, SubProof, SubProofRole, SymbolId,
};
use math_core::{parse_protocol, solve, to_expr, verify};

const RADICAL_DIFFERENCE: &str = "{root2({2x-1})-root2({x-4})=2}";
const RADICAL_SINGLE: &str = "{root2({x+6})=x}";
const RATIONAL_SUM: &str = "{frac({1},{x-1})+frac({1},{x+1})=2}";
const SYSTEM_2X2: &str = "{system({=({3x-y},{7})},{=({2x+3y},{1})})}";

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solved(input: &str) -> Solution {
    let solution = solve(&expression(input), &Opts::new()).unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
}

fn step_by_rule<'a>(solution: &'a Solution, rule: &str) -> &'a Step {
    solution
        .steps
        .iter()
        .find(|step| step.rule.as_str() == rule)
        .unwrap_or_else(|| panic!("missing rule {rule}"))
}

fn reduced_proof(steps: &[Step]) -> Option<&SubProof> {
    for step in steps {
        if let Some(StepDetail::SubProof(proof)) = &step.detail
            && proof.role == SubProofRole::ReducedEquation
        {
            return Some(proof);
        }
        if let Some(found) = reduced_proof(&step.substeps) {
            return Some(found);
        }
    }
    None
}

fn roots(answer: &Answer) -> Vec<Expr> {
    match answer {
        Answer::RootSet { roots, .. } => roots.iter().map(|root| root.expr.clone()).collect(),
        other => panic!("expected root set, got {other:?}"),
    }
}

fn assert_chain(step: &Step, minimum: usize) {
    assert!(step.substeps.len() >= minimum, "{}", step.rule);
    assert_eq!(step.substeps[0].before, step.before);
    assert_eq!(step.substeps.last().unwrap().after, step.after);
    for pair in step.substeps.windows(2) {
        assert_eq!(pair[0].after, pair[1].before);
        assert_ne!(pair[0].before.to_string(), pair[0].after.to_string());
    }
}

#[test]
fn two_radical_raise_has_verified_substeps() {
    let solution = solved(RADICAL_DIFFERENCE);
    let step = step_by_rule(&solution, "kernel_raise_both_sides");
    assert_chain(step, 3);
    assert_eq!(
        step.substeps.last().unwrap().after.to_string(),
        "x^2 - 18x + 65 = 0"
    );
}

#[test]
fn two_radical_nests_the_reduced_equation_proof() {
    let solution = solved(RADICAL_DIFFERENCE);
    let proof = reduced_proof(&solution.steps).expect("reduced-equation sub-proof");
    assert!(proof.problem.to_string().contains("x^2 - 18x + 65"));
    let mut found = roots(&proof.answer);
    found.sort();
    assert_eq!(found, vec![Expr::int(5), Expr::int(13)]);
    let terminal = solution
        .steps
        .iter()
        .position(|step| matches!(step.obligation, Obligation::DomainFilter { .. }))
        .expect("terminal filter");
    let nested = solution
        .steps
        .iter()
        .position(|step| matches!(step.detail, Some(StepDetail::SubProof(_))))
        .expect("sub-proof step");
    assert!(nested < terminal);
}

#[test]
fn single_radical_chains_squaring_and_collection() {
    let solution = solved(RADICAL_SINGLE);
    let step = step_by_rule(&solution, "kernel_raise_both_sides");
    assert_chain(step, 2);
    let proof = reduced_proof(&solution.steps).expect("reduced-equation sub-proof");
    let mut found = roots(&proof.answer);
    found.sort();
    assert_eq!(found, vec![Expr::int(-2), Expr::int(3)]);
}

#[test]
fn single_radical_filters_the_extraneous_root() {
    let solution = solved(RADICAL_SINGLE);
    assert_eq!(roots(&solution.answer), vec![Expr::int(3)]);
    let checks = solution
        .steps
        .iter()
        .find_map(|step| match &step.detail {
            Some(StepDetail::RootChecks(checks)) => Some(checks),
            _ => None,
        })
        .expect("root checks");
    let extraneous = checks
        .iter()
        .find(|item| item.candidate == Expr::int(-2))
        .expect("candidate -2");
    assert_eq!(extraneous.verdict, RootVerdict::ExtraneousMismatch);
}

#[test]
fn rational_equation_nests_the_reduced_equation_proof() {
    let solution = solved(RATIONAL_SUM);
    let proof = reduced_proof(&solution.steps).expect("reduced-equation sub-proof");
    assert_eq!(proof.target_vars, vec![SymbolId::new("x")]);
    let terminal = solution
        .steps
        .iter()
        .position(|step| matches!(step.obligation, Obligation::DomainFilter { .. }))
        .expect("terminal filter");
    let nested = solution
        .steps
        .iter()
        .position(|step| matches!(step.detail, Some(StepDetail::SubProof(_))))
        .expect("sub-proof step");
    assert!(nested < terminal);
}

#[test]
fn cramer_determinants_show_arithmetic_chains() {
    let opts = Opts::new()
        .with_method(MethodId::SystemCramer)
        .with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let solution = solve(&expression(SYSTEM_2X2), &opts).unwrap();
    assert!(verify(&solution).passed());
    let step = step_by_rule(&solution, "system_cramer");
    let Some(StepDetail::Calculations(lines)) = &step.detail else {
        panic!("missing determinant calculations");
    };
    assert!(lines.len() >= 3);
    assert!(
        lines
            .iter()
            .all(|line| matches!(line.kind, CalcKind::Det) && line.chain.len() >= 3)
    );
}

#[test]
fn cramer_ratios_show_the_division_chain() {
    let opts = Opts::new()
        .with_method(MethodId::SystemCramer)
        .with_system_vars(vec![SymbolId::new("x"), SymbolId::new("y")]);
    let solution = solve(&expression(SYSTEM_2X2), &opts).unwrap();
    let ratios: Vec<_> = solution
        .steps
        .iter()
        .filter_map(|step| match &step.detail {
            Some(StepDetail::Calculations(lines)) => Some(lines),
            _ => None,
        })
        .flat_map(|lines| lines.iter())
        .filter(|line| matches!(line.kind, CalcKind::ExprChain) && line.lhs.is_some())
        .collect();
    assert_eq!(ratios.len(), 2);
    for line in ratios {
        assert!(line.chain.len() >= 2);
        assert_ne!(
            line.chain.first().unwrap().to_string(),
            line.chain.last().unwrap().to_string()
        );
    }
}
