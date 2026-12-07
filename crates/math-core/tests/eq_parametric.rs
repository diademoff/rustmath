//! End-to-end coverage for parametric equations and solve-for-variable.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{
    Answer, ConditionalBranch, Confidence, Constraint, Expr, FuncKind, Guard, MethodId, Obligation,
    Opts, RelOp, Solution, SymbolId, Unsupported,
};
use math_core::canon::surd::QuadSurd;
use math_core::num::Rat;
use math_core::poly::multivar::MultiPoly;
use math_core::{canon, parse_protocol, solve, to_expr, verify};

#[rustfmt::skip]
mod all {
use std::collections::BTreeMap;
use super::*;

fn expr(input: &str) -> Expr { to_expr(&parse_protocol(input).unwrap()).unwrap() }
fn solve_for(input: &str, var: &str) -> Solution { solve(&expr(input), &Opts::new().with_target_var(SymbolId::new(var))).unwrap() }
fn branches(solution: &Solution) -> &[ConditionalBranch] {
    match &solution.answer { Answer::Conditional { branches } => branches, other => panic!("expected conditional, got {other:?}") }
}
fn values(pairs: &[(&str, i64)]) -> BTreeMap<SymbolId, Rat> {
    pairs.iter().map(|(name, value)| (SymbolId::new(*name), Rat::from_i64(*value))).collect()
}
fn rat_expr(value: &Rat) -> Expr { if value.is_integer() { Expr::Int(value.numer()) } else { Expr::Rat(value.clone()) } }
fn substitute(expr: &Expr, bindings: &BTreeMap<SymbolId, Rat>) -> Expr {
    match expr {
        Expr::Symbol(name) => bindings.get(name).map_or_else(|| expr.clone(), rat_expr),
        Expr::Add(items) => Expr::add(items.iter().map(|item| substitute(item, bindings)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|item| substitute(item, bindings)).collect()),
        Expr::Pow(base, exponent) => Expr::pow(substitute(base, bindings), substitute(exponent, bindings)),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(|arg| substitute(arg, bindings)).collect()),
        Expr::Rel(op, left, right) => Expr::rel(*op, substitute(left, bindings), substitute(right, bindings)),
        _ => expr.clone(),
    }
}
fn guard_holds(guard: &Guard, bindings: &BTreeMap<SymbolId, Rat>) -> bool {
    let Some(poly) = MultiPoly::from_expr(guard.lhs()).unwrap() else { return false };
    let value = poly.eval(bindings).unwrap();
    let zero = Rat::zero();
    match guard.op() {
        RelOp::Eq => value == zero, RelOp::Neq => value != zero, RelOp::Gt => value > zero,
        RelOp::Ge => value >= zero, RelOp::Lt => value < zero, RelOp::Le => value <= zero, _ => false,
    }
}
fn branch_matches(branch: &ConditionalBranch, bindings: &BTreeMap<SymbolId, Rat>) -> bool {
    branch.condition.guards().iter().all(|guard| guard_holds(guard, bindings))
}
fn matching<'a>(branches: &'a [ConditionalBranch], bindings: &BTreeMap<SymbolId, Rat>) -> &'a ConditionalBranch {
    let selected: Vec<_> = branches.iter().filter(|branch| branch_matches(branch, bindings)).collect();
    assert_eq!(selected.len(), 1, "witness must select exactly one branch");
    selected[0]
}
fn root_values(answer: &Answer, bindings: &BTreeMap<SymbolId, Rat>) -> Option<Vec<(QuadSurd, u8)>> {
    let Answer::RootSet { roots, .. } = answer else { return None };
    let mut values = roots.iter().map(|root| {
        let substituted = canon(&substitute(&root.expr, bindings)).ok()?;
        let value = QuadSurd::try_from_expr(&substituted).ok().flatten()?;
        Some((value, root.multiplicity))
    }).collect::<Option<Vec<_>>>()?;
    values.sort();
    Some(values)
}
fn numeric_solution(problem: &Expr, bindings: &BTreeMap<SymbolId, Rat>, var: &str) -> Solution {
    solve(&substitute(problem, bindings), &Opts::new().with_target_var(SymbolId::new(var))).unwrap()
}
fn assert_branch_matches_numeric(branch: &ConditionalBranch, problem: &Expr, bindings: &BTreeMap<SymbolId, Rat>, var: &str) {
    let numeric = numeric_solution(problem, bindings, var);
    match (&*branch.answer, &numeric.answer) {
        (Answer::RootSet { .. }, Answer::RootSet { .. }) => {
            let expected = root_values(&branch.answer, bindings).unwrap();
            let actual = root_values(&numeric.answer, &BTreeMap::new()).unwrap();
            assert_eq!(expected, actual);
        }
        (Answer::NoSolution { .. }, Answer::NoSolution { .. }) | (Answer::Identity(_), Answer::Identity(_)) => {}
        (left, right) => panic!("branch answer {left:?} disagrees with numeric {right:?}"),
    }
}
fn quadratic_problem() -> Expr { expr("{a*x^2+b*x+c=0}") }
fn six_witnesses() -> Vec<Vec<(&'static str, i64)>> {
    vec![
        vec![("a", 0), ("b", 0), ("c", 0)], vec![("a", 0), ("b", 0), ("c", 5)], vec![("a", 0), ("b", 2), ("c", -6)],
        vec![("a", 1), ("b", 0), ("c", 1)], vec![("a", 1), ("b", -2), ("c", 1)], vec![("a", 1), ("b", -5), ("c", 6)],
    ]
}
fn linear_congruential(seed: &mut u64) -> i64 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
    i64::try_from((*seed >> 33) % 11).unwrap() - 5
}

#[test] fn quadratic_has_six_branches() { assert_eq!(branches(&solve_for("{a*x^2+b*x+c=0}", "x")).len(), 6); }
#[test] fn quadratic_verifies() { assert!(verify(&solve_for("{a*x^2+b*x+c=0}", "x")).passed()); }
#[test] fn quadratic_reports_six_proved_branches() {
    let report = verify(&solve_for("{a*x^2+b*x+c=0}", "x"));
    assert_eq!(report.branch_reports.len(), 6);
    assert!(report.branch_reports.iter().all(|branch| branch.passed()));
}
#[test] fn quadratic_every_witness_selects_one_branch() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    for witness in six_witnesses() { let _ = matching(branches(&solution), &values(&witness)); }
}
#[test] fn quadratic_witness_answers_match_numeric_solve() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let problem = quadratic_problem();
    for witness in six_witnesses() {
        let bindings = values(&witness);
        assert_branch_matches_numeric(matching(branches(&solution), &bindings), &problem, &bindings, "x");
    }
}
#[test] fn quadratic_identity_witness_selects_identity() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    assert!(matches!(&*matching(branches(&solution), &values(&[("a", 0), ("b", 0), ("c", 0)])).answer, Answer::Identity(_)));
}
#[test] fn quadratic_no_solution_witness_selects_no_solution() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    assert!(matches!(&*matching(branches(&solution), &values(&[("a", 0), ("b", 0), ("c", 5)])).answer, Answer::NoSolution { .. }));
}
#[test] fn quadratic_linear_witness_selects_root() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let bindings = values(&[("a", 0), ("b", 2), ("c", -6)]);
    let roots = root_values(&matching(branches(&solution), &bindings).answer, &bindings).unwrap();
    assert_eq!(roots, vec![(QuadSurd::from_rat(&Rat::from_i64(3)), 1)]);
}
#[test] fn quadratic_negative_discriminant_witness_has_no_solution() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    assert!(matches!(&*matching(branches(&solution), &values(&[("a", 1), ("b", 0), ("c", 1)])).answer, Answer::NoSolution { .. }));
}
#[test] fn quadratic_zero_discriminant_witness_has_double_root() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let bindings = values(&[("a", 1), ("b", -2), ("c", 1)]);
    let roots = root_values(&matching(branches(&solution), &bindings).answer, &bindings).unwrap();
    assert_eq!(roots, vec![(QuadSurd::from_rat(&Rat::from_i64(1)), 2)]);
}
#[test] fn quadratic_positive_discriminant_witness_has_two_roots() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let bindings = values(&[("a", 1), ("b", -5), ("c", 6)]);
    let roots = root_values(&matching(branches(&solution), &bindings).answer, &bindings).unwrap();
    assert_eq!(roots, vec![(QuadSurd::from_rat(&Rat::from_i64(2)), 1), (QuadSurd::from_rat(&Rat::from_i64(3)), 1)]);
}
#[test] fn x2_ax1_has_three_branches() { assert_eq!(branches(&solve_for("{x^2+a*x+1=0}", "x")).len(), 3); }
#[test] fn x2_ax1_conditions_are_discriminant_signs() {
    let solution = solve_for("{x^2+a*x+1=0}", "x");
    let ops = branches(&solution).iter().flat_map(|branch| branch.condition.guards().iter().map(|guard| guard.op())).collect::<Vec<_>>();
    assert_eq!(ops.len(), 3);
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Lt).count(), 1);
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Eq).count(), 1);
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Gt).count(), 1);
    let expected = MultiPoly::from_expr(&expr("{a^2-4}")).unwrap().unwrap();
    for branch in branches(&solution) { for guard in branch.condition.guards() { assert_eq!(MultiPoly::from_expr(guard.lhs()).unwrap().unwrap(), expected); } }
}
#[test] fn x2_ax1_verifies_with_three_branch_reports() {
    let report = verify(&solve_for("{x^2+a*x+1=0}", "x"));
    assert!(report.passed());
    assert_eq!(report.branch_reports.len(), 3);
}
#[test] fn direct_solve_for_y_is_a_bare_root_set() {
    let solution = solve_for("{2x+3y=6}", "y");
    assert!(matches!(solution.answer, Answer::RootSet { .. }));
    assert_eq!(solution.method, MethodId::ParametricStandard);
}
#[test] fn direct_root_is_two_minus_two_thirds_x() {
    let solution = solve_for("{2x+3y=6}", "y");
    let Answer::RootSet { roots, .. } = &solution.answer else { panic!("expected a root set") };
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].multiplicity, 1);
    assert_eq!(roots[0].expr, canon(&expr("{2 - (2/3)*x}")).unwrap());
}
#[test] fn direct_solve_for_y_verifies() { assert!(verify(&solve_for("{2x+3y=6}", "y")).passed()); }
#[test] fn direct_solve_for_y_is_not_conditional() { assert!(!matches!(solve_for("{2x+3y=6}", "y").answer, Answer::Conditional { .. })); }
#[test] fn ay_bx_c_has_three_branches() { assert_eq!(branches(&solve_for("{a*y+b*x=c}", "y")).len(), 3); }
#[test] fn ay_bx_c_verifies_with_three_branch_reports() {
    let report = verify(&solve_for("{a*y+b*x=c}", "y"));
    assert!(report.passed());
    assert_eq!(report.branch_reports.len(), 3);
}
#[test] fn ay_bx_c_root_branch_is_nonzero_a() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    let branch = matching(branches(&solution), &values(&[("a", 2), ("b", 1), ("c", 5), ("x", 1)]));
    assert_eq!(branch.condition.guards().iter().map(Guard::op).collect::<Vec<_>>(), vec![RelOp::Neq]);
}
#[test] fn ay_bx_c_identity_witness_selects_identity() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    assert!(matches!(&*matching(branches(&solution), &values(&[("a", 0), ("b", 0), ("c", 0), ("x", 0)])).answer, Answer::Identity(_)));
}
#[test] fn ay_bx_c_no_solution_witness_selects_no_solution() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    assert!(matches!(&*matching(branches(&solution), &values(&[("a", 0), ("b", 1), ("c", 2), ("x", 3)])).answer, Answer::NoSolution { .. }));
}
#[test] fn ay_bx_c_root_witness_selects_root() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    assert!(matches!(&*matching(branches(&solution), &values(&[("a", 2), ("b", 1), ("c", 5), ("x", 1)])).answer, Answer::RootSet { .. }));
}
#[test] fn ay_bx_c_witness_answers_match_numeric_solve() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    let problem = expr("{a*y+b*x=c}");
    for witness in [vec![("a", 0), ("b", 0), ("c", 0), ("x", 0)], vec![("a", 0), ("b", 1), ("c", 2), ("x", 3)], vec![("a", 2), ("b", 1), ("c", 5), ("x", 1)]] {
        let bindings = values(&witness);
        assert_branch_matches_numeric(matching(branches(&solution), &bindings), &problem, &bindings, "y");
    }
}
#[test] fn quadratic_branch_domains_cover_conditions() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    for branch in branches(&solution) {
        for guard in branch.condition.guards() {
            let needed = match guard.op() {
                RelOp::Eq => Constraint::zero(guard.lhs().clone()), RelOp::Neq => Constraint::non_zero(guard.lhs().clone()),
                RelOp::Gt => Constraint::positive(guard.lhs().clone()), RelOp::Ge => Constraint::non_negative(guard.lhs().clone()),
                RelOp::Lt => Constraint::negative(guard.lhs().clone()),
                RelOp::Le => Constraint::non_negative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()])), _ => continue,
            };
            assert!(branch.domain.constraints.contains(&needed));
        }
    }
}
#[test] fn every_branch_has_a_terminal_step() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    for branch in branches(&solution) {
        let step = branch.steps.last().expect("branch step");
        assert!(matches!(step.obligation, Obligation::RootIsolation { .. } | Obligation::NoSolutionProof | Obligation::IdentityProof));
        assert_eq!(step.confidence, Confidence::Proved);
    }
}
#[test] fn branch_ordering_is_deterministic() { assert_eq!(solve_for("{a*x^2+b*x+c=0}", "x").answer, solve_for("{a*x^2+b*x+c=0}", "x").answer); }
#[test] fn forced_parametric_method_is_respected() {
    let opts = Opts::new().with_target_var(SymbolId::new("x")).with_method(MethodId::ParametricStandard);
    assert_eq!(solve(&expr("{a*x^2+b*x+c=0}"), &opts).unwrap().method, MethodId::ParametricStandard);
}
#[test] fn multiple_variables_without_target_need_assumption() {
    assert!(matches!(solve(&expr("{a*x+b=0}"), &Opts::new()).unwrap_err(), Unsupported::NeedsAssumption { reason: "multiple_variables_specify_target", .. }));
}
#[test] fn cubic_parametric_is_out_of_scope() {
    let error = solve(&expr("{a*x^3+b*x+c=0}"), &Opts::new().with_target_var(SymbolId::new("x"))).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("parametric_form_not_supported"));
}
#[test] fn more_than_six_parameters_is_out_of_scope() {
    let error = solve(&expr("{a*x+b*y+c*z+d*u+e*v+f*w+g=0}"), &Opts::new().with_target_var(SymbolId::new("x"))).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("parametric_form_not_supported"));
}
#[test] fn foreign_target_keeps_legacy_parametric_error() {
    let error = solve(&expr("{2x+3=7}"), &Opts::new().with_target_var(SymbolId::new("y"))).unwrap_err();
    assert_eq!(error, Unsupported::OutOfScope("parametric_equations: M2"));
}
#[test] fn zero_discriminant_polynomial_collapses_to_root_set() {
    let solution = solve_for("{x^2+2a*x+a^2=0}", "x");
    assert!(matches!(solution.answer, Answer::RootSet { .. }));
    assert!(verify(&solution).passed());
}
#[test] fn constant_negative_discriminant_collapses_to_no_solution() {
    let solution = solve_for("{x^2+2a*x+(a^2+1)=0}", "x");
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
    assert!(verify(&solution).passed());
}
#[test] fn constant_positive_discriminant_collapses_to_root_set() {
    let solution = solve_for("{x^2+2a*x+(a^2-1)=0}", "x");
    assert!(matches!(solution.answer, Answer::RootSet { .. }));
    assert!(verify(&solution).passed());
}
#[test] fn linear_constant_remainder_has_two_branches() {
    let solution = solve_for("{a*x+5=0}", "x");
    assert_eq!(branches(&solution).len(), 2);
    assert!(verify(&solution).passed());
}
#[test] fn quadratic_roots_claim_completeness() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    for branch in branches(&solution) { if let Answer::RootSet { completeness, .. } = &*branch.answer { assert_eq!(*completeness, math_core::ast::Completeness::Complete); } }
}
#[test] fn seeded_quadratic_sweep_agrees_with_numeric_solve() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let problem = quadratic_problem();
    let mut seed = 10_u64;
    for _ in 0..200 {
        let bindings = values(&[("a", linear_congruential(&mut seed)), ("b", linear_congruential(&mut seed)), ("c", linear_congruential(&mut seed))]);
        assert_branch_matches_numeric(matching(branches(&solution), &bindings), &problem, &bindings, "x");
    }
}
#[test] fn seeded_linear_sweep_agrees_with_numeric_solve() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    let problem = expr("{a*y+b*x=c}");
    let mut seed = 20_u64;
    for _ in 0..200 {
        let bindings = values(&[("a", linear_congruential(&mut seed)), ("b", linear_congruential(&mut seed)), ("c", linear_congruential(&mut seed)), ("x", linear_congruential(&mut seed))]);
        assert_branch_matches_numeric(matching(branches(&solution), &bindings), &problem, &bindings, "y");
    }
}
#[test] fn quadratic_witness_sweep_never_double_matches() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let mut seed = 30_u64;
    for _ in 0..200 {
        let bindings = values(&[("a", linear_congruential(&mut seed)), ("b", linear_congruential(&mut seed)), ("c", linear_congruential(&mut seed))]);
        assert_eq!(branches(&solution).iter().filter(|branch| branch_matches(branch, &bindings)).count(), 1);
    }
}
#[test] fn x2_ax1_witness_sweep_never_double_matches() {
    let solution = solve_for("{x^2+a*x+1=0}", "x");
    for a in -10..=10 {
        let bindings = values(&[("a", a)]);
        assert_eq!(branches(&solution).iter().filter(|branch| branch_matches(branch, &bindings)).count(), 1);
    }
}
#[test] fn quadratic_guard_lhs_matches_discriminant_shape() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let expected = MultiPoly::from_expr(&expr("{b^2-4*a*c}")).unwrap().unwrap();
    let discriminants = branches(&solution).iter().flat_map(|branch| branch.condition.guards().iter())
        .filter_map(|guard| MultiPoly::from_expr(guard.lhs()).ok().flatten()).filter(|poly| *poly == expected).count();
    assert_eq!(discriminants, 3);
}
fn contains_sqrt(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Sqrt, _) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().any(contains_sqrt),
        Expr::Pow(base, exponent) => contains_sqrt(base) || contains_sqrt(exponent), _ => false,
    }
}
#[test] fn sqrt_radicand_is_used_in_positive_branch() {
    let solution = solve_for("{x^2+a*x+1=0}", "x");
    let positive = branches(&solution).iter()
        .find(|branch| branch.condition.guards().iter().any(|guard| guard.op() == RelOp::Gt)).unwrap();
    let Answer::RootSet { roots, .. } = &*positive.answer else { panic!("expected roots") };
    assert!(roots.iter().any(|root| contains_sqrt(&root.expr)));
}
#[test] fn affine_degenerate_linear_reduces_cleanly() {
    for input in ["{(k+1)*x+(k+1)=0}", "{2*k*x+2*k=0}"] {
        let solution = solve_for(input, "x");
        assert_eq!(branches(&solution).len(), 2, "{input}");
        assert!(branches(&solution).iter().any(|branch| matches!(*branch.answer, Answer::Identity(_))));
        let root_branch = branches(&solution).iter().find(|branch| matches!(*branch.answer, Answer::RootSet { .. })).unwrap();
        let Answer::RootSet { roots, .. } = &*root_branch.answer else { unreachable!() };
        assert_eq!(roots[0].expr, Expr::int(-1));
    }
}
#[test] fn parameter_guarded_quadratics_verify() {
    for input in ["{x^2+2*x+a=0}", "{a*x^2-2*x+1=0}"] {
        let solution = solve_for(input, "x");
        let report = verify(&solution);
        assert!(report.passed(), "{input}");
        assert!(report.branch_reports.iter().all(math_core::ast::BranchReport::passed), "{input}");
    }
}
}
