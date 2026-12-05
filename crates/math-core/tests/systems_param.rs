//! End-to-end coverage for single-parameter 2x2 and 3x3 linear systems (M2-13b).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::{
    Answer, ConditionalBranch, Confidence, Constraint, Expr, Guard, MethodId, Obligation, Opts,
    RelOp, Solution, SymbolId, Unsupported,
};
use math_core::num::{Int, Rat};
use math_core::poly::multivar::MultiPoly;
use math_core::{canon, parse_protocol, solve, to_expr, verify};
use std::collections::BTreeMap;
const FLAGSHIP: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}";
const DET_A2_PLUS_1: &str = "{system({=({a*x-y},{1})},{=({x+a*y},{1})})}";
const DET_IRRATIONAL: &str = "{system({=({a*x+y},{1})},{=({2x+a*y},{1})})}";
const LINEAR_3X3: &str = "{system({=({a*x+y+z},{1})},{=({x+y},{2})},{=({y+z},{1})})}";
const QUADRATIC_3X3: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})},{=({z},{a})})}";
fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}
fn opts(vars: &[&str]) -> Opts {
    Opts::default().with_system_vars(vars.iter().map(|name| SymbolId::new(*name)).collect())
}
fn solve_system(input: &str, vars: &[&str]) -> Solution {
    solve(&expr(input), &opts(vars)).unwrap()
}
fn branches(solution: &Solution) -> &[ConditionalBranch] {
    match &solution.answer {
        Answer::Conditional { branches } => branches,
        other => panic!("expected conditional, got {other:?}"),
    }
}
fn values(pairs: &[(&str, i64)]) -> BTreeMap<SymbolId, Rat> {
    pairs
        .iter()
        .map(|(name, value)| (SymbolId::new(*name), Rat::from_i64(*value)))
        .collect()
}
fn rational(num: i64, den: i64) -> Rat {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).unwrap()
}
fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
fn substitute(expr: &Expr, bindings: &BTreeMap<SymbolId, Rat>) -> Expr {
    match expr {
        Expr::Symbol(name) => bindings.get(name).map_or_else(|| expr.clone(), rat_expr),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, bindings))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, bindings))
                .collect(),
        ),
        Expr::Pow(base, exponent) => {
            Expr::pow(substitute(base, bindings), substitute(exponent, bindings))
        }
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| substitute(arg, bindings)).collect(),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| substitute(item, bindings))
                .collect(),
        ),
        Expr::Rel(op, left, right) => {
            Expr::rel(*op, substitute(left, bindings), substitute(right, bindings))
        }
        _ => expr.clone(),
    }
}
fn guard_holds(guard: &Guard, bindings: &BTreeMap<SymbolId, Rat>) -> bool {
    let Some(poly) = MultiPoly::from_expr(guard.lhs()).unwrap() else {
        return false;
    };
    let value = poly.eval(bindings).unwrap();
    let zero = Rat::zero();
    match guard.op() {
        RelOp::Eq => value == zero,
        RelOp::Neq => value != zero,
        RelOp::Gt => value > zero,
        RelOp::Ge => value >= zero,
        RelOp::Lt => value < zero,
        RelOp::Le => value <= zero,
        _ => false,
    }
}
fn branch_matches(branch: &ConditionalBranch, bindings: &BTreeMap<SymbolId, Rat>) -> bool {
    branch
        .condition
        .guards()
        .iter()
        .all(|guard| guard_holds(guard, bindings))
}
fn matching<'a>(
    branches: &'a [ConditionalBranch],
    bindings: &BTreeMap<SymbolId, Rat>,
) -> &'a ConditionalBranch {
    let selected: Vec<_> = branches
        .iter()
        .filter(|branch| branch_matches(branch, bindings))
        .collect();
    assert_eq!(selected.len(), 1, "witness must select exactly one branch");
    selected[0]
}
fn substituted_assignments(
    branch: &ConditionalBranch,
    bindings: &BTreeMap<SymbolId, Rat>,
) -> BTreeMap<SymbolId, Expr> {
    let Answer::SystemSolution { assignments, .. } = &*branch.answer else {
        panic!("expected system solution, got {:?}", branch.answer);
    };
    assignments
        .iter()
        .map(|(var, value)| (var.clone(), canon(&substitute(value, bindings)).unwrap()))
        .collect()
}
fn assert_branch_matches_numeric(
    branch: &ConditionalBranch,
    problem: &Expr,
    bindings: &BTreeMap<SymbolId, Rat>,
    vars: &[&str],
) {
    let numeric = solve(&substitute(problem, bindings), &opts(vars)).unwrap();
    assert!(verify(&numeric).passed());
    match (&*branch.answer, &numeric.answer) {
        (
            Answer::SystemSolution {
                free_vars: left_free,
                ..
            },
            Answer::SystemSolution {
                free_vars: right_free,
                assignments: right_assignments,
                ..
            },
        ) => {
            assert_eq!(left_free, right_free);
            assert_eq!(
                &substituted_assignments(branch, bindings),
                right_assignments
            );
        }
        (Answer::NoSolution { .. }, Answer::NoSolution { .. }) => {}
        (left, right) => panic!("branch answer {left:?} disagrees with numeric {right:?}"),
    }
}
fn linear_congruential(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed >> 33
}
#[test]
fn flagship_has_three_branches() {
    assert_eq!(branches(&solve_system(FLAGSHIP, &["x", "y"])).len(), 3);
}
#[test]
fn flagship_verifies() {
    assert!(verify(&solve_system(FLAGSHIP, &["x", "y"])).passed());
}
#[test]
fn flagship_reports_three_proved_branches() {
    let report = verify(&solve_system(FLAGSHIP, &["x", "y"]));
    assert_eq!(report.branch_reports.len(), 3);
    assert!(report.branch_reports.iter().all(|branch| branch.passed()));
}
#[test]
fn flagship_confidence_proved() {
    assert_eq!(
        solve_system(FLAGSHIP, &["x", "y"]).confidence,
        Confidence::Proved
    );
}
#[test]
fn flagship_method_is_system_parametric() {
    assert_eq!(
        solve_system(FLAGSHIP, &["x", "y"]).method,
        MethodId::SystemParametric
    );
}
#[test]
fn flagship_condition_shape() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let ops = branches(&solution)
        .iter()
        .flat_map(|branch| branch.condition.guards().iter().map(Guard::op))
        .collect::<Vec<_>>();
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Eq).count(), 2);
    assert_eq!(ops.iter().filter(|op| **op == RelOp::Neq).count(), 2);
}
#[test]
fn flagship_top_step_is_case_split() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    assert_eq!(
        solution.steps.last().map(|step| &step.obligation),
        Some(&Obligation::ParametricCaseSplit)
    );
}
#[test]
fn flagship_at_one_is_library() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    assert_eq!(
        substituted_assignments(branch, &values(&[("a", 1)]))
            .get(&SymbolId::new("x"))
            .cloned(),
        Some(canon(&expr("{1-y}")).unwrap())
    );
}
#[test]
fn flagship_at_one_free_vars() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
}
#[test]
fn flagship_at_minus_one_no_solution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", -1)]));
    assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
}
#[test]
fn flagship_at_zero_is_unit_solution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let bindings = values(&[("a", 0)]);
    let assignments = substituted_assignments(matching(branches(&solution), &bindings), &bindings);
    assert_eq!(assignments.get(&SymbolId::new("x")), Some(&Expr::int(1)));
    assert_eq!(assignments.get(&SymbolId::new("y")), Some(&Expr::int(1)));
}
#[test]
fn flagship_at_two_is_third_solution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let bindings = values(&[("a", 2)]);
    let assignments = substituted_assignments(matching(branches(&solution), &bindings), &bindings);
    let third = canon(&rat_expr(&Rat::new(Int::one(), Int::from_i64(3)).unwrap())).unwrap();
    assert_eq!(assignments.get(&SymbolId::new("x")), Some(&third));
}
#[test]
fn flagship_witnesses_select_one_branch() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    for a in [1, -1, 0, 2] {
        let _ = matching(branches(&solution), &values(&[("a", a)]));
    }
}
#[test]
fn flagship_witness_answers_match_numeric() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let problem = expr(FLAGSHIP);
    for a in [1, -1, 0, 2] {
        let bindings = values(&[("a", a)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y"],
        );
    }
}
#[test]
fn flagship_branch_domains_match_condition() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    for branch in branches(&solution) {
        for guard in branch.condition.guards() {
            let constraint = match guard.op() {
                RelOp::Eq => Constraint::zero(guard.lhs().clone()),
                _ => Constraint::non_zero(guard.lhs().clone()),
            };
            assert!(branch.domain.constraints.contains(&constraint));
        }
    }
}
#[test]
fn flagship_generic_has_two_guards() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    assert!(
        branches(&solution)
            .iter()
            .any(|branch| branch.condition.guards().len() == 2)
    );
}
#[test]
fn flagship_exceptional_branch_step_is_system_substitution() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    assert_eq!(
        branch.steps.last().map(|step| &step.obligation),
        Some(&Obligation::SystemSubstitution)
    );
}
#[test]
fn flagship_no_solution_branch_step_is_no_solution_proof() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let branch = matching(branches(&solution), &values(&[("a", -1)]));
    assert_eq!(
        branch.steps.last().map(|step| &step.obligation),
        Some(&Obligation::NoSolutionProof)
    );
}
#[test]
fn det_a2_plus_1_is_bare_system_solution() {
    let solution = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert!(matches!(solution.answer, Answer::SystemSolution { .. }));
}
#[test]
fn det_a2_plus_1_verifies() {
    let solution = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert!(verify(&solution).passed());
    assert_eq!(solution.confidence, Confidence::Proved);
}
#[test]
fn det_a2_plus_1_has_system_substitution_step() {
    let solution = solve_system(DET_A2_PLUS_1, &["x", "y"]);
    assert_eq!(
        solution.steps.last().map(|step| &step.obligation),
        Some(&Obligation::SystemSubstitution)
    );
}
#[test]
fn det_a2_plus_1_instantiations_match_numeric() {
    let problem = expr(DET_A2_PLUS_1);
    for a in [-2, -1, 0, 1, 2] {
        let bindings = values(&[("a", a)]);
        let numeric = solve(&substitute(&problem, &bindings), &opts(&["x", "y"])).unwrap();
        assert!(verify(&numeric).passed());
        assert!(matches!(numeric.answer, Answer::SystemSolution { .. }));
    }
}
#[test]
fn irreducible_real_det_rejected() {
    assert_eq!(
        solve(&expr(DET_IRRATIONAL), &opts(&["x", "y"])),
        Err(Unsupported::OutOfScope("det_irreducible_over_q"))
    );
}
#[test]
fn linear_det_has_two_branches() {
    assert_eq!(
        branches(&solve_system(LINEAR_3X3, &["x", "y", "z"])).len(),
        2
    );
}
#[test]
fn linear_det_verifies_with_two_reports() {
    let report = verify(&solve_system(LINEAR_3X3, &["x", "y", "z"]));
    assert!(report.passed());
    assert_eq!(report.branch_reports.len(), 2);
}
#[test]
fn linear_det_at_zero_has_free_z() {
    let solution = solve_system(LINEAR_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", 0)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert_eq!(free_vars, &[SymbolId::new("z")]);
}
#[test]
fn linear_det_witness_answers_match_numeric() {
    let solution = solve_system(LINEAR_3X3, &["x", "y", "z"]);
    let problem = expr(LINEAR_3X3);
    for a in [0, 1, -2] {
        let bindings = values(&[("a", a)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y", "z"],
        );
    }
}
#[test]
fn quadratic_det_has_three_branches() {
    assert_eq!(
        branches(&solve_system(QUADRATIC_3X3, &["x", "y", "z"])).len(),
        3
    );
}
#[test]
fn quadratic_det_verifies_with_three_reports() {
    let report = verify(&solve_system(QUADRATIC_3X3, &["x", "y", "z"]));
    assert!(report.passed());
    assert_eq!(report.branch_reports.len(), 3);
}
#[test]
fn quadratic_det_at_one_has_free_y() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", 1)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
}
#[test]
fn quadratic_det_at_minus_one_no_solution() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", -1)]));
    assert!(matches!(&*branch.answer, Answer::NoSolution { .. }));
}
#[test]
fn quadratic_det_generic_is_unique() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let branch = matching(branches(&solution), &values(&[("a", 2)]));
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        panic!("expected system solution");
    };
    assert!(free_vars.is_empty());
}
#[test]
fn quadratic_det_witness_answers_match_numeric() {
    let solution = solve_system(QUADRATIC_3X3, &["x", "y", "z"]);
    let problem = expr(QUADRATIC_3X3);
    for a in [1, -1, 2] {
        let bindings = values(&[("a", a)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y", "z"],
        );
    }
}
#[test]
fn multi_param_system_rejected() {
    assert_eq!(
        solve(
            &expr("{system({=({a*x+b*y},{1})},{=({x+y},{2})})}"),
            &opts(&["x", "y"])
        ),
        Err(Unsupported::OutOfScope("multi_param_system"))
    );
}
#[test]
fn polynomial_det_over_budget_rejected() {
    assert_eq!(
        solve(
            &expr("{system({=({a^3*x},{1})},{=({a^3*y},{1})},{=({a^3*z},{1})})}"),
            &opts(&["x", "y", "z"])
        ),
        Err(Unsupported::OutOfScope("det_irreducible_over_q"))
    );
}
#[test]
fn every_branch_answer_is_flat() {
    for (input, vars) in [
        (FLAGSHIP, &["x", "y"][..]),
        (LINEAR_3X3, &["x", "y", "z"][..]),
        (QUADRATIC_3X3, &["x", "y", "z"][..]),
    ] {
        let solution = solve_system(input, vars);
        for branch in branches(&solution) {
            assert!(!matches!(&*branch.answer, Answer::Conditional { .. }));
        }
    }
}
#[test]
fn non_integer_rational_det_roots_verify() {
    let solution = solve_system("{system({=({2a*x+y},{1})},{=({x+2a*y},{1})})}", &["x", "y"]);
    assert!(verify(&solution).passed());
    assert_eq!(branches(&solution).len(), 3);
}
#[test]
fn instantiation_fuzz_200() {
    let solution = solve_system(FLAGSHIP, &["x", "y"]);
    let problem = expr(FLAGSHIP);
    let mut seed = 0x5eed_2026;
    let mut checked = 0;
    while checked < 200 {
        let numerator = i64::try_from(linear_congruential(&mut seed) % 41).unwrap() - 20;
        let denominator = i64::try_from(linear_congruential(&mut seed) % 7).unwrap() + 1;
        let value = rational(numerator, denominator);
        if value == Rat::from_i64(1) || value == Rat::from_i64(-1) {
            continue;
        }
        let bindings = BTreeMap::from([(SymbolId::new("a"), value)]);
        assert_branch_matches_numeric(
            matching(branches(&solution), &bindings),
            &problem,
            &bindings,
            &["x", "y"],
        );
        checked += 1;
    }
}
