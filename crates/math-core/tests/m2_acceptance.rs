//! Hand-verified M2 acceptance suite: parametric equations and inequalities,
//! multi-method linear systems and end-to-end determinism.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

#[rustfmt::skip]
mod acceptance {
use std::collections::BTreeMap;
use math_core::ast::{Answer, Bound, ConditionalBranch, Confidence, Endpoint, Expr, Guard, Interval,
    MethodId, Opts, RelOp, Solution, SymbolId, Unsupported};
use math_core::canon::surd::QuadSurd;
use math_core::num::{Int, Rat};
use math_core::poly::multivar::MultiPoly;
use math_core::{canon, parse_protocol, solve, to_expr, verify};

const FLAGSHIP_2X2: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})})}";
const FLAGSHIP_3X3: &str = "{system({=({a*x+y},{1})},{=({x+a*y},{1})},{=({z},{a})})}";
const UNIQUE_2X2: &str = "{system({=({x+y},{3})},{=({x-y},{1})})}";
const UNIQUE_3X3: &str = "{system({=({x+y+z},{6})},{=({x-y},{0})},{=({y-z},{0})})}";

fn expr(input: &str) -> Expr { to_expr(&parse_protocol(input).unwrap()).unwrap() }
fn opts(vars: &[&str]) -> Opts { Opts::new().with_system_vars(vars.iter().map(|n| SymbolId::new(*n)).collect()) }
fn checked(solution: Solution) -> Solution {
    assert_eq!(solution.confidence, Confidence::Proved);
    assert!(verify(&solution).passed());
    solution
}
fn solve_for(input: &str, var: &str) -> Solution { checked(solve(&expr(input), &Opts::new().with_target_var(SymbolId::new(var))).unwrap()) }
fn solve_vars(input: &str, vars: &[&str]) -> Solution { checked(solve(&expr(input), &opts(vars)).unwrap()) }
fn branches(solution: &Solution) -> &[ConditionalBranch] {
    match &solution.answer { Answer::Conditional { branches } => branches, other => panic!("expected conditional, got {other:?}") }
}
fn values(pairs: &[(&str, i64)]) -> BTreeMap<SymbolId, Rat> { pairs.iter().map(|(n, v)| (SymbolId::new(*n), Rat::from_i64(*v))).collect() }
fn rat_expr(value: &Rat) -> Expr { if value.is_integer() { Expr::Int(value.numer()) } else { Expr::Rat(value.clone()) } }
fn substitute(expr: &Expr, bindings: &BTreeMap<SymbolId, Rat>) -> Expr {
    match expr {
        Expr::Symbol(name) => bindings.get(name).map_or_else(|| expr.clone(), rat_expr),
        Expr::Add(items) => Expr::add(items.iter().map(|i| substitute(i, bindings)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| substitute(i, bindings)).collect()),
        Expr::Pow(base, exponent) => Expr::pow(substitute(base, bindings), substitute(exponent, bindings)),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(|a| substitute(a, bindings)).collect()),
        Expr::System(items) => Expr::system(items.iter().map(|i| substitute(i, bindings)).collect()),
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
        RelOp::Ge => value >= zero, RelOp::Lt => value < zero, RelOp::Le => value <= zero,
        _ => false,
    }
}
fn index_matching(branches: &[ConditionalBranch], bindings: &BTreeMap<SymbolId, Rat>) -> usize {
    let selected = branches.iter().enumerate()
        .filter(|(_, b)| b.condition.guards().iter().all(|g| guard_holds(g, bindings)))
        .map(|(i, _)| i).collect::<Vec<_>>();
    assert_eq!(selected.len(), 1, "witness must select exactly one branch");
    selected[0]
}
fn select<'a>(branches: &'a [ConditionalBranch], pairs: &[(&str, i64)]) -> &'a ConditionalBranch {
    &branches[index_matching(branches, &values(pairs))]
}
fn guard_ops(branches: &[ConditionalBranch]) -> Vec<RelOp> {
    branches.iter().flat_map(|b| b.condition.guards().iter().map(Guard::op)).collect()
}
fn surd_roots(answer: &Answer, bindings: &BTreeMap<SymbolId, Rat>) -> Option<Vec<(QuadSurd, u8)>> {
    let Answer::RootSet { roots, .. } = answer else { return None };
    let mut values = roots.iter().map(|r| {
        let substituted = canon(&substitute(&r.expr, bindings)).ok()?;
        let value = QuadSurd::try_from_expr(&substituted).ok().flatten()?;
        Some((value, r.multiplicity))
    }).collect::<Option<Vec<_>>>()?;
    values.sort();
    Some(values)
}
fn assignments(branch: &ConditionalBranch, bindings: &BTreeMap<SymbolId, Rat>) -> Option<BTreeMap<SymbolId, Expr>> {
    let Answer::SystemSolution { assignments, .. } = &*branch.answer else { return None };
    Some(assignments.iter().map(|(var, value)| (var.clone(), canon(&substitute(value, bindings)).unwrap())).collect())
}
fn sub_bound(bound: &Bound, bindings: &BTreeMap<SymbolId, Rat>) -> Bound {
    match bound.endpoint() {
        Endpoint::NegInf => Bound::neg_inf(), Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(value) => {
            let substituted = canon(&substitute(value, bindings)).unwrap();
            if bound.is_inclusive() { Bound::closed(substituted) } else { Bound::open(substituted) }
        }
        _ => bound.clone(),
    }
}
fn intervals_of(answer: &Answer, bindings: &BTreeMap<SymbolId, Rat>) -> Option<Vec<String>> {
    match answer {
        Answer::IntervalSet { intervals, .. } => Some(intervals.iter().map(|i| Interval::new(
            sub_bound(i.lower(), bindings), sub_bound(i.upper(), bindings)).unwrap().to_string()).collect()),
        Answer::NoSolution { .. } => Some(vec!["NoSolution".to_string()]),
        _ => None,
    }
}
fn assert_witness(input: &str, witness: &[(&str, i64)], expected: &[&str]) {
    let solution = solve_for(input, "x");
    let branch = select(branches(&solution), witness);
    let actual = intervals_of(&branch.answer, &values(witness)).expect("interval answer");
    let expected = expected.iter().map(|v| (*v).to_string()).collect::<Vec<_>>();
    assert_eq!(actual, expected, "{input} {witness:?}");
}
fn quadratic_split(input: &str) -> Solution {
    let solution = solve_for(input, "x");
    let all = branches(&solution);
    assert_eq!(all.len(), 3, "{input}");
    let ops = guard_ops(all);
    for op in [RelOp::Lt, RelOp::Eq, RelOp::Gt] { assert_eq!(ops.iter().filter(|f| **f == op).count(), 1, "{input}"); }
    assert_eq!(verify(&solution).branch_reports.len(), 3, "{input}");
    solution
}
fn linear_split(input: &str, witnesses: &[&[(&str, i64)]]) -> Solution {
    let solution = solve_for(input, "x");
    let all = branches(&solution);
    assert_eq!(all.len(), 4, "{input}");
    let mut hit = witnesses.iter().map(|w| index_matching(all, &values(w))).collect::<Vec<_>>();
    hit.sort_unstable();
    assert_eq!(hit, vec![0, 1, 2, 3], "{input}");
    assert_eq!(verify(&solution).branch_reports.len(), 4, "{input}");
    solution
}
fn assert_all_five_methods(solution: &Solution) {
    assert_eq!(solution.alternatives.len(), 4);
    let mut methods = std::iter::once(solution.method).chain(solution.alternatives.iter().map(|a| a.method)).collect::<Vec<_>>();
    methods.sort_unstable();
    assert_eq!(methods, [MethodId::SystemGaussian, MethodId::SystemSubstitution, MethodId::SystemElimination,
        MethodId::SystemCramer, MethodId::SystemMatrixInverse]);
    for alternative in &solution.alternatives {
        assert_eq!(alternative.confidence, Confidence::Proved);
        assert_eq!(alternative.answer, solution.answer);
    }
}
fn system_assignments(solution: &Solution) -> &BTreeMap<SymbolId, Expr> {
    match &solution.answer { Answer::SystemSolution { assignments, .. } => assignments, other => panic!("expected system, got {other:?}") }
}
fn six_witnesses() -> [[(&'static str, i64); 3]; 6] {
    [[("a", 0), ("b", 0), ("c", 0)], [("a", 0), ("b", 0), ("c", 5)], [("a", 0), ("b", 2), ("c", -6)],
     [("a", 1), ("b", 0), ("c", 1)], [("a", 1), ("b", -2), ("c", 1)], [("a", 1), ("b", -5), ("c", 6)]]
}

#[test] fn quadratic_equation_has_six_verified_branches() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    assert_eq!(solution.method, MethodId::ParametricStandard);
    assert_eq!(branches(&solution).len(), 6);
    let report = verify(&solution);
    assert_eq!(report.branch_reports.len(), 6);
    assert!(report.branch_reports.iter().all(|b| b.passed()));
}
#[test] fn quadratic_equation_every_witness_selects_one_branch() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    for witness in six_witnesses() { let _ = index_matching(branches(&solution), &values(&witness)); }
}
#[test] fn quadratic_equation_branch_answers_are_hand_verified() {
    let solution = solve_for("{a*x^2+b*x+c=0}", "x");
    let all = branches(&solution);
    assert!(matches!(&*select(all, &[("a", 0), ("b", 0), ("c", 0)]).answer, Answer::Identity(_)));
    assert!(matches!(&*select(all, &[("a", 0), ("b", 0), ("c", 5)]).answer, Answer::NoSolution { .. }));
    assert_eq!(surd_roots(&select(all, &[("a", 0), ("b", 2), ("c", -6)]).answer, &values(&[("a", 0), ("b", 2), ("c", -6)])),
        Some(vec![(QuadSurd::from_rat(&Rat::from_i64(3)), 1)]));
    assert!(matches!(&*select(all, &[("a", 1), ("b", 0), ("c", 1)]).answer, Answer::NoSolution { .. }));
    assert_eq!(surd_roots(&select(all, &[("a", 1), ("b", -2), ("c", 1)]).answer, &values(&[("a", 1), ("b", -2), ("c", 1)])),
        Some(vec![(QuadSurd::from_rat(&Rat::from_i64(1)), 2)]));
    assert_eq!(surd_roots(&select(all, &[("a", 1), ("b", -5), ("c", 6)]).answer, &values(&[("a", 1), ("b", -5), ("c", 6)])),
        Some(vec![(QuadSurd::from_rat(&Rat::from_i64(2)), 1), (QuadSurd::from_rat(&Rat::from_i64(3)), 1)]));
}
#[test] fn x2_plus_ax_plus_one_has_three_verified_branches() {
    let solution = solve_for("{x^2+a*x+1=0}", "x");
    let all = branches(&solution);
    assert_eq!(all.len(), 3);
    let ops = guard_ops(all);
    for op in [RelOp::Lt, RelOp::Eq, RelOp::Gt] { assert_eq!(ops.iter().filter(|f| **f == op).count(), 1); }
    assert_eq!(verify(&solution).branch_reports.len(), 3);
}
#[test] fn x2_plus_ax_plus_one_witnesses_are_hand_verified() {
    let solution = solve_for("{x^2+a*x+1=0}", "x");
    let all = branches(&solution);
    assert!(matches!(&*select(all, &[("a", 0)]).answer, Answer::NoSolution { .. }));
    assert_eq!(surd_roots(&select(all, &[("a", 2)]).answer, &values(&[("a", 2)])),
        Some(vec![(QuadSurd::from_rat(&Rat::from_i64(-1)), 2)]));
    let minus = QuadSurd::new(Rat::new(Int::from_i64(-3), Int::from_i64(2)).unwrap(),
        Rat::new(Int::from_i64(-1), Int::from_i64(2)).unwrap(), Int::from_i64(5)).unwrap();
    let plus = QuadSurd::new(Rat::new(Int::from_i64(-3), Int::from_i64(2)).unwrap(),
        Rat::new(Int::from_i64(1), Int::from_i64(2)).unwrap(), Int::from_i64(5)).unwrap();
    assert_eq!(surd_roots(&select(all, &[("a", 3)]).answer, &values(&[("a", 3)])), Some(vec![(minus, 1), (plus, 1)]));
}
#[test] fn solve_for_y_returns_bare_root_set() {
    let solution = solve_for("{2x+3y=6}", "y");
    assert_eq!(solution.method, MethodId::ParametricStandard);
    let Answer::RootSet { roots, .. } = &solution.answer else { panic!("expected root set") };
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].multiplicity, 1);
    assert_eq!(roots[0].expr, canon(&expr("{2 - (2/3)*x}")).unwrap());
}
#[test] fn ay_bx_c_has_three_verified_branches() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    assert_eq!(branches(&solution).len(), 3);
    assert_eq!(verify(&solution).branch_reports.len(), 3);
}
#[test] fn ay_bx_c_witnesses_cover_identity_no_solution_and_root() {
    let solution = solve_for("{a*y+b*x=c}", "y");
    let all = branches(&solution);
    assert!(matches!(&*select(all, &[("a", 0), ("b", 0), ("c", 0), ("x", 0)]).answer, Answer::Identity(_)));
    assert!(matches!(&*select(all, &[("a", 0), ("b", 1), ("c", 2), ("x", 3)]).answer, Answer::NoSolution { .. }));
    assert!(matches!(&*select(all, &[("a", 2), ("b", 1), ("c", 5), ("x", 1)]).answer, Answer::RootSet { .. }));
}
#[test] fn x2_gt_a_exact_three_branch_split() {
    quadratic_split("{x^2>a}");
    assert_witness("{x^2>a}", &[("a", -2)], &["(-inf, +inf)"]);
    assert_witness("{x^2>a}", &[("a", 0)], &["(-inf, 0)", "(0, +inf)"]);
    assert_witness("{x^2>a}", &[("a", 4)], &["(-inf, -2)", "(2, +inf)"]);
}
#[test] fn x2_ge_a_exact_three_branch_split() {
    quadratic_split("{x^2>=a}");
    assert_witness("{x^2>=a}", &[("a", -2)], &["(-inf, +inf)"]);
    assert_witness("{x^2>=a}", &[("a", 0)], &["(-inf, +inf)"]);
    assert_witness("{x^2>=a}", &[("a", 4)], &["(-inf, -2]", "[2, +inf)"]);
}
#[test] fn x2_lt_a_exact_three_branch_split() {
    quadratic_split("{x^2<a}");
    assert_witness("{x^2<a}", &[("a", -2)], &["NoSolution"]);
    assert_witness("{x^2<a}", &[("a", 0)], &["NoSolution"]);
    assert_witness("{x^2<a}", &[("a", 4)], &["(-2, 2)"]);
}
#[test] fn x2_le_a_exact_three_branch_split() {
    quadratic_split("{x^2<=a}");
    assert_witness("{x^2<=a}", &[("a", -2)], &["NoSolution"]);
    assert_witness("{x^2<=a}", &[("a", 0)], &["[0, 0]"]);
    assert_witness("{x^2<=a}", &[("a", 4)], &["[-2, 2]"]);
}
#[test] fn ax_gt_b_exact_four_branch_split() {
    let witnesses: [&[(&str, i64)]; 4] = [&[("a", 2), ("b", 1)], &[("a", -2), ("b", 1)], &[("a", 0), ("b", -1)], &[("a", 0), ("b", 1)]];
    linear_split("{a*x>b}", &witnesses);
    assert_witness("{a*x>b}", witnesses[0], &["(1/2, +inf)"]);
    assert_witness("{a*x>b}", witnesses[1], &["(-inf, -1/2)"]);
    assert_witness("{a*x>b}", witnesses[2], &["(-inf, +inf)"]);
    assert_witness("{a*x>b}", witnesses[3], &["NoSolution"]);
}
#[test] fn ax_plus_b_ge_zero_exact_four_branch_split() {
    let witnesses: [&[(&str, i64)]; 4] = [&[("a", 2), ("b", 4)], &[("a", -2), ("b", 4)], &[("a", 0), ("b", 0)], &[("a", 0), ("b", -1)]];
    linear_split("{a*x+b>=0}", &witnesses);
    assert_witness("{a*x+b>=0}", witnesses[0], &["[-2, +inf)"]);
    assert_witness("{a*x+b>=0}", witnesses[1], &["(-inf, 2]"]);
    assert_witness("{a*x+b>=0}", witnesses[2], &["(-inf, +inf)"]);
    assert_witness("{a*x+b>=0}", witnesses[3], &["NoSolution"]);
}
#[test] fn unique_2x2_has_all_five_methods() { assert_all_five_methods(&solve_vars(UNIQUE_2X2, &["x", "y"])); }
#[test] fn unique_2x2_solution_values() {
    let solution = solve_vars(UNIQUE_2X2, &["x", "y"]);
    assert_eq!(system_assignments(&solution).get(&SymbolId::new("x")), Some(&Expr::int(2)));
    assert_eq!(system_assignments(&solution).get(&SymbolId::new("y")), Some(&Expr::int(1)));
}
#[test] fn unique_3x3_has_all_five_methods() { assert_all_five_methods(&solve_vars(UNIQUE_3X3, &["x", "y", "z"])); }
#[test] fn unique_3x3_solution_values() {
    let solution = solve_vars(UNIQUE_3X3, &["x", "y", "z"]);
    for name in ["x", "y", "z"] { assert_eq!(system_assignments(&solution).get(&SymbolId::new(name)), Some(&Expr::int(2))); }
}
#[test] fn underdetermined_2x2_has_canonical_free_variable() {
    let solution = solve_vars("{system({=({x+y},{2})},{=({2x+2y},{4})})}", &["x", "y"]);
    let Answer::SystemSolution { assignments, free_vars, .. } = &solution.answer else { panic!("expected system") };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
    assert_eq!(assignments.get(&SymbolId::new("x")), Some(&Expr::add(vec![Expr::int(2), Expr::mul(vec![Expr::int(-1), Expr::sym("y")])])));
}
#[test] fn underdetermined_3x3_has_canonical_free_variable() {
    let input = "{system({=({x+y+z},{3})},{=({2x+2y+2z},{6})},{=({x-y},{1})})}";
    let solution = solve_vars(input, &["x", "y", "z"]);
    let Answer::SystemSolution { assignments, free_vars, .. } = &solution.answer else { panic!("expected system") };
    assert_eq!(free_vars, &[SymbolId::new("z")]);
    assert_eq!(assignments.len(), 2);
}
#[test] fn inconsistent_2x2_is_no_solution() {
    let solution = solve_vars("{system({=({x+y},{1})},{=({x+y},{2})})}", &["x", "y"]);
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
}
#[test] fn inconsistent_3x3_is_no_solution() {
    let solution = solve_vars("{system({=({x+y+z},{1})},{=({x+y+z},{2})},{=({x-y},{0})})}", &["x", "y", "z"]);
    assert!(matches!(solution.answer, Answer::NoSolution { .. }));
}
#[test] fn parametric_2x2_has_three_verified_branches() {
    let solution = solve_vars(FLAGSHIP_2X2, &["x", "y"]);
    assert_eq!(solution.method, MethodId::SystemParametric);
    assert_eq!(branches(&solution).len(), 3);
    assert_eq!(verify(&solution).branch_reports.len(), 3);
}
#[test] fn parametric_2x2_at_one_is_free_y() {
    let solution = solve_vars(FLAGSHIP_2X2, &["x", "y"]);
    let Answer::SystemSolution { assignments, free_vars, .. } = &*select(branches(&solution), &[("a", 1)]).answer else { panic!("expected system") };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
    assert_eq!(assignments.get(&SymbolId::new("x")), Some(&canon(&expr("{1-y}")).unwrap()));
}
#[test] fn parametric_2x2_at_minus_one_is_no_solution() {
    let solution = solve_vars(FLAGSHIP_2X2, &["x", "y"]);
    assert!(matches!(&*select(branches(&solution), &[("a", -1)]).answer, Answer::NoSolution { .. }));
}
#[test] fn parametric_2x2_generic_is_unique_third() {
    let solution = solve_vars(FLAGSHIP_2X2, &["x", "y"]);
    let assigned = assignments(select(branches(&solution), &[("a", 2)]), &values(&[("a", 2)])).unwrap();
    let third = canon(&expr("{1/3}")).unwrap();
    assert_eq!(assigned.get(&SymbolId::new("x")), Some(&third));
    assert_eq!(assigned.get(&SymbolId::new("y")), Some(&third));
}
#[test] fn parametric_3x3_has_three_verified_branches() {
    let solution = solve_vars(FLAGSHIP_3X3, &["x", "y", "z"]);
    assert_eq!(branches(&solution).len(), 3);
    assert_eq!(verify(&solution).branch_reports.len(), 3);
}
#[test] fn parametric_3x3_witnesses_cover_all_three_branches() {
    let solution = solve_vars(FLAGSHIP_3X3, &["x", "y", "z"]);
    let all = branches(&solution);
    let Answer::SystemSolution { assignments: at_one, free_vars, .. } = &*select(all, &[("a", 1)]).answer else { panic!("expected system") };
    assert_eq!(free_vars, &[SymbolId::new("y")]);
    assert_eq!(at_one.get(&SymbolId::new("z")), Some(&Expr::int(1)));
    assert!(matches!(&*select(all, &[("a", -1)]).answer, Answer::NoSolution { .. }));
    let assigned = assignments(select(all, &[("a", 2)]), &values(&[("a", 2)])).unwrap();
    assert_eq!(assigned.get(&SymbolId::new("x")), Some(&canon(&expr("{1/3}")).unwrap()));
    assert_eq!(assigned.get(&SymbolId::new("y")), Some(&canon(&expr("{1/3}")).unwrap()));
    assert_eq!(assigned.get(&SymbolId::new("z")), Some(&Expr::int(2)));
}
#[test] fn det_a2_plus_one_collapses_to_bare_solution() {
    let solution = solve_vars("{system({=({a*x-y},{1})},{=({x+a*y},{1})})}", &["x", "y"]);
    assert!(matches!(solution.answer, Answer::SystemSolution { .. }));
    assert_eq!(solution.method, MethodId::SystemParametric);
}
#[test] fn det_a2_minus_two_is_out_of_scope() {
    let problem = expr("{system({=({a*x+y},{1})},{=({2x+a*y},{1})})}");
    assert_eq!(solve(&problem, &opts(&["x", "y"])), Err(Unsupported::OutOfScope("det_irreducible_over_q")));
}
#[test] fn repeated_solves_are_byte_identical() {
    let cases = [("{x^2-5x+6=0}", Opts::new()), ("{a*x^2+b*x+c=0}", Opts::new().with_target_var(SymbolId::new("x"))),
        ("{x^2>a}", Opts::new().with_target_var(SymbolId::new("x"))), (UNIQUE_3X3, Opts::new()), (FLAGSHIP_2X2, opts(&["x", "y"]))];
    for (input, opts) in cases {
        let first = solve(&expr(input), &opts).unwrap();
        let second = solve(&expr(input), &opts).unwrap();
        assert_eq!(format!("{first:?}"), format!("{second:?}"), "{input}");
    }
}
} // mod acceptance
