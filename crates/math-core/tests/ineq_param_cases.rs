//! Parametric inequality case analysis with branch witnesses and fuzz sweeps.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, Bound, ConditionalBranch, Confidence, Constraint, Endpoint, Expr, Guard, Interval,
    MethodId, Opts, RelOp, Solution, SymbolId,
};
use math_core::num::Rat;
use math_core::poly::multivar::MultiPoly;
use math_core::{canon, parse_protocol, solve, to_expr, verify};

fn expression(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

fn solve_for(input: &str) -> Solution {
    let solution = solve(
        &expression(input),
        &Opts::new().with_target_var(SymbolId::new("x")),
    )
    .unwrap();
    assert!(verify(&solution).passed(), "{input}");
    assert_eq!(solution.confidence, Confidence::Proved, "{input}");
    solution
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

fn sub_bound(bound: &Bound, bindings: &BTreeMap<SymbolId, Rat>) -> Bound {
    match bound.endpoint() {
        Endpoint::NegInf => Bound::neg_inf(),
        Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(expr) => {
            let value = canon(&substitute(expr, bindings)).unwrap();
            if bound.is_inclusive() {
                Bound::closed(value)
            } else {
                Bound::open(value)
            }
        }
        _ => bound.clone(),
    }
}

fn intervals_of(answer: &Answer, bindings: &BTreeMap<SymbolId, Rat>) -> Option<Vec<String>> {
    match answer {
        Answer::IntervalSet { intervals, .. } => Some(
            intervals
                .iter()
                .map(|interval| {
                    Interval::new(
                        sub_bound(interval.lower(), bindings),
                        sub_bound(interval.upper(), bindings),
                    )
                    .unwrap()
                    .to_string()
                })
                .collect(),
        ),
        Answer::NoSolution { .. } => Some(vec!["NoSolution".to_string()]),
        _ => None,
    }
}

fn numeric_intervals(input: &str, bindings: &BTreeMap<SymbolId, Rat>) -> Option<Vec<String>> {
    let problem = substitute(&expression(input), bindings);
    let solution = solve(&problem, &Opts::new().with_target_var(SymbolId::new("x"))).ok()?;
    assert!(verify(&solution).passed(), "{input} numeric witness");
    intervals_of(&solution.answer, &BTreeMap::new())
}

fn assert_witness(input: &str, witness: &[(&str, i64)], expected: &[&str]) {
    let solution = solve_for(input);
    let bindings = values(witness);
    let branch = matching(branches(&solution), &bindings);
    let actual = intervals_of(&branch.answer, &bindings).expect("interval branch");
    let expected = expected
        .iter()
        .map(|value| (*value).to_string())
        .collect::<Vec<_>>();
    assert_eq!(actual, expected, "{input} {witness:?}");
    if let Some(numeric) = numeric_intervals(input, &bindings) {
        assert_eq!(actual, numeric, "{input} {witness:?} numeric");
    }
}

fn lcg(seed: &mut u64) -> i64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    i64::try_from((*seed >> 33) % 11).unwrap() - 5
}

fn fuzz_witness(input: &str, seed: u64, params: &[&str]) {
    let solution = solve_for(input);
    let mut seed = seed;
    for _ in 0..200 {
        let pairs = params
            .iter()
            .map(|name| (*name, lcg(&mut seed)))
            .collect::<Vec<_>>();
        let bindings = values(&pairs);
        let branch = matching(branches(&solution), &bindings);
        let expected = intervals_of(&branch.answer, &bindings).expect("interval branch");
        if let Some(numeric) = numeric_intervals(input, &bindings) {
            assert_eq!(expected, numeric, "{input} {pairs:?}");
        }
    }
}

#[rustfmt::skip]
mod quadratic {
    use super::*;
    macro_rules! quadratic_level {
        ($(($name:ident, $input:literal, $expected:literal)),+ $(,)?) => {
            $(
                #[test] fn $name() { assert_witness($input, &[("a", -2)], &[$expected]); }
            )+
        };
    }
    quadratic_level!(
        (gt_negative, "{x^2>a}", "(-inf, +inf)"),
        (ge_negative, "{x^2>=a}", "(-inf, +inf)"),
        (lt_negative, "{x^2<a}", "NoSolution"),
    );
    #[test] fn gt_zero_witness() { assert_witness("{x^2>a}", &[("a", 0)], &["(-inf, 0)", "(0, +inf)"]); }
    #[test] fn gt_positive_witness() { assert_witness("{x^2>a}", &[("a", 4)], &["(-inf, -2)", "(2, +inf)"]); }
    #[test] fn lt_positive_witness() { assert_witness("{x^2<a}", &[("a", 4)], &["(-2, 2)"]); }
    #[test] fn ge_zero_witness() { assert_witness("{x^2>=a}", &[("a", 0)], &["(-inf, +inf)"]); }
    #[test] fn ge_positive_witness() { assert_witness("{x^2>=a}", &[("a", 4)], &["(-inf, -2]", "[2, +inf)"]); }
    #[test] fn lt_zero_witness() { assert_witness("{x^2<a}", &[("a", 0)], &["NoSolution"]); }
    #[test] fn lt_negative_witness() { assert_witness("{x^2<a}", &[("a", -2)], &["NoSolution"]); }
    #[test] fn le_negative_witness() { assert_witness("{x^2<=a}", &[("a", -2)], &["NoSolution"]); }
    #[test] fn le_zero_witness() { assert_witness("{x^2<=a}", &[("a", 0)], &["[0, 0]"]); }
    #[test] fn le_positive_witness() { assert_witness("{x^2<=a}", &[("a", 4)], &["[-2, 2]"]); }
    #[test] fn every_problem_has_three_branches() {
        for input in ["{x^2>a}", "{x^2>=a}", "{x^2<a}", "{x^2<=a}"] {
            let solution = solve_for(input);
            assert_eq!(branches(&solution).len(), 3, "{input}");
            assert_eq!(verify(&solution).branch_reports.len(), 3, "{input}");
            assert!(verify(&solution).branch_reports.iter().all(math_core::ast::BranchReport::passed));
        }
    }
    #[test] fn guards_are_parameter_trichotomy() {
        let solution = solve_for("{x^2>a}");
        let ops = branches(&solution).iter().flat_map(|b| b.condition.guards().iter().map(Guard::op)).collect::<Vec<_>>();
        assert_eq!(ops.len(), 3);
        assert_eq!(ops.iter().filter(|op| **op == RelOp::Lt).count(), 1);
        assert_eq!(ops.iter().filter(|op| **op == RelOp::Eq).count(), 1);
        assert_eq!(ops.iter().filter(|op| **op == RelOp::Gt).count(), 1);
    }
    #[test] fn seeded_gt_sweep_matches_numeric() { fuzz_witness("{x^2>a}", 40, &["a"]); }
    #[test] fn seeded_ge_sweep_matches_numeric() { fuzz_witness("{x^2>=a}", 41, &["a"]); }
    #[test] fn seeded_lt_sweep_matches_numeric() { fuzz_witness("{x^2<a}", 42, &["a"]); }
    #[test] fn seeded_le_sweep_matches_numeric() { fuzz_witness("{x^2<=a}", 43, &["a"]); }
    #[test] fn shifted_shift_has_three_branches() {
        let solution = solve_for("{x^2+b<a}");
        assert_eq!(branches(&solution).len(), 3);
        let bindings = values(&[("a", 4), ("b", 1)]);
        let branch = matching(branches(&solution), &bindings);
        let expected = intervals_of(&branch.answer, &bindings).unwrap();
        assert_eq!(expected, numeric_intervals("{x^2+b<a}", &bindings).unwrap());
    }
    #[test] fn seeded_shift_sweep_matches_numeric() { fuzz_witness("{x^2+b<a}", 44, &["a", "b"]); }
    #[test] fn negative_leading_quadratic_flips_cleanly() {
        let solution = solve_for("{-x^2>a}");
        assert_eq!(branches(&solution).len(), 3);
        assert_witness("{-x^2>a}", &[("a", -4)], &["(-2, 2)"]);
        assert_witness("{-x^2>a}", &[("a", 0)], &["NoSolution"]);
    }
    #[test] fn neq_zero_branch_excludes_zero() {
        assert_witness("{x^2!=a}", &[("a", 0)], &["(-inf, 0)", "(0, +inf)"]);
    }
}

#[rustfmt::skip]
mod linear {
    use super::*;

    #[test] fn gt_has_four_branches() {
        let solution = solve_for("{a*x>b}");
        assert_eq!(branches(&solution).len(), 4);
        assert_eq!(verify(&solution).branch_reports.len(), 4);
    }
    #[test] fn gt_witnesses() {
        assert_witness("{a*x>b}", &[("a", 2), ("b", 1)], &["(1/2, +inf)"]);
        assert_witness("{a*x>b}", &[("a", -2), ("b", 1)], &["(-inf, -1/2)"]);
        assert_witness("{a*x>b}", &[("a", 0), ("b", -1)], &["(-inf, +inf)"]);
        assert_witness("{a*x>b}", &[("a", 0), ("b", 1)], &["NoSolution"]);
    }
    #[test] fn seeded_gt_sweep_matches_numeric() { fuzz_witness("{a*x>b}", 50, &["a", "b"]); }
    #[test] fn ge_has_four_branches() {
        assert_eq!(branches(&solve_for("{a*x+b>=0}")).len(), 4);
    }
    #[test] fn ge_witnesses() {
        assert_witness("{a*x+b>=0}", &[("a", 2), ("b", 4)], &["[-2, +inf)"]);
        assert_witness("{a*x+b>=0}", &[("a", -2), ("b", 4)], &["(-inf, 2]"]);
        assert_witness("{a*x+b>=0}", &[("a", 0), ("b", 0)], &["(-inf, +inf)"]);
        assert_witness("{a*x+b>=0}", &[("a", 0), ("b", -1)], &["NoSolution"]);
    }
    #[test] fn seeded_ge_sweep_matches_numeric() { fuzz_witness("{a*x+b>=0}", 51, &["a", "b"]); }
    #[test] fn lt_has_four_branches() {
        assert_eq!(branches(&solve_for("{a*x+b<0}")).len(), 4);
    }
    #[test] fn lt_witnesses() {
        assert_witness("{a*x+b<0}", &[("a", 2), ("b", 4)], &["(-inf, -2)"]);
        assert_witness("{a*x+b<0}", &[("a", -2), ("b", 4)], &["(2, +inf)"]);
        assert_witness("{a*x+b<0}", &[("a", 0), ("b", -1)], &["(-inf, +inf)"]);
        assert_witness("{a*x+b<0}", &[("a", 0), ("b", 1)], &["NoSolution"]);
    }
    #[test] fn seeded_lt_sweep_matches_numeric() { fuzz_witness("{a*x+b<0}", 52, &["a", "b"]); }
    #[test] fn le_has_four_branches() {
        assert_eq!(branches(&solve_for("{a*x+b<=0}")).len(), 4);
    }
    #[test] fn le_witnesses() {
        assert_witness("{a*x+b<=0}", &[("a", 2), ("b", 4)], &["(-inf, -2]"]);
        assert_witness("{a*x+b<=0}", &[("a", -2), ("b", 4)], &["[2, +inf)"]);
        assert_witness("{a*x+b<=0}", &[("a", 0), ("b", 0)], &["(-inf, +inf)"]);
        assert_witness("{a*x+b<=0}", &[("a", 0), ("b", 1)], &["NoSolution"]);
    }
    #[test] fn seeded_le_sweep_matches_numeric() { fuzz_witness("{a*x+b<=0}", 53, &["a", "b"]); }
}

#[rustfmt::skip]
mod structure {
    use super::*;

    #[test] fn parametric_method_is_selected() {
        assert_eq!(solve_for("{x^2>a}").method, MethodId::InequalityParametric);
        assert_eq!(solve_for("{a*x>b}").method, MethodId::InequalityParametric);
    }
    #[test] fn every_branch_has_a_step() {
        for input in ["{x^2>a}", "{x^2<a}", "{a*x>b}", "{a*x+b>=0}"] {
            for branch in branches(&solve_for(input)) {
                assert!(!branch.steps.is_empty(), "{input}");
                assert_eq!(branch.steps.last().unwrap().confidence, Confidence::Proved);
            }
        }
    }
    #[test] fn branch_domains_cover_conditions() {
        for branch in branches(&solve_for("{x^2>a}")) {
            for guard in branch.condition.guards() {
                let needed = match guard.op() {
                    RelOp::Eq => Constraint::zero(guard.lhs().clone()),
                    RelOp::Neq => Constraint::non_zero(guard.lhs().clone()),
                    RelOp::Gt => Constraint::positive(guard.lhs().clone()),
                    RelOp::Ge => Constraint::non_negative(guard.lhs().clone()),
                    RelOp::Lt => Constraint::negative(guard.lhs().clone()),
                    RelOp::Le => Constraint::non_negative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()])),
                    _ => continue,
                };
                assert!(branch.domain.constraints.contains(&needed));
            }
        }
    }
    #[test] fn branch_ordering_is_deterministic() {
        assert_eq!(solve_for("{x^2>a}").answer, solve_for("{x^2>a}").answer);
        assert_eq!(solve_for("{a*x>b}").answer, solve_for("{a*x>b}").answer);
    }
}
