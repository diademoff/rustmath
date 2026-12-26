//! Public API regressions for real parameter cells and quantified quadratic conditions.
#![allow(clippy::expect_used, clippy::panic)]

use crate::ast::{BranchConnector, CaseItem, StepDetail, SubProof, SubProofRole};
use crate::canon::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::UniPoly;
use crate::{
    Answer, BaseSet, Completeness, ConditionalBranch, Constraint, Expr, Interval, Opts, RelOp,
    Solution, SymbolId, parse_protocol, solve_with_report, to_expr, verify,
};

fn solve(input: &str) -> Solution {
    let expr = to_expr(&parse_protocol(input).expect("protocol")).expect("expression");
    let opts = Opts::new().with_target_var(SymbolId::new("x"));
    let (solution, report) = solve_with_report(&expr, &opts).expect("parametric solution");
    assert!(report.passed(), "{input}: {report:?}");
    solution
}

fn selected(branch: &ConditionalBranch, a: i64) -> bool {
    branch.condition.guards().iter().all(|guard| {
        let p = UniPoly::from_expr(guard.lhs(), &SymbolId::new("a"))
            .expect("guard conversion")
            .expect("polynomial guard");
        assert_eq!(p.degree(), Some(1), "explicit parameter boundaries");
        let v = p.eval_rat(&Rat::from_i64(a)).expect("guard value");
        let zero = Rat::zero();
        match guard.op() {
            RelOp::Eq => v == zero,
            RelOp::Neq => v != zero,
            RelOp::Lt => v < zero,
            RelOp::Le => v <= zero,
            RelOp::Gt => v > zero,
            RelOp::Ge => v >= zero,
        }
    })
}

fn at(solution: &Solution, a: i64) -> &Answer {
    let Answer::Conditional { branches } = &solution.answer else {
        panic!("expected parameter partition")
    };
    let mut hits = branches.iter().filter(|b| selected(b, a));
    let hit = hits.next().expect("uncovered parameter");
    assert!(hits.next().is_none(), "overlap at a={a}");
    &hit.answer
}

fn branch_mut(sol: &mut Solution, a: i64) -> &mut ConditionalBranch {
    let Answer::Conditional { branches } = &mut sol.answer else {
        panic!("partition")
    };
    branches
        .iter_mut()
        .find(|b| selected(b, a))
        .expect("branch")
}

#[test]
fn distinct_real_roots_and_degree_drops() {
    // D = 12(16-a²); the equation is linear at a = ±2.
    let mut sol = solve("{(a^2-4)*x^2+12*x+3=0}");
    for a in -5_i64..=5 {
        let expected: &[u8] = match a.abs() {
            5 => &[],
            4 => &[2],
            2 => &[1],
            _ => &[1, 1],
        };
        match at(&sol, a) {
            Answer::NoSolution {
                base_set: BaseSet::Real,
            } => assert!(expected.is_empty()),
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            } => {
                assert!(!roots.is_empty());
                assert!(
                    roots
                        .iter()
                        .map(|r| r.multiplicity)
                        .eq(expected.iter().copied())
                );
            }
            other => panic!("a={a}: {other:?}"),
        }
    }
    let Answer::Conditional { branches } = &mut sol.answer else {
        panic!("partition")
    };
    branches.retain(|b| !selected(b, 4));
    assert!(!verify(&sol).passed(), "missing tangency");
}

#[test]
fn vanishing_coefficients_distinguish_identity_from_contradiction() {
    let sol = solve("{(a^2-4)*x^2+a-2=0}");
    assert!(matches!(at(&sol, 2), Answer::Identity(_)));
    assert!(matches!(
        at(&sol, -2),
        Answer::NoSolution {
            base_set: BaseSet::Real
        }
    ));
}

#[test]
fn identically_zero_discriminant_keeps_degree_drops() {
    let eq = solve("{(a^2-4)*x^2=0}");
    let gt = solve("{(a^2-4)*x^2>0}");
    for a in -3_i64..=3 {
        if a.abs() == 2 {
            assert!(matches!(at(&eq, a), Answer::Identity(_)));
        } else {
            let Answer::RootSet { roots, .. } = at(&eq, a) else {
                panic!("roots")
            };
            assert_eq!(roots.len(), 1);
            assert_eq!(roots[0].expr, Expr::int(0));
            assert_eq!(roots[0].multiplicity, 2);
        }
        let empty = matches!(at(&gt, a), Answer::NoSolution { .. });
        assert_eq!(empty, a.abs() <= 2);
    }
}

#[test]
fn downward_parabola_has_ordered_open_endpoints_and_a_left_ray_at_degree_drop() {
    let sol = solve("{(a^2-4)*x^2-12*x+3>0}");
    for a in [-2, 0, 2] {
        let Answer::IntervalSet { intervals, .. } = at(&sol, a) else {
            panic!("intervals")
        };
        let [i] = intervals.as_slice() else {
            panic!("one interval")
        };
        if a != 0 {
            assert_eq!(i.lower(), &crate::Bound::neg_inf());
            assert_eq!(i.upper(), &crate::Bound::open(Expr::rat(1, 4)));
            continue;
        }
        for (bound, sign) in [(i.lower(), -1), (i.upper(), 1)] {
            assert!(!bound.is_inclusive());
            let crate::Endpoint::Finite(e) = bound.endpoint() else {
                panic!("finite")
            };
            let zero = QuadSurd::from_rat(&Rat::zero());
            let v = crate::verify::eval_at_point(e, &SymbolId::new("a"), &zero).expect("root");
            let center = Rat::new(Int::from_i64(-3), Int::from_i64(2)).expect("center");
            assert_eq!(
                v,
                QuadSurd::new(center, Rat::from_i64(sign), Int::from_i64(3)).expect("surd")
            );
        }
    }
}

#[test]
fn branch_domains_cannot_cancel_away_a_pole_at_the_degree_drop() {
    let sol = solve("{(a^2-4)*x^2+a-2=0}");
    for mode in ["missing", "pole", "extra", "redundant"] {
        let mut bad = sol.clone();
        let branch = branch_mut(&mut bad, 2);
        let lhs = branch
            .condition
            .guards()
            .iter()
            .next()
            .expect("guard")
            .lhs()
            .clone();
        let d = &mut branch.domain;
        match mode {
            "missing" => d.constraints.clear(),
            "pole" => {
                d.constraints.clear();
                let square = Expr::pow(lhs.clone(), Expr::int(2));
                let reciprocal = Expr::pow(lhs, Expr::int(-1));
                d.insert(Constraint::zero(Expr::mul(vec![square, reciprocal])));
            }
            "extra" => d.insert(Constraint::non_zero(Expr::Symbol(SymbolId::new("x")))),
            _ => d.insert(Constraint::non_negative(lhs)),
        }
        assert_eq!(verify(&bad).passed(), mode == "redundant", "{mode}");
    }
}

#[test]
fn universal_and_existential_thresholds() {
    for (op, positive, strict) in [
        (">", true, true),
        (">=", true, false),
        ("<", false, true),
        ("<=", false, false),
    ] {
        let mut sol = solve(&format!("{{(a^2-4)*x^2+12*x+3{op}0}}"));
        for a in -5_i64..=5 {
            let (all, any) = match at(&sol, a) {
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                } => (false, false),
                Answer::IntervalSet { var, intervals } => {
                    assert_eq!(var, &SymbolId::new("x"));
                    assert!(!intervals.is_empty());
                    (intervals.as_slice() == [Interval::all_reals()], true)
                }
                other => panic!("{op} at a={a}: {other:?}"),
            };
            assert_eq!(all, positive && (a.abs() > 4 || (!strict && a.abs() == 4)));
            assert_eq!(any, positive || a.abs() < 4 || (!strict && a.abs() == 4));
        }
        let hit = branch_mut(&mut sol, 4);
        *hit.answer = if positive {
            Answer::NoSolution {
                base_set: BaseSet::Real,
            }
        } else {
            Answer::IntervalSet {
                var: SymbolId::new("x"),
                intervals: vec![Interval::all_reals()],
            }
        };
        assert!(!verify(&sol).passed(), "forged quantifier at tangency");
    }
}

#[test]
fn rejects_forged_multiplicity_with_unchanged_root() {
    let mut sol = solve("{(4-a^2)*x^2-12*x-3=0}");
    let hit = branch_mut(&mut sol, -4);
    let Answer::RootSet { roots, .. } = hit.answer.as_mut() else {
        panic!("roots")
    };
    roots.first_mut().expect("root").multiplicity = 1;
    assert!(!verify(&sol).passed());
}

fn nested(sol: Solution) -> bool {
    let problem = Expr::add(vec![Expr::int(2), Expr::int(3)]);
    let (mut parent, _) = solve_with_report(&problem, &Opts::default()).expect("arithmetic");
    let proof = SubProof {
        role: SubProofRole::SystemEliminated,
        problem: sol.problem,
        method: sol.method,
        target_vars: sol.target_vars,
        domain: sol.domain,
        steps: sol.steps,
        answer: sol.answer,
        confidence: sol.confidence,
    };
    let step = parent.steps.last_mut().expect("arithmetic step");
    step.detail = Some(StepDetail::SubProof(Box::new(proof)));
    verify(&parent).passed()
}

#[test]
fn nested_splits_also_verify_the_answer_of_each_branch() {
    let mut sol = solve("{(a^2-4)*x^2+12*x+3=0}");
    assert!(nested(sol.clone()));
    let hit = branch_mut(&mut sol, 2);
    let Answer::RootSet { roots, .. } = hit.answer.as_mut() else {
        panic!("linear solution")
    };
    roots[0].expr = Expr::int(7);
    assert!(!nested(sol.clone()));
    for targets in [vec![], vec!["x", "a"], vec!["a"], vec!["z"]] {
        sol.target_vars = targets.into_iter().map(SymbolId::new).collect();
        assert!(!nested(sol.clone()), "{:?}", sol.target_vars);
    }
}

#[test]
fn nested_split_cannot_reuse_branches_when_critical_points_are_irrational() {
    for replacement in ["{(a^2-4)*x^2+11*x+3=0}", "{(a^2-2)*x^2+12*x+3=0}"] {
        let mut sol = solve("{(a^2-4)*x^2+12*x+3=0}");
        let raw = parse_protocol(replacement).expect("protocol");
        sol.problem = to_expr(&raw).expect("expression");
        let mut split = sol.steps.pop().expect("split");
        split.before = sol.problem.clone();
        split.after = sol.problem.clone();
        sol.steps = vec![split];
        assert!(!nested(sol), "{replacement}");
    }
}

#[test]
fn nested_split_must_preserve_the_problem_on_both_sides() {
    let mut sol = solve("{(a^2-4)*x^2+12*x+3=0}");
    let split = sol.steps.last_mut().expect("split");
    split.before = Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1));
    split.after = split.before.clone();
    assert!(!nested(sol));
}

fn swap_leaves(items: &mut [CaseItem]) {
    for item in items {
        match item {
            CaseItem::Group { children, .. } => swap_leaves(children),
            CaseItem::ConditionalLeaf { branch_index } if matches!(*branch_index, 5 | 7) => {
                *branch_index = 12 - *branch_index;
            }
            _ => {}
        }
    }
}

#[test]
fn case_tree_matches_guard_paths_and_covers_each_branch_once() {
    let sol = solve("{(a^2-4)*x^2+12*x+3=0}");
    for mode in ["swap", "drop", "dup", "and", "guard"] {
        let mut bad = sol.clone();
        let step = bad.steps.last_mut().expect("step");
        let Some(StepDetail::CaseSplit {
            items, connector, ..
        }) = &mut step.detail
        else {
            panic!("case tree")
        };
        match mode {
            "swap" => swap_leaves(items),
            "drop" => {
                items.pop();
            }
            "dup" => items.push(items[0].clone()),
            "and" => *connector = BranchConnector::And,
            _ => {
                let CaseItem::Group { guard, .. } = &mut items[0] else {
                    panic!("guard")
                };
                *guard = crate::ast::Guard::zero(Expr::int(0));
            }
        }
        assert_ne!(bad.steps, sol.steps, "{mode}");
        assert!(!verify(&bad).passed(), "{mode}");
    }
}

#[test]
fn split_step_cannot_introduce_an_unrelated_equation() {
    for input in ["{(a^2-4)*x^2+12*x+3=0}", "{(a^2-4)*x^2+12*x+3>0}"] {
        let mut sol = solve(input);
        let split = sol.steps.last_mut().expect("split");
        split.after = Expr::rel(RelOp::Eq, Expr::int(0), Expr::int(1));
        assert!(!verify(&sol).passed(), "{input}");
    }
}
