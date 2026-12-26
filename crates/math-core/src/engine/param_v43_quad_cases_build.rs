//! Symbolic branch-answer and `Answer::Conditional` assembly helpers
//! for Part B parametric factored polynomial and rational problems.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Completeness, Condition, ConditionalBranch, Confidence, Domain, Expr,
    Interval, MAX_CONDITIONAL_BRANCHES, MethodId, Obligation, RelOp, Report, Root, RuleId,
    Solution, Step, SymbolId,
};
use crate::poly::multivar::MultiPoly;
use crate::verify::verify;

use super::super::ineq_param::ratio;
use super::super::parametric_helpers::{case_split_detail, substitute_into};
use super::alg::rel_holds;
use super::cases_dom::{
    build_branch_domain, constant_root_bindings, intrinsic_domain, substitute_branch_answer,
};

/// One symbolic root/pole group after merging colliding factors on a branch.
#[derive(Clone, Debug)]
pub(super) struct RootGroup {
    pub(super) expr: Expr,
    pub(super) num_mult: u32,
    pub(super) den_mult: u32,
}

/// One raw branch before final `ConditionalBranch` construction.
pub(super) struct RawBranch {
    pub(super) condition: Condition,
    pub(super) answer: Answer,
    pub(super) obligation: Obligation,
}

/// Builds the exact `Answer` and `Obligation` from an ordered list of root groups
/// and the leading sign (`lead_sign`: `Greater` = positive, `Less` = negative, `Equal` = zero).
pub(super) fn answer_from_sign_chart(
    op: RelOp,
    var: &SymbolId,
    lead_sign: Ordering,
    groups: &[RootGroup],
) -> Option<(Answer, Obligation)> {
    if lead_sign == Ordering::Equal {
        return constant_zero_answer(op, var, groups);
    }
    if op == RelOp::Eq {
        return eq_answer_from_groups(groups);
    }
    let total_odd: usize = groups
        .iter()
        .filter(|g| (g.num_mult + g.den_mult) % 2 == 1)
        .count();
    let mut cur_sign = if total_odd % 2 == 1 {
        lead_sign.reverse()
    } else {
        lead_sign
    };
    let mut open_holds = Vec::with_capacity(groups.len() + 1);
    open_holds.push(rel_holds(op, cur_sign));
    let mut pt_holds = Vec::with_capacity(groups.len());
    for g in groups {
        pt_holds.push(g.den_mult == 0 && rel_holds(op, Ordering::Equal));
        if (g.num_mult + g.den_mult) % 2 == 1 {
            cur_sign = cur_sign.reverse();
        }
        open_holds.push(rel_holds(op, cur_sign));
    }
    let intervals = intervals_from_groups(groups, &open_holds, &pt_holds)?;
    if intervals.is_empty() {
        return Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ));
    }
    Some((
        Answer::IntervalSet {
            var: var.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    ))
}

fn intervals_from_groups(
    groups: &[RootGroup],
    open_holds: &[bool],
    pt_holds: &[bool],
) -> Option<Vec<Interval>> {
    let mut intervals = Vec::new();
    let mut cur_lo: Option<Bound> = if open_holds[0] {
        Some(Bound::neg_inf())
    } else {
        None
    };
    for (i, g) in groups.iter().enumerate() {
        let e = g.expr.clone();
        match (cur_lo.take(), pt_holds[i], open_holds[i + 1]) {
            (Some(lo), true, true) => cur_lo = Some(lo),
            (Some(lo), true, false) => intervals.push(Interval::new(lo, Bound::closed(e)).ok()?),
            (Some(lo), false, true) => {
                intervals.push(Interval::new(lo, Bound::open(e.clone())).ok()?);
                cur_lo = Some(Bound::open(e));
            }
            (Some(lo), false, false) => intervals.push(Interval::new(lo, Bound::open(e)).ok()?),
            (None, true, true) => cur_lo = Some(Bound::closed(e)),
            (None, true, false) => intervals.push(Interval::point(e)),
            (None, false, true) => cur_lo = Some(Bound::open(e)),
            (None, false, false) => {}
        }
    }
    if let Some(lo) = cur_lo {
        intervals.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    }
    Some(intervals)
}

fn constant_zero_answer(
    op: RelOp,
    var: &SymbolId,
    groups: &[RootGroup],
) -> Option<(Answer, Obligation)> {
    if !rel_holds(op, Ordering::Equal) {
        return Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ));
    }
    if op == RelOp::Eq {
        return Some((Answer::Identity(Domain::real()), Obligation::IdentityProof));
    }
    let poles: Vec<&Expr> = groups
        .iter()
        .filter(|g| g.den_mult > 0)
        .map(|g| &g.expr)
        .collect();
    if poles.is_empty() {
        return Some((
            Answer::IntervalSet {
                var: var.clone(),
                intervals: vec![Interval::all_reals()],
            },
            Obligation::IntervalSignProof,
        ));
    }
    let mut intervals = Vec::with_capacity(poles.len() + 1);
    let mut lo = Bound::neg_inf();
    for p in poles {
        intervals.push(Interval::new(lo, Bound::open(p.clone())).ok()?);
        lo = Bound::open(p.clone());
    }
    intervals.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    Some((
        Answer::IntervalSet {
            var: var.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    ))
}

fn eq_answer_from_groups(groups: &[RootGroup]) -> Option<(Answer, Obligation)> {
    let mut roots = Vec::new();
    let mut total_deg = 0_u8;
    for g in groups {
        if g.num_mult > 0 && g.den_mult == 0 {
            let mult = u8::try_from(g.num_mult).ok()?;
            total_deg = total_deg.saturating_add(mult);
            roots.push(Root {
                expr: g.expr.clone(),
                multiplicity: mult,
            });
        }
    }
    if roots.is_empty() {
        return Some((
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        ));
    }
    roots.sort_by(|a, b| a.expr.cmp(&b.expr));
    Some((
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
        Obligation::RootIsolation {
            degree: total_deg.max(1),
        },
    ))
}

/// Canonical symbolic root expression `-c0 / c1`.
pub(super) fn symbolic_root_expr(c1: &MultiPoly, c0: &MultiPoly) -> Option<Expr> {
    let neg_c0 = c0.checked_neg().ok()?;
    ratio(&neg_c0, c1).ok()
}

/// Assembles and independently verifies a complete `Answer::Conditional` solution.
pub(super) fn finalize_conditional(
    problem: &Expr,
    var: &SymbolId,
    op: RelOp,
    mut branches: Vec<RawBranch>,
) -> Option<(Solution, Report)> {
    if branches.is_empty() || branches.len() > MAX_CONDITIONAL_BRANCHES {
        return None;
    }
    branches.sort_by(|l, r| l.condition.cmp(&r.condition));
    let intrinsic = intrinsic_domain(problem);
    let entries: Vec<(Condition, usize)> = branches
        .iter()
        .enumerate()
        .map(|(i, b)| (b.condition.clone(), i))
        .collect();
    let mut cond_branches = Vec::with_capacity(branches.len());
    for raw in branches {
        cond_branches.push(build_cond_branch(problem, &intrinsic, raw)?);
    }
    let top_step = Step::conclusion(
        RuleId::new("param_v43_quad_split"),
        problem.clone(),
        problem.clone(),
        Obligation::ParametricCaseSplit,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(case_split_detail(entries));
    let method = if op == RelOp::Eq {
        MethodId::ParametricStandard
    } else {
        MethodId::InequalityParametric
    };
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars: vec![var.clone()],
        steps: vec![top_step],
        answer: Answer::Conditional {
            branches: cond_branches,
        },
        alternatives: Vec::new(),
        domain: intrinsic,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn build_cond_branch(
    problem: &Expr,
    intrinsic: &Domain,
    raw: RawBranch,
) -> Option<ConditionalBranch> {
    let bindings = constant_root_bindings(&raw.condition);
    let sub_prob = substitute_into(problem, &bindings);
    let sub_ans = substitute_branch_answer(&raw.answer, &bindings)?;
    let dom = build_branch_domain(intrinsic, &raw.condition, &bindings);
    let ans = match sub_ans {
        Answer::Identity(_) => Answer::Identity(dom.clone()),
        other => other,
    };
    let step = Step::conclusion(
        RuleId::new("param_v43_quad_case"),
        sub_prob.clone(),
        sub_prob,
        raw.obligation,
        Confidence::Proved,
        Vec::new(),
    );
    Some(ConditionalBranch::new(
        raw.condition,
        vec![step],
        ans,
        dom,
        Confidence::Proved,
    ))
}
