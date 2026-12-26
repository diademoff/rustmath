//! Solution assembly and 1D cell coalescing for `param_v43_trans`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Bound, BranchConnector, CaseItem, CaseSplitKind, Completeness, Condition,
    ConditionalBranch, Confidence, Domain, Endpoint, Expr, Guard, Interval,
    MAX_CONDITIONAL_BRANCHES, MethodId, Obligation, RelOp, Report, Root, RuleId, Solution, Step,
    StepDetail, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::verify;

use super::build_dom::{apply_bindings, build_branch_domain, intrinsic_domain, substitute_answer};
use super::util::{clean_expr, rat_to_expr};

/// Raw branch prior to `ConditionalBranch` assembly and verification.
pub(super) struct RawBranch {
    pub(super) condition: Condition,
    pub(super) answer: Answer,
}

/// Builds a canonical monic linear guard `param - r <op> 0`.
pub(super) fn linear_guard(param: &SymbolId, op: RelOp, r: &Rat) -> Guard {
    let lhs = if r.is_zero() {
        Expr::Symbol(param.clone())
    } else {
        Expr::add(vec![Expr::Symbol(param.clone()), rat_to_expr(&r.neg_val())])
    };
    Guard::new(op, lhs)
}

/// Builds the condition for an open or half-open interval `(lo, hi)` on `param`.
pub(super) fn interval_condition(
    param: &SymbolId,
    lo: Option<(&Rat, bool)>,
    hi: Option<(&Rat, bool)>,
    extra: &[Guard],
) -> Condition {
    let mut guards: Vec<Guard> = extra.to_vec();
    if let Some((v, incl)) = lo {
        guards.push(linear_guard(
            param,
            if incl { RelOp::Ge } else { RelOp::Gt },
            v,
        ));
    }
    if let Some((v, incl)) = hi {
        guards.push(linear_guard(
            param,
            if incl { RelOp::Le } else { RelOp::Lt },
            v,
        ));
    }
    Condition::from_guards(guards)
}

/// Builds a point condition `param = r` plus any extra intrinsic guards.
pub(super) fn point_condition(param: &SymbolId, r: &Rat, extra: &[Guard]) -> Condition {
    let mut guards = extra.to_vec();
    guards.push(linear_guard(param, RelOp::Eq, r));
    Condition::from_guards(guards)
}

/// Assembles and independently verifies a Part A `Answer::Conditional` solution.
pub(super) fn finalize_conditional(
    problem: &Expr,
    var: &SymbolId,
    is_eq: bool,
    mut raw_branches: Vec<RawBranch>,
) -> Option<(Solution, Report)> {
    if raw_branches.is_empty() || raw_branches.len() > MAX_CONDITIONAL_BRANCHES {
        return None;
    }
    raw_branches.sort_by(|a, b| a.condition.cmp(&b.condition));
    let intrinsic = intrinsic_domain(problem);
    let mut branches = Vec::with_capacity(raw_branches.len());
    for raw in raw_branches {
        branches.push(build_branch(
            problem,
            &intrinsic,
            raw.condition,
            raw.answer,
        )?);
    }
    let top_step = build_top_split_step(problem, &branches);
    let method = if is_eq {
        MethodId::ParametricStandard
    } else {
        MethodId::InequalityParametric
    };
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars: vec![var.clone()],
        steps: vec![top_step],
        answer: Answer::Conditional { branches },
        alternatives: Vec::new(),
        domain: intrinsic,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn build_top_split_step(problem: &Expr, branches: &[ConditionalBranch]) -> Step {
    let items: Vec<CaseItem> = branches
        .iter()
        .enumerate()
        .map(|(idx, b)| {
            let leaf = CaseItem::ConditionalLeaf { branch_index: idx };
            wrap_guards(b.condition.guards().iter().cloned().collect(), leaf)
        })
        .collect();
    let detail = StepDetail::CaseSplit {
        kind: CaseSplitKind::ParametricTree,
        connector: BranchConnector::Or,
        items,
    };
    Step::conclusion(
        RuleId::new("param_v43_trans_split"),
        problem.clone(),
        problem.clone(),
        Obligation::ParametricCaseSplit,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(detail)
}

/// Assembles a standalone uniform Part A solution (e.g., `tan(x) >= a` or `(x - a)*2^x = 0`).
pub(super) fn finalize_uniform(
    problem: &Expr,
    var: &SymbolId,
    answer: Answer,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let domain = intrinsic_domain(problem);
    let obligation = obligation_for_answer(&answer);
    let step = Step::conclusion(
        RuleId::new("param_v43_trans_uniform"),
        problem.clone(),
        problem.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars: vec![var.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

/// Assembles and independently verifies a Part B solution solving for `param`.
pub(super) fn finalize_part_b(
    problem: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = part_b_answer(param, intervals);
    let step = Step::conclusion(
        RuleId::new("param_v43_trans_query"),
        problem.clone(),
        problem.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: problem.clone(),
        method: MethodId::InequalityParametric,
        target_vars: vec![param.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn part_b_answer(param: &SymbolId, intervals: Vec<Interval>) -> (Answer, Obligation) {
    if intervals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    if intervals.iter().all(is_point_interval) {
        let roots = intervals
            .into_iter()
            .filter_map(|iv| match iv.lower().endpoint() {
                Endpoint::Finite(e) => Some(Root {
                    expr: e.clone(),
                    multiplicity: 1,
                }),
                _ => None,
            })
            .collect();
        return (
            Answer::RootSet {
                roots,
                completeness: Completeness::Complete,
            },
            Obligation::DomainFilter {
                discarded: Vec::new(),
            },
        );
    }
    (
        Answer::IntervalSet {
            var: param.clone(),
            intervals,
        },
        Obligation::IntervalSignProof,
    )
}

fn is_point_interval(iv: &Interval) -> bool {
    iv.lower().is_inclusive()
        && iv.upper().is_inclusive()
        && matches!(
            (iv.lower().endpoint(), iv.upper().endpoint()),
            (Endpoint::Finite(l), Endpoint::Finite(r)) if l == r
        )
}

/// Assembles canonical coalesced intervals from sorted critical points and open/point flags.
pub(super) fn assemble_intervals(
    crit: &[QuadSurd],
    open_holds: &[bool],
    pt_holds: &[bool],
) -> Option<Vec<Interval>> {
    if open_holds.len() != crit.len() + 1 || pt_holds.len() != crit.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut cur_lo: Option<Bound> = open_holds[0].then(Bound::neg_inf);
    for (i, c) in crit.iter().enumerate() {
        let e = clean_expr(c.to_expr());
        match (cur_lo.take(), pt_holds[i], open_holds[i + 1]) {
            (Some(lo), true, true) => cur_lo = Some(lo),
            (Some(lo), true, false) => out.push(Interval::new(lo, Bound::closed(e)).ok()?),
            (Some(lo), false, true) => {
                out.push(Interval::new(lo, Bound::open(e.clone())).ok()?);
                cur_lo = Some(Bound::open(e));
            }
            (Some(lo), false, false) => out.push(Interval::new(lo, Bound::open(e)).ok()?),
            (None, true, true) => cur_lo = Some(Bound::closed(e)),
            (None, true, false) => out.push(Interval::point(e)),
            (None, false, true) => cur_lo = Some(Bound::open(e)),
            (None, false, false) => {}
        }
    }
    if let Some(lo) = cur_lo {
        out.push(Interval::new(lo, Bound::pos_inf()).ok()?);
    }
    Some(out)
}

fn build_branch(
    problem: &Expr,
    intrinsic: &Domain,
    condition: Condition,
    answer: Answer,
) -> Option<ConditionalBranch> {
    let bindings = monic_eq_bindings(&condition);
    let sub_prob = apply_bindings(problem, &bindings);
    let sub_ans = substitute_answer(&answer, &bindings)?;
    let dom = build_branch_domain(intrinsic, &condition);
    let ans = match sub_ans {
        Answer::Identity(_) => Answer::Identity(dom.clone()),
        other => other,
    };
    let ob = obligation_for_answer(&ans);
    let step = Step::conclusion(
        RuleId::new("param_v43_trans_branch"),
        sub_prob.clone(),
        sub_prob,
        ob,
        Confidence::Proved,
        Vec::new(),
    );
    Some(ConditionalBranch::new(
        condition,
        vec![step],
        ans,
        dom,
        Confidence::Proved,
    ))
}

fn obligation_for_answer(ans: &Answer) -> Obligation {
    match ans {
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        Answer::RootSet { roots, .. } => Obligation::RootIsolation {
            degree: u8::try_from(roots.len().clamp(1, 4)).unwrap_or(2),
        },
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::PeriodicSet { .. } => Obligation::TrigEquationProof,
        Answer::PeriodicIntervalSet { .. } => Obligation::TrigInequalityProof,
        _ => Obligation::IntervalSignProof,
    }
}

fn wrap_guards(guards: Vec<Guard>, leaf: CaseItem) -> CaseItem {
    guards
        .into_iter()
        .rev()
        .fold(leaf, |child, guard| CaseItem::Group {
            guard,
            children: vec![child],
        })
}

fn monic_eq_bindings(cond: &Condition) -> BTreeMap<SymbolId, Expr> {
    let mut out = BTreeMap::new();
    for g in cond.guards() {
        if g.op() == RelOp::Eq
            && let Some((sym, r)) = monic_root(g.lhs())
        {
            out.insert(sym, rat_to_expr(&r));
        }
    }
    out
}

fn monic_root(lhs: &Expr) -> Option<(SymbolId, Rat)> {
    match lhs {
        Expr::Symbol(s) => Some((s.clone(), Rat::zero())),
        Expr::Add(xs) if xs.len() == 2 => {
            let (mut sym, mut c) = (None, None);
            for it in xs {
                match it {
                    Expr::Symbol(s) if sym.is_none() => sym = Some(s.clone()),
                    Expr::Int(v) if c.is_none() => c = Some(Rat::from_int(v.clone())),
                    Expr::Rat(v) if c.is_none() => c = Some(v.clone()),
                    _ => return None,
                }
            }
            Some((sym?, c?.neg_val()))
        }
        _ => None,
    }
}
