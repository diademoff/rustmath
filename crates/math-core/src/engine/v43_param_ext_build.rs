//! Solution, interval, and conditional-branch builders for `v43_param_ext`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Bound, BranchConnector, CaseItem, CaseSplitKind, Completeness, Condition,
    ConditionalBranch, Confidence, Domain, Endpoint, Expr, Guard, Interval,
    MAX_CONDITIONAL_BRANCHES, MethodId, Obligation, RelOp, Report, Root, RuleId, Solution, Step,
    StepDetail, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::verify;

use super::v43_param_ext_dom::{build_branch, intrinsic_domain, obligation_for_answer};
use super::v43_param_ext_util::{clean_expr, rat_expr};

/// Raw conditional branch before assembly and verification.
pub(super) struct RawBranch {
    pub(super) condition: Condition,
    pub(super) answer: Answer,
    pub(super) rule: &'static str,
}

/// Assembles canonical coalesced intervals from sorted critical points and cell flags.
pub(super) fn assemble_intervals(
    crit: &[QuadSurd],
    open_h: &[bool],
    pt_h: &[bool],
) -> Option<Vec<Interval>> {
    if open_h.len() != crit.len() + 1 || pt_h.len() != crit.len() {
        return None;
    }
    let mut out = Vec::new();
    let mut cur_lo: Option<Bound> = open_h[0].then(Bound::neg_inf);
    for (i, c) in crit.iter().enumerate() {
        let e = clean_expr(c.to_expr());
        match (cur_lo.take(), pt_h[i], open_h[i + 1]) {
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

pub(super) fn linear_guard(param: &SymbolId, op: RelOp, r: &Rat) -> Guard {
    let lhs = if r.is_zero() {
        Expr::Symbol(param.clone())
    } else {
        Expr::add(vec![Expr::Symbol(param.clone()), rat_expr(&r.neg_val())])
    };
    Guard::new(op, lhs)
}

/// Builds a coalesced 1D linear-guard branch partition over sorted rational cuts.
pub(super) fn build_merged_1d_rat_branches<F>(
    param: &SymbolId,
    crit: &[Rat],
    rule: &'static str,
    mut ans_at: F,
) -> Option<Vec<RawBranch>>
where
    F: FnMut(&Rat) -> Option<Answer>,
{
    let open_ans = sample_open_rat_answers(crit, &mut ans_at)?;
    let pt_ans: Vec<Answer> = crit.iter().map(&mut ans_at).collect::<Option<Vec<_>>>()?;
    let mut branches = Vec::new();
    let mut i = 0usize;
    while i < open_ans.len() {
        let cur = open_ans[i].clone();
        let lo_i = i.checked_sub(1);
        let lo_incl = lo_i
            .is_some_and(|k| pt_ans[k] == cur && !branches_cover_pt(&branches, param, &crit[k]));
        let mut end = i;
        while end < crit.len() && pt_ans[end] == cur && open_ans[end + 1] == cur {
            end += 1;
        }
        let hi_i = (end < crit.len()).then_some(end);
        let hi_incl = hi_i.is_some_and(|k| pt_ans[k] == cur);
        let cond = cell_condition(param, crit, lo_i, lo_incl, hi_i, hi_incl);
        branches.push(RawBranch {
            condition: cond,
            answer: cur,
            rule,
        });
        if let Some(hi) = hi_i
            && !hi_incl
            && pt_ans[hi] != open_ans[end + 1]
        {
            branches.push(RawBranch {
                condition: Condition::from_guards([linear_guard(param, RelOp::Eq, &crit[hi])]),
                answer: pt_ans[hi].clone(),
                rule,
            });
        }
        i = end + 1;
    }
    Some(branches)
}

fn sample_open_rat_answers<F>(crit: &[Rat], ans_at: &mut F) -> Option<Vec<Answer>>
where
    F: FnMut(&Rat) -> Option<Answer>,
{
    let two = Rat::from_i64(2);
    let mut open_ans = Vec::with_capacity(crit.len() + 1);
    for i in 0..=crit.len() {
        let s = match (i.checked_sub(1).map(|k| &crit[k]), crit.get(i)) {
            (None, None) => Rat::zero(),
            (None, Some(h)) => h.checked_sub(&Rat::one()).ok()?,
            (Some(l), None) => l.checked_add(&Rat::one()).ok()?,
            (Some(l), Some(h)) => l.checked_add(h).ok()?.checked_div(&two).ok()?,
        };
        open_ans.push(ans_at(&s)?);
    }
    Some(open_ans)
}

fn cell_condition(
    param: &SymbolId,
    crit: &[Rat],
    lo_i: Option<usize>,
    lo_incl: bool,
    hi_i: Option<usize>,
    hi_incl: bool,
) -> Condition {
    let mut guards = Vec::new();
    if let Some(li) = lo_i {
        let op = if lo_incl { RelOp::Ge } else { RelOp::Gt };
        guards.push(linear_guard(param, op, &crit[li]));
    }
    if let Some(hi) = hi_i {
        let op = if hi_incl { RelOp::Le } else { RelOp::Lt };
        guards.push(linear_guard(param, op, &crit[hi]));
    }
    Condition::from_guards(guards)
}

fn branches_cover_pt(branches: &[RawBranch], param: &SymbolId, c: &Rat) -> bool {
    let le_g = linear_guard(param, RelOp::Le, c);
    let eq_g = linear_guard(param, RelOp::Eq, c);
    branches
        .iter()
        .any(|b| b.condition.guards().contains(&le_g) || b.condition.guards().contains(&eq_g))
}

pub(super) fn finalize_param_set(
    input: &Expr,
    param: &SymbolId,
    intervals: Vec<Interval>,
) -> Option<(Solution, Report)> {
    let (answer, obligation) = build_param_answer(param, intervals);
    let target_vars = if input.free_symbols().contains(param) {
        vec![param.clone()]
    } else {
        Vec::new()
    };
    let step = Step::conclusion(
        RuleId::new("param_v43_sys_deriv_solve"),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars,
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

fn build_param_answer(param: &SymbolId, intervals: Vec<Interval>) -> (Answer, Obligation) {
    if intervals.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    if intervals.iter().all(is_point_iv) {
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

fn is_point_iv(iv: &Interval) -> bool {
    iv.lower().is_inclusive()
        && iv.upper().is_inclusive()
        && matches!(
            (iv.lower().endpoint(), iv.upper().endpoint()),
            (Endpoint::Finite(l), Endpoint::Finite(r)) if l == r
        )
}

pub(super) fn finalize_expr_ans(input: &Expr, claimed: Expr) -> Option<(Solution, Report)> {
    let mut dom = intrinsic_domain(input);
    for c in intrinsic_domain(&claimed).constraints {
        dom.insert(c);
    }
    let step = Step::transform(
        RuleId::new("param_v43_sys_deriv_expr"),
        input.clone(),
        claimed.clone(),
        Obligation::ExprIdentity,
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalityParametric,
        target_vars: Vec::new(),
        steps: vec![step],
        answer: Answer::Expr(claimed),
        alternatives: Vec::new(),
        domain: dom,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

pub(super) fn finalize_uniform(
    problem: &Expr,
    target_vars: Vec<SymbolId>,
    answer: Answer,
    method: MethodId,
) -> Option<(Solution, Report)> {
    let domain = intrinsic_domain(problem);
    let step = Step::conclusion(
        RuleId::new("param_v43_trans_uniform"),
        problem.clone(),
        problem.clone(),
        obligation_for_answer(&answer),
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars,
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

pub(super) fn finalize_conditional(
    problem: &Expr,
    target_vars: Vec<SymbolId>,
    method: MethodId,
    mut raw_branches: Vec<RawBranch>,
) -> Option<(Solution, Report)> {
    if raw_branches.is_empty() || raw_branches.len() > MAX_CONDITIONAL_BRANCHES {
        return None;
    }
    raw_branches.sort_by(|a, b| a.condition.cmp(&b.condition));
    let intrinsic = intrinsic_domain(problem);
    let mut branches = Vec::with_capacity(raw_branches.len());
    for raw in raw_branches {
        branches.push(build_branch(problem, &intrinsic, raw)?);
    }
    let top_step = Step::conclusion(
        RuleId::new("param_v43_quad_split"),
        problem.clone(),
        problem.clone(),
        Obligation::ParametricCaseSplit,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::CaseSplit {
        kind: CaseSplitKind::ParametricTree,
        connector: BranchConnector::Or,
        items: build_case_items(&branches),
    });
    let solution = Solution {
        problem: problem.clone(),
        method,
        target_vars,
        steps: vec![top_step],
        answer: Answer::Conditional { branches },
        alternatives: Vec::new(),
        domain: intrinsic,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn build_case_items(branches: &[ConditionalBranch]) -> Vec<CaseItem> {
    branches
        .iter()
        .enumerate()
        .map(|(idx, b)| {
            let leaf = CaseItem::ConditionalLeaf { branch_index: idx };
            b.condition
                .guards()
                .iter()
                .cloned()
                .rev()
                .fold(leaf, |child, guard| CaseItem::Group {
                    guard,
                    children: vec![child],
                })
        })
        .collect()
}
