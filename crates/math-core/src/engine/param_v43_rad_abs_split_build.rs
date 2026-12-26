//! Part A cell merging, monic linear guard construction, `StepDetail::CaseSplit`
//! assembly, and verified `Answer::Conditional` builder.
#![forbid(unsafe_code)]

use crate::canon::surd::QuadSurd;

use crate::ast::{
    Answer, Condition, ConditionalBranch, Confidence, Domain, Expr, Guard,
    MAX_CONDITIONAL_BRANCHES, MethodId, Obligation, RelOp, Report, RuleId, Solution, Step,
    SymbolId, Unsupported,
};

use crate::verify::verify;

use super::ir::{RealSet, SplitTask, VarDom};

use super::split_dom::{
    answer_matches_at, branch_obligation, guard_to_constraint, intrinsic_domain,
};

/// Computed answer and exact `x`-solution set at one boundary point.
pub(super) struct CellOutcome {
    pub(super) answer: Answer,
    pub(super) exact_set: RealSet,
}

#[derive(Clone)]
struct MergedRegion {
    lo: Option<(QuadSurd, bool)>,
    hi: Option<(QuadSurd, bool)>,
    neq_pt: Option<QuadSurd>,
    answer: Answer,
}

/// Merges adjacent compatible parameter cells and builds a verified `Solution`.
pub(super) fn build_conditional_solution(
    input: &Expr,
    task: &SplitTask,
    crit: &[QuadSurd],
    open_cells: Vec<Answer>,
    point_cells: Vec<CellOutcome>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let Some((regions, entire)) = filter_by_param_dom(
        merge_cells(&task.param, crit, &open_cells, &point_cells),
        &task.param_dom,
    ) else {
        return Ok(None);
    };
    if regions.is_empty() || regions.len() > MAX_CONDITIONAL_BRANCHES {
        return Ok(None);
    }
    if entire {
        let Some(only) = regions.into_iter().next() else {
            return Ok(None);
        };
        return build_single_branch_solution(input, task, only.answer);
    }
    assemble_conditional_solution(input, task, regions)
}

fn assemble_conditional_solution(
    input: &Expr,
    task: &SplitTask,
    regions: Vec<MergedRegion>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let problem_domain = intrinsic_domain(input);
    let mut branches: Vec<ConditionalBranch> = regions
        .into_iter()
        .map(|reg| {
            let cond = region_condition(&task.param, &reg);
            build_branch(input, &problem_domain, cond, reg.answer)
        })
        .collect();
    branches.sort_by(|a, b| a.condition.cmp(&b.condition));
    let detail = super::super::parametric_helpers::split_detail(&branches);
    let top_step = Step::conclusion(
        RuleId::new("param_rad_abs_case_split"),
        input.clone(),
        input.clone(),
        Obligation::ParametricCaseSplit,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(detail);
    let solution = Solution {
        problem: input.clone(),
        method: split_method(task.is_eq),
        target_vars: vec![task.var.clone()],
        steps: vec![top_step],
        answer: Answer::Conditional { branches },
        alternatives: Vec::new(),
        domain: problem_domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn split_method(is_eq: bool) -> MethodId {
    if is_eq {
        MethodId::ParametricStandard
    } else {
        MethodId::InequalityParametric
    }
}

fn build_single_branch_solution(
    input: &Expr,
    task: &SplitTask,
    answer: Answer,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let domain = intrinsic_domain(input);
    let step = Step::conclusion(
        RuleId::new("param_rad_abs_branch"),
        input.clone(),
        input.clone(),
        branch_obligation(&answer),
        Confidence::Proved,
        Vec::new(),
    );
    let solution = Solution {
        problem: input.clone(),
        method: split_method(task.is_eq),
        target_vars: vec![task.var.clone()],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 1,
    };
    let report = verify(&solution);
    Ok(report.passed().then_some((solution, report)))
}

fn merge_cells(
    param: &SymbolId,
    crit: &[QuadSurd],
    open_cells: &[Answer],
    point_cells: &[CellOutcome],
) -> Vec<MergedRegion> {
    if crit.is_empty() {
        return vec![MergedRegion {
            lo: None,
            hi: None,
            neq_pt: None,
            answer: open_cells[0].clone(),
        }];
    }
    if let Some(punctured) = try_single_puncture(param, crit, open_cells, point_cells) {
        return punctured;
    }
    let mut out: Vec<MergedRegion> = Vec::new();
    let mut absorbed = vec![false; crit.len()];
    for (i, ans) in open_cells.iter().enumerate() {
        let mut lo = (i > 0).then(|| (crit[i - 1].clone(), false));
        let mut hi = (i < crit.len()).then(|| (crit[i].clone(), false));
        if i > 0
            && !absorbed[i - 1]
            && answer_matches_at(ans, param, &crit[i - 1], &point_cells[i - 1])
        {
            lo = Some((crit[i - 1].clone(), true));
            absorbed[i - 1] = true;
        }
        if i < crit.len()
            && !absorbed[i]
            && answer_matches_at(ans, param, &crit[i], &point_cells[i])
        {
            hi = Some((crit[i].clone(), true));
            absorbed[i] = true;
        }
        if i > 0 && !absorbed[i - 1] {
            out.push(point_region(&crit[i - 1], &point_cells[i - 1].answer));
            absorbed[i - 1] = true;
        }
        push_or_coalesce(&mut out, lo, hi, ans);
    }
    out
}

fn try_single_puncture(
    param: &SymbolId,
    crit: &[QuadSurd],
    open_cells: &[Answer],
    point_cells: &[CellOutcome],
) -> Option<Vec<MergedRegion>> {
    if crit.len() == 1
        && open_cells[0] == open_cells[1]
        && !answer_matches_at(&open_cells[0], param, &crit[0], &point_cells[0])
    {
        return Some(vec![
            point_region(&crit[0], &point_cells[0].answer),
            MergedRegion {
                lo: None,
                hi: None,
                neq_pt: Some(crit[0].clone()),
                answer: open_cells[0].clone(),
            },
        ]);
    }
    None
}

fn point_region(pt: &QuadSurd, answer: &Answer) -> MergedRegion {
    MergedRegion {
        lo: Some((pt.clone(), true)),
        hi: Some((pt.clone(), true)),
        neq_pt: None,
        answer: answer.clone(),
    }
}

fn push_or_coalesce(
    out: &mut Vec<MergedRegion>,
    lo: Option<(QuadSurd, bool)>,
    hi: Option<(QuadSurd, bool)>,
    ans: &Answer,
) {
    if let Some(prev) = out.last_mut()
        && prev.neq_pt.is_none()
        && &prev.answer == ans
        && let (Some((ph, phi)), Some((cl, cli))) = (&prev.hi, &lo)
        && ph == cl
        && (*phi || *cli)
    {
        prev.hi = hi;
        return;
    }
    out.push(MergedRegion {
        lo,
        hi,
        neq_pt: None,
        answer: ans.clone(),
    });
}

type ParameterSet = crate::canon::interval::real_set::RealSet<QuadSurd>;

fn filter_by_param_dom(
    regions: Vec<MergedRegion>,
    pdom: &VarDom,
) -> Option<(Vec<MergedRegion>, bool)> {
    use crate::canon::interval::real_set::{Bound, Interval};
    let domain: ParameterSet = pdom.eval_at(
        &QuadSurd::from_rat(&crate::num::Rat::zero()),
        std::convert::identity,
    )?;
    if domain.equals(&ParameterSet::all())? {
        let single =
            matches!(&regions[..], [r] if r.neq_pt.is_none() && r.lo.is_none() && r.hi.is_none());
        return Some((regions, single));
    }
    let finite = |(val, incl)| Bound::Finite { val, incl };
    let cut = |b| {
        if let Bound::Finite { val, incl } = b {
            Some((val, incl))
        } else {
            None
        }
    };
    let mut clipped = Vec::new();
    let mut entire = false;
    for r in regions {
        let set = if let Some(pt) = r.neq_pt {
            ParameterSet::point(pt).complement()?
        } else {
            ParameterSet::from_raw(vec![Interval {
                lo: r.lo.map_or(Bound::NegInf, finite),
                hi: r.hi.map_or(Bound::PosInf, finite),
            }])?
        };
        let within = domain.intersect(&set)?;
        entire |= within.equals(&domain)?;
        for iv in within.ivs {
            clipped.push(MergedRegion {
                lo: cut(iv.lo),
                hi: cut(iv.hi),
                neq_pt: None,
                answer: r.answer.clone(),
            });
        }
    }
    Some((clipped, entire))
}

/// Monic linear guards retain exact algebraic breakpoints.
fn linear_guard(param: &SymbolId, op: RelOp, r: &QuadSurd) -> Guard {
    let v = Expr::Symbol(param.clone());
    let lhs = if r.is_zero() {
        v
    } else if r.b().is_zero() {
        Expr::add(vec![v, super::parse_expr::rat_to_expr(&r.a().neg_val())])
    } else {
        Expr::add(vec![v, Expr::mul(vec![Expr::int(-1), r.to_expr()])])
    };
    Guard::new(op, lhs)
}

fn region_condition(param: &SymbolId, reg: &MergedRegion) -> Condition {
    if let Some(pt) = &reg.neq_pt {
        return Condition::from_guards([linear_guard(param, RelOp::Neq, pt)]);
    }
    if let (Some((a, true)), Some((b, true))) = (&reg.lo, &reg.hi)
        && a == b
    {
        return Condition::from_guards([linear_guard(param, RelOp::Eq, a)]);
    }
    let mut guards = Vec::new();
    if let Some((a, incl)) = &reg.lo {
        let op = if *incl { RelOp::Ge } else { RelOp::Gt };
        guards.push(linear_guard(param, op, a));
    }
    if let Some((b, incl)) = &reg.hi {
        let op = if *incl { RelOp::Le } else { RelOp::Lt };
        guards.push(linear_guard(param, op, b));
    }
    Condition::from_guards(guards)
}

fn build_branch(
    problem: &Expr,
    problem_domain: &Domain,
    condition: Condition,
    answer: Answer,
) -> ConditionalBranch {
    let substituted = super::super::parametric_helpers::substitute_parameters(problem, &condition);
    let mut domain = problem_domain.clone();
    for g in condition.guards() {
        domain.insert(guard_to_constraint(g));
    }
    let step = Step::conclusion(
        RuleId::new("param_rad_abs_branch"),
        substituted.clone(),
        substituted,
        branch_obligation(&answer),
        Confidence::Proved,
        Vec::new(),
    );
    ConditionalBranch::new(condition, vec![step], answer, domain, Confidence::Proved)
}
