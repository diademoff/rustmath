//! Disjunction (union) of one-variable inequalities `union_ineq(r1, r2, ...)`.
//!
//! Solves each member inequality via the verified solver pipeline, takes the exact
//! interval union via `coalesce_intervals`, attaches each member's verified `SubProof`,
//! and verifies the union independently via `verify::ineq_union_verify`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, BranchConnector, CaseItem, CaseSplitKind, Condition, Confidence, Domain, Expr,
    Interval, MethodId, Obligation, Opts, RelOp, Report, RuleId, Solution, Step, StepDetail,
    SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::verify::verify;

/// True when `input` is a `union_ineq(r1, r2, ...)` call of 2+ inequalities.
pub(crate) fn is_union_ineq(input: &Expr) -> bool {
    matches!(
        input,
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "union_ineq" && args.len() >= 2 && args.iter().all(is_ineq)
    )
}

fn is_ineq(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
    ) || matches!(
        e,
        Expr::System(rows) if !rows.is_empty() && rows.iter().all(|r| matches!(
            r,
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
        ))
    )
}

/// Solves a disjunction of 1-variable inequalities by exact interval union.
pub(crate) fn solve_union_ineq(
    input: &Expr,
    opts: &Opts,
) -> Result<(Solution, Report), Unsupported> {
    let Expr::FuncCall { args, .. } = input else {
        return Err(Unsupported::OutOfScope("invalid_union_ineq"));
    };
    let syms: std::collections::BTreeSet<SymbolId> =
        args.iter().flat_map(Expr::free_symbols).collect();
    if syms.len() != 1 {
        return Err(Unsupported::OutOfScope("multivar_union_ineq"));
    }
    let Some(var) = opts
        .target_var()
        .cloned()
        .or_else(|| syms.into_iter().next())
    else {
        return Err(Unsupported::OutOfScope("invalid_union_ineq"));
    };
    let (all_intervals, branches, domain) = solve_members(args, &var)?;
    let merged = coalesce_intervals(all_intervals, &Condition::empty())?;
    let (answer, obligation) = build_union_answer(&var, merged);
    let step = Step::conclusion(
        RuleId::new("ineq_abs_split"),
        input.clone(),
        input.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    )
    .with_detail(StepDetail::CaseSplit {
        kind: CaseSplitKind::PiecewiseIntervals,
        connector: BranchConnector::Or,
        items: branches,
    });
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::InequalitySystem,
        target_vars: vec![var],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain,
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    if !report.passed() {
        return Err(Unsupported::OutOfScope("union_ineq_verification_failed"));
    }
    Ok((solution, report))
}

fn solve_members(
    args: &[Expr],
    var: &SymbolId,
) -> Result<(Vec<Interval>, Vec<CaseItem>, Domain), Unsupported> {
    let mut all_intervals = Vec::new();
    let mut branches = Vec::with_capacity(args.len());
    let mut domain = Domain::real();
    for member in args {
        let sol = super::api::solve(member, &Opts::new().with_target_var(var.clone()))?;
        for c in &sol.domain.constraints {
            domain.insert(c.clone());
        }
        all_intervals.extend(answer_intervals(&sol.answer)?);
        branches.push(CaseItem::Branch {
            guard: None,
            subproof: Box::new(SubProof {
                role: SubProofRole::SystemEliminated,
                problem: member.clone(),
                method: sol.method,
                target_vars: sol.target_vars,
                domain: sol.domain,
                steps: sol.steps,
                answer: sol.answer,
                confidence: sol.confidence,
            }),
        });
    }
    Ok((all_intervals, branches, domain))
}

fn answer_intervals(answer: &Answer) -> Result<Vec<Interval>, Unsupported> {
    match answer {
        Answer::IntervalSet { intervals, .. } => Ok(intervals.clone()),
        Answer::Identity(_) => Ok(vec![Interval::all_reals()]),
        Answer::NoSolution { .. } => Ok(Vec::new()),
        _ => Err(Unsupported::OutOfScope("unsupported_union_member_answer")),
    }
}

fn build_union_answer(var: &SymbolId, merged: Vec<Interval>) -> (Answer, Obligation) {
    if merged.is_empty() {
        return (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        );
    }
    (
        Answer::IntervalSet {
            var: var.clone(),
            intervals: merged,
        },
        Obligation::IntervalSignProof,
    )
}
