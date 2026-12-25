//! Systems of one-variable inequalities solved by exact interval intersection.

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, BranchConnector, CaseItem, CaseSplitKind, Condition, Confidence,
    Endpoint, Expr, Interval, Obligation, Opts, RelOp, Step, StepDetail, SubProof, SubProofRole,
    SymbolId, Unsupported,
};
use crate::canon::interval::{cmp_endpoint, coalesce_intervals};

use super::kernels::{KernelOutcome, KernelStep};

/// True for a system of at least two inequality members.
pub(crate) fn is_system(problem: &Expr) -> bool {
    matches!(problem, Expr::System(items) if items.len() >= 2 && items.iter().all(is_member))
}

fn is_member(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
    ) || super::ineq_union::is_union_ineq(expr)
}

/// Solves a system for the full intersection answer.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    outcome(current, problem, target, Mode::Both)
}

/// Solves only systems whose intersection is non-empty.
pub(crate) fn intersect_only(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    outcome(current, problem, target, Mode::NonEmpty)
}

/// Solves only systems whose intersection is empty.
pub(crate) fn empty_only(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    outcome(current, problem, target, Mode::Empty)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Both,
    NonEmpty,
    Empty,
}

#[allow(clippy::too_many_lines)]
fn outcome(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
    mode: Mode,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::System(members) = problem else {
        return Ok(None);
    };
    if !is_system(problem) {
        return Ok(None);
    }
    let var = target_or_symbol(problem, target)?;
    let Some(var) = var else {
        return Ok(None);
    };
    let mut intersection: Option<Vec<Interval>> = None;
    let mut branches = Vec::with_capacity(members.len());
    for member in members {
        let solution = super::api::solve(member, &Opts::new().with_target_var(var.clone()))?;
        let intervals = member_intervals(&solution.answer)?;
        intersection = Some(match intersection {
            None => intervals,
            Some(previous) => intersect_sets(&previous, &intervals)?,
        });
        branches.push(CaseItem::Branch {
            guard: None,
            subproof: Box::new(member_proof(member, &solution)),
        });
    }
    let intervals = intersection.unwrap_or_default();
    let empty = intervals.is_empty();
    if (mode == Mode::NonEmpty && empty) || (mode == Mode::Empty && !empty) {
        return Ok(None);
    }
    let (answer, obligation) = if empty {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        (
            Answer::IntervalSet {
                var: var.clone(),
                intervals,
            },
            Obligation::IntervalSignProof,
        )
    };
    let kind = Step::default_kind_for(&obligation);
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation,
            args: Vec::new(),
            kind,
            rule: Some(if empty {
                "ineq_system_empty"
            } else {
                "ineq_system_intersect"
            }),
            detail: Some(StepDetail::CaseSplit {
                kind: CaseSplitKind::PiecewiseIntervals,
                connector: BranchConnector::And,
                items: branches,
            }),
            substeps: Vec::new(),
        },
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn target_or_symbol(
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<SymbolId>, Unsupported> {
    if let Some(var) = target {
        return Ok(Some(var.clone()));
    }
    let symbols: std::collections::BTreeSet<SymbolId> = match problem {
        Expr::System(items) => items
            .iter()
            .flat_map(|item| match item {
                Expr::FuncCall { name, args, .. } if name.as_str() == "union_ineq" => {
                    args.iter().flat_map(Expr::free_symbols).collect()
                }
                other => other.free_symbols(),
            })
            .collect(),
        _ => problem.free_symbols(),
    };
    if symbols.len() == 1 {
        return Ok(symbols.into_iter().next());
    }
    Err(Unsupported::OutOfScope("multiple_variables_specify_target"))
}

fn member_intervals(answer: &Answer) -> Result<Vec<Interval>, Unsupported> {
    match answer {
        Answer::IntervalSet { intervals, .. } => Ok(intervals.clone()),
        Answer::NoSolution { .. } => Ok(Vec::new()),
        Answer::Identity(_) => Ok(vec![Interval::all_reals()]),
        _ => Err(Unsupported::OutOfScope("inequality_system_member_answer")),
    }
}

fn member_proof(problem: &Expr, solution: &crate::ast::Solution) -> SubProof {
    SubProof {
        role: SubProofRole::SystemEliminated,
        problem: problem.clone(),
        method: solution.method,
        target_vars: solution.target_vars.clone(),
        domain: solution.domain.clone(),
        steps: solution.steps.clone(),
        answer: solution.answer.clone(),
        confidence: Confidence::Proved,
    }
}

/// Exact intersection of two canonical interval lists.
pub(crate) fn intersect_sets(
    left: &[Interval],
    right: &[Interval],
) -> Result<Vec<Interval>, Unsupported> {
    let condition = Condition::empty();
    let mut raw = Vec::new();
    for a in left {
        for b in right {
            if let Some(interval) = intersect_pair(a, b, &condition)? {
                raw.push(interval);
            }
        }
    }
    coalesce_intervals(raw, &condition)
}

fn intersect_pair(
    left: &Interval,
    right: &Interval,
    condition: &Condition,
) -> Result<Option<Interval>, Unsupported> {
    let lower = max_lower(left.lower(), right.lower(), condition)?;
    let upper = min_upper(left.upper(), right.upper(), condition)?;
    match cmp_endpoint(lower.endpoint(), upper.endpoint(), condition) {
        Some(Ordering::Greater) => Ok(None),
        Some(Ordering::Equal) if !(lower.is_inclusive() && upper.is_inclusive()) => Ok(None),
        Some(_) => Interval::new(lower, upper).map(Some),
        None => Err(Unsupported::OutOfScope("unorderable_interval_endpoint")),
    }
}

fn max_lower(left: &Bound, right: &Bound, condition: &Condition) -> Result<Bound, Unsupported> {
    match cmp_endpoint(left.endpoint(), right.endpoint(), condition) {
        Some(Ordering::Greater) => Ok(left.clone()),
        Some(Ordering::Less) => Ok(right.clone()),
        Some(Ordering::Equal) => Ok(make_bound(
            left.endpoint(),
            left.is_inclusive() && right.is_inclusive(),
        )),
        None => Err(Unsupported::OutOfScope("unorderable_interval_endpoint")),
    }
}

fn min_upper(left: &Bound, right: &Bound, condition: &Condition) -> Result<Bound, Unsupported> {
    match cmp_endpoint(left.endpoint(), right.endpoint(), condition) {
        Some(Ordering::Less) => Ok(left.clone()),
        Some(Ordering::Greater) => Ok(right.clone()),
        Some(Ordering::Equal) => Ok(make_bound(
            left.endpoint(),
            left.is_inclusive() && right.is_inclusive(),
        )),
        None => Err(Unsupported::OutOfScope("unorderable_interval_endpoint")),
    }
}

fn make_bound(endpoint: &Endpoint, inclusive: bool) -> Bound {
    match endpoint {
        Endpoint::NegInf => Bound::neg_inf(),
        Endpoint::PosInf => Bound::pos_inf(),
        Endpoint::Finite(value) if inclusive => Bound::closed(value.clone()),
        Endpoint::Finite(value) => Bound::open(value.clone()),
    }
}
