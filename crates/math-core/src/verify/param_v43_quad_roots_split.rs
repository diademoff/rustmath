//! Bind each displayed guard path to exactly one verified parameter cell.
use super::super::{VerificationContext, param_partition::MAX_GUARDS_PER_BRANCH, param_verify};
use crate::ast::{
    Answer, BranchConnector, CaseItem, CaseSplitKind, ConditionalBranch, Confidence, Expr, Guard,
    RelOp, Step, StepDetail, StepKind, VerifyFailure,
};
use std::collections::BTreeSet;

fn covers<'a>(
    items: &'a [CaseItem],
    branches: &[ConditionalBranch],
    path: &mut Vec<&'a Guard>,
    seen: &mut BTreeSet<usize>,
) -> bool {
    !items.is_empty()
        && items.iter().all(|item| match item {
            CaseItem::Group { guard, children } if path.len() < MAX_GUARDS_PER_BRANCH => {
                path.push(guard);
                let valid = covers(children, branches, path, seen);
                path.pop();
                valid
            }
            CaseItem::ConditionalLeaf { branch_index } => {
                branches.get(*branch_index).is_some_and(|branch| {
                    branch.condition.guards().iter().eq(path.iter().copied())
                        && seen.insert(*branch_index)
                })
            }
            _ => false,
        })
}

fn valid_tree(step: &Step, branches: &[ConditionalBranch]) -> bool {
    let Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::ParametricTree,
        connector: BranchConnector::Or,
        items,
    }) = &step.detail
    else {
        return false;
    };
    let mut seen = BTreeSet::new();
    covers(items, branches, &mut Vec::new(), &mut seen) && seen.len() == branches.len()
}

fn valid_cell_step(step: &Step, op: RelOp) -> bool {
    let rule = if op == RelOp::Eq {
        "param_eq_case_split"
    } else {
        "ineq_param_case_split"
    };
    step.rule.as_str() == rule
        && step.kind == StepKind::Conclusion
        && step.confidence == Confidence::Proved
        && step.args.is_empty()
        && step.substeps.is_empty()
        && step.before == step.after
}

// Subproofs skip top-level conditional verification. Replay ordinary branches
// without allowing another subproof to reset the depth counter.
fn symbolic(
    ctx: &VerificationContext<'_>,
    branches: &[ConditionalBranch],
) -> Option<VerifyFailure> {
    if matches!(ctx.original_problem, Expr::Rel(..)) && ctx.target_vars.len() != 1
        || branches.iter().any(|branch| {
            branch.steps.is_empty()
                || branch.steps.iter().any(|s| {
                    !s.substeps.is_empty()
                        || matches!(
                            s.detail,
                            Some(StepDetail::SubProof(_) | StepDetail::CaseSplit { .. })
                        )
                })
        })
    {
        return Some(VerifyFailure::ParametricPartitionIncomplete);
    }
    param_verify::verify_conditional(
        ctx.original_problem,
        ctx.target_vars,
        branches,
        ctx.active_domain,
    )
    .1
    .into_iter()
    .next()
}

/// `ParametricCaseSplit` is checked at every depth, including nested subproofs.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(failure) = param_verify::check_partition_ctx(ctx) {
        return Some(failure);
    }
    let Some(Answer::Conditional { branches }) = ctx.answer else {
        return Some(VerifyFailure::ParametricPartitionIncomplete);
    };
    let partition = ctx
        .target_var
        .and_then(|x| super::cells(ctx.original_problem, x).map(|(op, cells)| (x, op, cells)));
    // Older symbolic proofs can omit the tree. Every displayed path must still match.
    if (partition.is_some() || step.detail.is_some()) && !valid_tree(step, branches)
        || step.after != step.before && step.after != *ctx.original_problem
    {
        return Some(VerifyFailure::InvalidStepDetail("parameter_cell_tree"));
    }
    let Some((x, op, cells)) = partition else {
        return symbolic(ctx, branches);
    };
    if ctx.target_vars != std::slice::from_ref(x) || !valid_cell_step(step, op) {
        return Some(VerifyFailure::InvalidStepDetail("parameter_cell_tree"));
    }
    super::verify_cells(
        ctx.original_problem,
        x,
        branches,
        ctx.active_domain,
        op,
        cells,
    )
    .1
    .into_iter()
    .next()
}
