//! Bind each displayed guard path to exactly one verified parameter cell.
use super::super::{VerificationContext, param_verify::check_partition_ctx};
use crate::ast::{
    Answer, BranchConnector, CaseItem, CaseSplitKind, ConditionalBranch, Confidence, Guard, RelOp,
    Step, StepDetail, StepKind, VerifyFailure,
};
use std::collections::BTreeSet;

fn covers(
    items: &[CaseItem],
    branches: &[ConditionalBranch],
    path: &mut Vec<Guard>,
    seen: &mut BTreeSet<usize>,
) -> bool {
    !items.is_empty()
        && items.iter().all(|item| match item {
            CaseItem::Group { guard, children } if path.len() < 2 => {
                path.push(guard.clone());
                let valid = covers(children, branches, path, seen);
                path.pop();
                valid
            }
            CaseItem::ConditionalLeaf { branch_index } => {
                branches.get(*branch_index).is_some_and(|branch| {
                    branch.condition.guards().iter().eq(path.iter()) && seen.insert(*branch_index)
                })
            }
            _ => false,
        })
}

fn valid(step: &Step, op: RelOp, branches: &[ConditionalBranch]) -> bool {
    let Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::ParametricTree,
        connector: BranchConnector::Or,
        items,
    }) = &step.detail
    else {
        return false;
    };
    let rule = if op == RelOp::Eq {
        "param_eq_case_split"
    } else {
        "ineq_param_case_split"
    };
    let mut seen = BTreeSet::new();
    step.rule.as_str() == rule
        && step.kind == StepKind::Conclusion
        && step.confidence == Confidence::Proved
        && step.args.is_empty()
        && step.substeps.is_empty()
        && step.before == step.after
        && covers(items, branches, &mut Vec::new(), &mut seen)
        && seen.len() == branches.len()
}

/// `ParametricCaseSplit` is checked at every depth, including nested subproofs.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if let Some(failure) = check_partition_ctx(ctx) {
        return Some(failure);
    }
    // Infer the unknown from the problem: nested proofs supply their own target list.
    let symbols = ctx.original_problem.free_symbols();
    if symbols.len() != 2 {
        return None;
    }
    let (x, (op, q)) = symbols
        .iter()
        .find_map(|x| super::quadratic(ctx.original_problem, x).map(|q| (x, q)))?;
    let Some(Answer::Conditional { branches }) = ctx.answer else {
        return Some(VerifyFailure::ParametricPartitionIncomplete);
    };
    if ctx.target_vars != std::slice::from_ref(x)
        || ctx.target_var != Some(x)
        || !valid(step, op, branches)
    {
        return Some(VerifyFailure::InvalidStepDetail("parameter_cell_tree"));
    }
    let Some(cells) = q.partition() else {
        return Some(VerifyFailure::ParametricPartitionIncomplete);
    };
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
