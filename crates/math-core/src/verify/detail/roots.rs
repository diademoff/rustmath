//! Verification of `StepDetail::RootChecks` items.

use std::collections::BTreeMap;

use crate::ast::{
    Confidence, Expr, RelOp, RootCheckItem, RootVerdict, Step, SymbolId, VerifyFailure,
};

use super::super::domain_check;
use super::super::obligations::{self, VerificationContext};
use super::{DetailOutcome, eval};

/// Verifies every candidate root against the original problem and domain.
pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    _step: &Step,
    checks: &[RootCheckItem],
) -> DetailOutcome {
    let mut failures = Vec::new();
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return (
            None,
            vec![VerifyFailure::InvalidStepDetail("root_checks_not_equation")],
            BTreeMap::new(),
        );
    };
    let Some(var) = obligations::target_symbol(ctx, ctx.original_problem) else {
        return (
            None,
            vec![VerifyFailure::InvalidStepDetail(
                "root_checks_missing_variable",
            )],
            BTreeMap::new(),
        );
    };
    for check in checks {
        if let Some(failure) = check_item(ctx, left, right, &var, check) {
            failures.push(failure);
        }
    }
    let confidence = failures.is_empty().then_some(Confidence::Proved);
    (confidence, failures, BTreeMap::new())
}

fn check_item(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    check: &RootCheckItem,
) -> Option<VerifyFailure> {
    let lhs = domain_check::substitute_expr(left, var, &check.candidate);
    let rhs = domain_check::substitute_expr(right, var, &check.candidate);
    if let Some(provided) = check.lhs_eval.as_ref()
        && !eval::eval_diff_is_zero(provided, &lhs)
    {
        return Some(VerifyFailure::InvalidStepDetail("root_lhs_eval_mismatch"));
    }
    if let Some(provided) = check.rhs_eval.as_ref()
        && !eval::eval_diff_is_zero(provided, &rhs)
    {
        return Some(VerifyFailure::InvalidStepDetail("root_rhs_eval_mismatch"));
    }
    let violated = eval::constant_value(&check.candidate).and_then(|point| {
        domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, &point)
    });
    let truthful = truthful_verdict(violated.is_some(), &lhs, &rhs);
    if truthful != check.verdict {
        return Some(VerifyFailure::InvalidStepDetail("root_verdict_mismatch"));
    }
    if violated != check.violated_guard {
        return Some(VerifyFailure::InvalidStepDetail("root_guard_mismatch"));
    }
    None
}

fn truthful_verdict(violated: bool, lhs: &Expr, rhs: &Expr) -> RootVerdict {
    if violated {
        RootVerdict::DomainViolation
    } else if eval::eval_diff_is_zero(lhs, rhs) {
        RootVerdict::Valid
    } else {
        RootVerdict::ExtraneousMismatch
    }
}
