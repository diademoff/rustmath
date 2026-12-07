//! Verification of `StepDetail::RootChecks` items.

use std::collections::BTreeMap;

use crate::ast::{
    Confidence, Expr, RelOp, RootCheckItem, RootVerdict, Step, SymbolId, VerifyFailure,
};

use super::super::domain_check;
use super::super::obligations::{self, VerificationContext};
use super::{DetailOutcome, eval};
use crate::verify::exact_eval;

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
    let point = eval::constant_value(&check.candidate);
    if let Some(provided) = check.lhs_eval.as_ref()
        && !side_matches(left, var, point.as_ref(), &lhs, provided)
    {
        return Some(VerifyFailure::InvalidStepDetail("root_lhs_eval_mismatch"));
    }
    if let Some(provided) = check.rhs_eval.as_ref()
        && !side_matches(right, var, point.as_ref(), &rhs, provided)
    {
        return Some(VerifyFailure::InvalidStepDetail("root_rhs_eval_mismatch"));
    }
    let violated = point.as_ref().and_then(|pt| {
        domain_check::violated_constraint(ctx.active_domain, ctx.original_problem, var, pt)
    });
    let exact_zero = point
        .as_ref()
        .and_then(|pt| exact_eval::eval_at_point(ctx.original_problem, var, pt))
        .is_some_and(|value| value.is_zero());
    let satisfies = exact_zero
        || eval::eval_diff_is_zero(&lhs, &rhs)
        || domain_check::substituted_residual_is_zero(ctx.original_problem, var, &check.candidate);
    let truthful = truthful_verdict(violated.is_some(), satisfies);
    if truthful != check.verdict {
        return Some(VerifyFailure::InvalidStepDetail("root_verdict_mismatch"));
    }
    if violated != check.violated_guard {
        return Some(VerifyFailure::InvalidStepDetail("root_guard_mismatch"));
    }
    None
}

fn side_matches(
    side: &Expr,
    var: &SymbolId,
    point: Option<&crate::canon::surd::QuadSurd>,
    substituted: &Expr,
    provided: &Expr,
) -> bool {
    if eval::eval_diff_is_zero(provided, substituted) {
        return true;
    }
    let (Some(pt), Some(expected)) = (point, exact_eval::constant_expr_value(provided)) else {
        return false;
    };
    exact_eval::eval_at_point(side, var, pt).is_some_and(|actual| actual == expected)
}

fn truthful_verdict(violated: bool, satisfies: bool) -> RootVerdict {
    if violated {
        RootVerdict::DomainViolation
    } else if satisfies {
        RootVerdict::Valid
    } else {
        RootVerdict::ExtraneousMismatch
    }
}
