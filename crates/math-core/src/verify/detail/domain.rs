//! Verification of `StepDetail::DomainGuards` items.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{BaseSet, Confidence, Constraint, DomainGuardItem, Expr, Step, VerifyFailure};

use super::super::domain_check;
use super::super::obligations::VerificationContext;
use super::{DetailOutcome, eval, residual_polynomial, scalar_ratio};

/// Verifies that each declared guard is required and each simplification agrees.
pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    step: &Step,
    items: &[DomainGuardItem],
) -> DetailOutcome {
    let mut failures = Vec::new();
    for item in items {
        if !guard_required(ctx, step, &item.constraint) {
            failures.push(VerifyFailure::InvalidStepDetail("unrequired_domain_guard"));
        }
        if !item.simplified.is_empty()
            && !simplification_equivalent(&item.constraint, &item.simplified)
        {
            failures.push(VerifyFailure::InvalidStepDetail(
                "domain_guard_simplification_mismatch",
            ));
        }
    }
    let confidence = failures.is_empty().then_some(Confidence::Proved);
    (confidence, failures, std::collections::BTreeMap::new())
}

fn guard_required(ctx: &VerificationContext<'_>, step: &Step, needed: &Constraint) -> bool {
    covered_by(ctx.active_domain.constraints.iter(), needed)
        || required_by(&step.before, ctx.active_domain.base_set, needed)
        || required_by(&step.after, ctx.active_domain.base_set, needed)
}

fn required_by(expr: &Expr, base_set: BaseSet, needed: &Constraint) -> bool {
    let mut required = BTreeSet::new();
    domain_check::collect_required(expr, base_set, &mut required);
    covered_by(required.iter(), needed)
}

fn covered_by<'a>(
    mut constraints: impl Iterator<Item = &'a Constraint>,
    needed: &Constraint,
) -> bool {
    constraints.any(|present| {
        domain_check::constraint_kind_implies(
            present,
            needed,
            eval::equivalent(constraint_expr(present), constraint_expr(needed)),
        )
    })
}

fn constraint_expr(constraint: &Constraint) -> &Expr {
    match constraint {
        Constraint::NonZero(expr)
        | Constraint::NonNegative(expr)
        | Constraint::Positive(expr)
        | Constraint::Negative(expr)
        | Constraint::Zero(expr) => expr,
    }
}

fn simplification_equivalent(constraint: &Constraint, simplified: &[Expr]) -> bool {
    if simplified.is_empty() {
        return true;
    }
    let target = constraint_expr(constraint);
    if simplified
        .iter()
        .all(|candidate| individual_matches(constraint, target, candidate))
    {
        return true;
    }
    let Some(target_poly) = residual_polynomial(target) else {
        return false;
    };
    let product = Expr::mul(simplified.to_vec());
    let Some(product_poly) = residual_polynomial(&product) else {
        return false;
    };
    let Some(ratio) = scalar_ratio(&product_poly, &target_poly) else {
        return false;
    };
    if ratio.is_zero() {
        return false;
    }
    match constraint {
        Constraint::NonZero(_) | Constraint::Zero(_) => true,
        Constraint::NonNegative(_) | Constraint::Positive(_) | Constraint::Negative(_) => {
            simplified.len() == 1 && ratio.sign_real().ok() == Some(Ordering::Greater)
        }
    }
}

fn individual_matches(constraint: &Constraint, target: &Expr, candidate: &Expr) -> bool {
    if eval::equivalent(target, candidate) {
        return true;
    }
    if !matches!(constraint, Constraint::NonZero(_) | Constraint::Zero(_)) {
        return false;
    }
    let (Some(target_poly), Some(candidate_poly)) =
        (residual_polynomial(target), residual_polynomial(candidate))
    else {
        return false;
    };
    scalar_ratio(&candidate_poly, &target_poly).is_some_and(|ratio| !ratio.is_zero())
}
