//! Verification of `StepDetail::DomainGuards` items.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    BaseSet, Confidence, Constraint, DomainGuardItem, Expr, MathConst, Obligation, OdeStepKind,
    Step, VerifyFailure,
};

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
    if let (Obligation::EqScale { factor }, Constraint::Positive(value)) =
        (&step.obligation, needed)
        && factor == value
        && matches!(value, Expr::Const(MathConst::Pi | MathConst::E))
    {
        return true;
    }
    // `OdeStepKind::Separate` divides by `divisor`, which `ode_step::nonzero_guard` requires
    // even when canonicalizing `divisor^(-1)` folds away the negative-one power (e.g. `e^(-y)`).
    if let (
        Obligation::OdeStep {
            kind: OdeStepKind::Separate { divisor },
            ..
        },
        Constraint::NonZero(value),
    ) = (&step.obligation, needed)
        && eval::equivalent(divisor, value)
    {
        return true;
    }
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
    if relations_match(constraint, simplified) {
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

fn relations_match(constraint: &Constraint, simplified: &[Expr]) -> bool {
    let Some(target_poly) = residual_polynomial(constraint_expr(constraint)) else {
        return false;
    };
    let Some((factors, flip_sign)) = collect_relation_factors(constraint, simplified) else {
        return false;
    };
    let product = if factors.len() == 1 {
        factors.into_iter().next().unwrap_or_else(|| Expr::int(1))
    } else {
        Expr::mul(factors)
    };
    let Some(product_poly) = residual_polynomial(&product) else {
        return false;
    };
    if let Some(ratio) = scalar_ratio(&product_poly, &target_poly) {
        return !ratio.is_zero()
            && relation_ratio_ok(constraint, simplified.len(), flip_sign, &ratio);
    }
    matches!(constraint, Constraint::NonZero(_) | Constraint::Zero(_))
        && simplified.len() == 1
        && eval::mul_poly(&product_poly, &product_poly)
            .ok()
            .and_then(|sq| scalar_ratio(&sq, &target_poly))
            .is_some_and(|ratio| !ratio.is_zero())
}

fn collect_relation_factors(
    constraint: &Constraint,
    simplified: &[Expr],
) -> Option<(Vec<Expr>, bool)> {
    use crate::ast::RelOp;
    let mut factors = Vec::with_capacity(simplified.len());
    let mut flip_sign = false;
    for item in simplified {
        let Expr::Rel(op, left, right) = item else {
            return None;
        };
        let (ok, flipped) = match (constraint, op) {
            (Constraint::NonZero(_), RelOp::Neq) | (Constraint::Zero(_), RelOp::Eq) => {
                (true, false)
            }
            (Constraint::Positive(_), RelOp::Gt)
            | (Constraint::NonNegative(_), RelOp::Ge)
            | (Constraint::Negative(_), RelOp::Lt) => (true, false),
            (Constraint::Positive(_), RelOp::Lt)
            | (Constraint::NonNegative(_), RelOp::Le)
            | (Constraint::Negative(_), RelOp::Gt) => (true, true),
            _ => (false, false),
        };
        if !ok {
            return None;
        }
        flip_sign = flipped;
        factors.push(Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ]));
    }
    Some((factors, flip_sign))
}

fn relation_ratio_ok(
    constraint: &Constraint,
    len: usize,
    flip_sign: bool,
    ratio: &crate::canon::surd::QuadSurd,
) -> bool {
    match constraint {
        Constraint::NonZero(_) | Constraint::Zero(_) => true,
        Constraint::NonNegative(_) | Constraint::Positive(_) | Constraint::Negative(_) => {
            let expected = if flip_sign {
                Ordering::Less
            } else {
                Ordering::Greater
            };
            len == 1 && ratio.sign_real().ok() == Some(expected)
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
