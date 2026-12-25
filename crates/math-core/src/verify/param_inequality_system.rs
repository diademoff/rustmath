//! Derive both endpoints from the input, using only the verified branch guard.
use super::super::sym_surd::Sign;
use super::super::sym_surd_check::sign_of;
use super::{
    Answer, BranchReport, ConditionalBranch, Expr, Obligation, RelOp, SymbolId,
    VerificationContext, VerifyFailure,
};
use crate::ast::{BaseSet, Bound, Confidence, Endpoint, StepKind, StepReport};
use crate::poly::multivar::MultiPoly as P;

struct Ray {
    lower: bool,
    closed: bool,
    value: P,
}

fn ray(row: &Expr, x: &SymbolId) -> Option<Ray> {
    if crate::poly::unipoly::coordinate::needs_zero_power_guard(row) {
        return None;
    }
    let Expr::Rel(op, l, r) = row else {
        return None;
    };
    let p = P::from_expr(r)
        .ok()??
        .checked_sub(&P::from_expr(l).ok()??)
        .ok()?;
    let coeff = p.coeffs_in(x);
    if p.degree_in(x) != 1 {
        return None;
    }
    let a = coeff.get(&1)?.as_constant()?;
    let value = coeff
        .get(&0)
        .cloned()
        .unwrap_or_else(P::zero)
        .checked_scale(&a.neg_val().checked_recip().ok()?)
        .ok()?;
    Some(Ray {
        lower: matches!(op, RelOp::Gt | RelOp::Ge) == a.is_negative(),
        closed: matches!(op, RelOp::Ge | RelOp::Le),
        value,
    })
}

fn matches_bound(domain: &crate::ast::Domain, b: &Bound, closed: bool, value: &P) -> Option<bool> {
    let Endpoint::Finite(e) = b.endpoint() else {
        return None;
    };
    if b.is_inclusive() != closed || !crate::poly::unipoly::total_polynomial(e) {
        return Some(false);
    }
    let p = P::from_expr(e).ok()??;
    if p == *value {
        return Some(true);
    }
    let diff = p.checked_sub(value).ok()?;
    Some(sign_of(domain, &diff) == Some(Sign::Zero))
}

fn check_param_guard(domain: &crate::ast::Domain, row: &Expr, x: &SymbolId) -> Option<bool> {
    if row.free_symbols().contains(x) {
        return None;
    }
    let Expr::Rel(op, l, r) = row else {
        return None;
    };
    let diff = P::from_expr(l)
        .ok()??
        .checked_sub(&P::from_expr(r).ok()??)
        .ok()?;
    let sign = sign_of(domain, &diff)?;
    match (op, sign) {
        (RelOp::Lt, Sign::Negative)
        | (RelOp::Gt, Sign::Positive)
        | (RelOp::Le, Sign::Negative | Sign::Zero)
        | (RelOp::Ge, Sign::Positive | Sign::Zero)
        | (RelOp::Eq, Sign::Zero)
        | (RelOp::Neq, Sign::Positive | Sign::Negative) => Some(true),
        (RelOp::Lt, Sign::Positive | Sign::Zero)
        | (RelOp::Gt, Sign::Negative | Sign::Zero)
        | (RelOp::Le, Sign::Positive)
        | (RelOp::Ge, Sign::Negative)
        | (RelOp::Eq, Sign::Positive | Sign::Negative)
        | (RelOp::Neq, Sign::Zero) => Some(false),
        _ => None,
    }
}

fn tighten_same_dir(domain: &crate::ast::Domain, a: Ray, b: Ray) -> Option<Ray> {
    let diff = a.value.checked_sub(&b.value).ok()?;
    match (a.lower, sign_of(domain, &diff)?) {
        (true, Sign::Positive) | (false, Sign::Negative) => Some(a),
        (true, Sign::Negative) | (false, Sign::Positive) => Some(b),
        (_, Sign::Zero) => Some(Ray {
            lower: a.lower,
            closed: a.closed && b.closed,
            value: a.value,
        }),
        _ => None,
    }
}

fn tighten_all(domain: &crate::ast::Domain, rays: Vec<Ray>) -> Option<Option<Ray>> {
    if rays.is_empty() {
        return Some(None);
    }
    let (consts, mut params): (Vec<Ray>, Vec<Ray>) = rays
        .into_iter()
        .partition(|r| r.value.as_constant().is_some());
    let mut best: Option<Ray> = None;
    for r in consts.into_iter().chain(params.drain(..)) {
        best = Some(match best {
            None => r,
            Some(prev) => tighten_same_dir(domain, prev, r)?,
        });
    }
    Some(best)
}

fn check_single_ray(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    r: &Ray,
    x: &SymbolId,
) -> Option<bool> {
    let (Obligation::IntervalSignProof, Answer::IntervalSet { var, intervals }) =
        (&step.obligation, ctx.answer?)
    else {
        return Some(false);
    };
    if var != x {
        return Some(false);
    }
    let [iv] = intervals.as_slice() else {
        return Some(false);
    };
    if r.lower {
        Some(
            matches_bound(ctx.active_domain, iv.lower(), r.closed, &r.value)?
                && matches!(iv.upper().endpoint(), Endpoint::PosInf),
        )
    } else {
        Some(
            matches!(iv.lower().endpoint(), Endpoint::NegInf)
                && matches_bound(ctx.active_domain, iv.upper(), r.closed, &r.value)?,
        )
    }
}

fn check_bounded_rays(
    ctx: &VerificationContext<'_>,
    step: &crate::ast::Step,
    lo: &Ray,
    hi: &Ray,
    x: &SymbolId,
) -> Option<bool> {
    let width = hi.value.checked_sub(&lo.value).ok()?;
    let exists = match sign_of(ctx.active_domain, &width)? {
        Sign::Positive => true,
        Sign::Negative => false,
        Sign::Zero => lo.closed && hi.closed,
        _ => return None,
    };
    Some(match (&step.obligation, ctx.answer?) {
        (
            Obligation::NoSolutionProof,
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
        ) => !exists,
        (Obligation::IntervalSignProof, Answer::IntervalSet { var, intervals })
            if exists && var == x =>
        {
            let [iv] = intervals.as_slice() else {
                return None;
            };
            matches_bound(ctx.active_domain, iv.lower(), lo.closed, &lo.value)?
                && matches_bound(ctx.active_domain, iv.upper(), hi.closed, &hi.value)?
        }
        _ => false,
    })
}

fn prove(ctx: &VerificationContext<'_>, branch: &ConditionalBranch) -> Option<StepReport> {
    let [x] = ctx.target_vars else { return None };
    let [step] = branch.steps.as_slice() else {
        return None;
    };
    let Expr::System(rows) = ctx.original_problem else {
        return None;
    };
    if !(2..=3).contains(&rows.len())
        || ctx.active_domain.base_set != BaseSet::Real
        || step.before != *ctx.original_problem
        || step.before != step.after
        || step.kind != StepKind::Conclusion
        || step.detail.is_some()
        || !step.substeps.is_empty()
        || !step.args.is_empty()
        || step.confidence != Confidence::Proved
        || branch
            .condition
            .guards()
            .iter()
            .any(|g| g.lhs().free_symbols().contains(x))
    {
        return None;
    }
    let mut lo_rays = Vec::new();
    let mut hi_rays = Vec::new();
    for row in rows {
        if let Some(holds) = check_param_guard(ctx.active_domain, row, x) {
            if !holds {
                let valid = matches!(
                    (&step.obligation, ctx.answer?),
                    (
                        Obligation::NoSolutionProof,
                        Answer::NoSolution {
                            base_set: BaseSet::Real
                        }
                    )
                );
                return valid
                    .then(|| StepReport::new(0, step.rule.clone(), Some(Confidence::Proved)));
            }
            continue;
        }
        let r = ray(row, x)?;
        if r.lower {
            lo_rays.push(r);
        } else {
            hi_rays.push(r);
        }
    }
    let lo = tighten_all(ctx.active_domain, lo_rays)?;
    let hi = tighten_all(ctx.active_domain, hi_rays)?;
    let valid = match (lo, hi) {
        (Some(l), Some(h)) => check_bounded_rays(ctx, step, &l, &h, x)?,
        (Some(r), None) | (None, Some(r)) => check_single_ray(ctx, step, &r, x)?,
        (None, None) => return None,
    };
    valid.then(|| StepReport::new(0, step.rule.clone(), Some(Confidence::Proved)))
}

pub(super) fn verify(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
    index: usize,
) -> BranchReport {
    match prove(ctx, branch) {
        Some(report) => BranchReport::new(index, vec![report], vec![]),
        None => BranchReport::new(index, vec![], vec![VerifyFailure::IntervalSignMismatch]),
    }
}
