//! Shared root substitution checks for real and complex domains.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{BaseSet, Constraint, Expr, Root, SymbolId, VerifyFailure};
use crate::poly::unipoly::UniPoly;

use super::eval;
use super::obligations::VerificationContext;
use super::rational_eval::univariate;
use super::rational_eval::univariate_fraction;
use super::{complex_verify, domain_check};

pub(super) fn check_roots(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    for root in roots {
        if ctx.active_domain.base_set == BaseSet::Complex {
            if !complex_verify::check_complex_root(ctx.original_problem, var, &root.expr) {
                return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
            }
            if let Some(failure) = complex_nonzero_guard(ctx, var, &root.expr) {
                return Some(failure);
            }
            continue;
        }
        if radical_zero(ctx, var, &root.expr) {
            continue;
        }
        let Some(root_val) = eval::constant_value(&root.expr) else {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        };
        let zero = match eval::residual_at(ctx.original_problem, var, &root.expr) {
            Some(value) => value.is_zero(),
            None => scaled_poly_zero(ctx.original_problem, var, &root_val),
        };
        if !zero {
            return Some(VerifyFailure::InvalidRoot(root.expr.clone()));
        }
        if let Some(constraint) = domain_check::violated_constraint(
            ctx.active_domain,
            ctx.original_problem,
            var,
            &root_val,
        ) {
            return Some(VerifyFailure::MissingDomainGuard(constraint));
        }
    }
    None
}

/// Checks `P(r) == 0` when `P(x) = s * Q(x)` for a nonzero constant `s` in
/// `Q(sqrt(d))` and `Q(x)` in `Q[x]`, avoiding cross-surd field conflicts.
fn scaled_poly_zero(
    problem: &crate::ast::Expr,
    var: &SymbolId,
    root_val: &crate::canon::surd::QuadSurd,
) -> bool {
    let Ok(Some(poly)) = eval::equation_residual(problem) else {
        return false;
    };
    let Some(coeffs) = univariate(&poly, var) else {
        return false;
    };
    let Some((&max_deg, lead)) = coeffs.iter().next_back() else {
        return true;
    };
    if lead.is_zero() || lead.b().is_zero() {
        return false;
    }
    let Ok(degree) = usize::try_from(max_deg) else {
        return false;
    };
    let mut dense = vec![crate::num::Rat::zero(); degree + 1];
    for (deg, coeff) in &coeffs {
        let Ok(ratio) = coeff.checked_div(lead) else {
            return false;
        };
        if !ratio.b().is_zero() {
            return false;
        }
        let Ok(slot) = usize::try_from(*deg) else {
            return false;
        };
        dense[slot] = ratio.a().clone();
    }
    crate::poly::unipoly::UniPoly::from_coeffs(dense)
        .ok()
        .and_then(|q| q.eval_surd(root_val).ok())
        .is_some_and(|val| val.is_zero())
}

pub(super) fn complex_root_isolation(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    match check_roots(ctx, var, roots) {
        None => {
            let total: u32 = roots.iter().map(|root| u32::from(root.multiplicity)).sum();
            if total == u32::from(degree) && check_complex_completeness(ctx, var, roots).is_none() {
                return None;
            }
        }
        Some(failure @ VerifyFailure::MissingDomainGuard(_)) => return Some(failure),
        Some(_) => {}
    }
    super::complex_eq_verify::check_complex_eq_isolation(ctx, var, roots, degree)
}

/// Verifies distinctness, positive multiplicities, derivative vanishing `P^(k)(r)=0`
/// for `0 <= k < m`, and `sum(m) == deg(P_reduced)`.
pub(super) fn check_complex_completeness(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    if roots.iter().any(|root| root.multiplicity == 0) {
        return Some(VerifyFailure::VietaMismatch);
    }
    for (i, left) in roots.iter().enumerate() {
        for right in &roots[i + 1..] {
            if complex_verify::equivalent(&left.expr, &right.expr) {
                return Some(VerifyFailure::VietaMismatch);
            }
        }
    }
    let Some(poly) = reduced_unipoly(ctx, var) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(actual) = poly.degree().and_then(|d| u32::try_from(d).ok()) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let total: u32 = roots.iter().map(|root| u32::from(root.multiplicity)).sum();
    if total != actual {
        return Some(VerifyFailure::VietaMismatch);
    }
    for root in roots {
        let mut deriv = poly.clone();
        for _ in 1..root.multiplicity {
            let Ok(next) = deriv.derivative() else {
                return Some(VerifyFailure::VietaMismatch);
            };
            deriv = next;
            if !complex_verify::vanishes_at(&deriv.to_expr(var), var, &root.expr) {
                return Some(VerifyFailure::VietaMismatch);
            }
        }
    }
    None
}

/// Pole-reduced univariate numerator polynomial over `Q[var]` (rejects real-only ops).
fn reduced_unipoly(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> Option<crate::poly::unipoly::UniPoly> {
    if eval::contains_real_only_op(ctx.original_problem) {
        return None;
    }
    let Expr::Rel(crate::ast::RelOp::Eq, left, right) = ctx.original_problem else {
        return None;
    };
    let (mut reduced, denom) = univariate_fraction(left, right, var)?;
    for _ in 0..=16 {
        let gcd = reduced.checked_gcd(&denom).ok()?;
        if gcd.degree().is_none_or(|d| d == 0) {
            break;
        }
        let (quot, rem) = reduced.checked_div_rem(&gcd).ok()?;
        if !rem.is_zero() {
            return None;
        }
        reduced = quot;
    }
    Some(reduced)
}

pub(super) fn complex_nonzero_guard(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    root: &crate::ast::Expr,
) -> Option<VerifyFailure> {
    let mut required = BTreeSet::new();
    domain_check::collect_required(
        ctx.original_problem,
        ctx.active_domain.base_set,
        &mut required,
    );
    for constraint in ctx.active_domain.constraints.iter().chain(required.iter()) {
        if let Constraint::NonZero(expr) = constraint {
            let substituted = domain_check::substitute_expr(expr, var, root);
            if !complex_verify::is_provably_nonzero(&substituted) {
                return Some(VerifyFailure::MissingDomainGuard(constraint.clone()));
            }
        }
    }
    None
}

/// A real signed radical satisfies P whenever X^n - r divides P (and is coprime to D for N/D = 0).
pub(super) fn radical_zero(ctx: &VerificationContext<'_>, var: &SymbolId, root: &Expr) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    let Expr::Rel(crate::ast::RelOp::Eq, a, b) = ctx.original_problem else {
        return false;
    };
    if domain_check::has_no_domain_guards(ctx.active_domain, ctx.original_problem) {
        let residual = super::solution::difference_expr(a, b);
        return UniPoly::from_expr(&residual, var)
            .ok()
            .flatten()
            .is_some_and(|poly| radical_remainder(&poly, root) == Some(true));
    }
    let Some(div) = radical_divisor(root) else {
        return false;
    };
    let Some((numer, denom)) = univariate_fraction(a, b, var) else {
        return false;
    };
    numer.checked_div_rem(&div).is_ok_and(|(_, r)| r.is_zero())
        && denom.checked_gcd(&div).is_ok_and(|g| g.degree() == Some(0))
}

pub(super) fn radical_remainder(poly: &UniPoly, root: &Expr) -> Option<bool> {
    Some(
        poly.checked_div_rem(&radical_divisor(root)?)
            .ok()?
            .1
            .is_zero(),
    )
}

// Derivatives below the claimed order vanish, and the next has no common root.
pub(super) fn valid_multiplicity(poly: &UniPoly, root: &Root) -> Option<bool> {
    if root.multiplicity == 0 || usize::from(root.multiplicity) > poly.degree()? {
        return Some(false);
    }
    let mut derived = poly.clone();
    if let Some(value) = super::exact_eval::constant_expr_value(&root.expr) {
        for _ in 0..root.multiplicity {
            if !derived.eval_surd(&value).ok()?.is_zero() {
                return Some(false);
            }
            derived = derived.derivative().ok()?;
        }
        return Some(!derived.eval_surd(&value).ok()?.is_zero());
    }
    let divisor = radical_divisor(&root.expr)?;
    for _ in 0..root.multiplicity {
        if !derived.checked_div_rem(&divisor).ok()?.1.is_zero() {
            return Some(false);
        }
        derived = derived.derivative().ok()?;
    }
    Some(derived.checked_gcd(&divisor).ok()?.degree() == Some(0))
}

pub(super) fn radical_divisor(root: &Expr) -> Option<UniPoly> {
    let (shift, rad_part) = split_shifted_radical(root)?;
    let (negative, r) = match rad_part {
        Expr::Mul(items) => match items.as_slice() {
            [minus, r] if *minus == Expr::int(-1) => (true, r),
            _ => return None,
        },
        _ => (false, rad_part),
    };
    let Expr::Func(crate::ast::FuncKind::Root, args) = r else {
        return None;
    };
    let [degree, value] = args.as_slice() else {
        return None;
    };
    let n = usize::try_from(super::exact_eval::as_int(degree)?.to_i64()?).ok()?;
    let mut rad = super::exact_eval::as_rat(value)?;
    if !(2..=8).contains(&n) || (n % 2 == 0 && rad.is_negative()) {
        return None;
    }
    if negative && n % 2 == 1 {
        rad = rad.neg_val();
    }
    if shift.is_zero() {
        let mut coeff = vec![crate::num::Rat::zero(); n + 1];
        coeff[0] = rad.neg_val();
        coeff[n] = crate::num::Rat::one();
        return UniPoly::from_coeffs(coeff).ok();
    }
    // Minimal annihilator for `shift ± root(n, rad)` is `(X - shift)^n - rad`.
    let linear = UniPoly::from_coeffs(vec![shift.neg_val(), crate::num::Rat::one()]).ok()?;
    let mut pow = UniPoly::one();
    for _ in 0..n {
        pow = pow.checked_mul(&linear).ok()?;
    }
    pow.checked_sub(&UniPoly::constant(rad)).ok()
}

fn split_shifted_radical(root: &Expr) -> Option<(crate::num::Rat, &Expr)> {
    if let Expr::Add(items) = root
        && items.len() == 2
    {
        if let Some(c) = super::exact_eval::constant_rational(&items[0]) {
            return Some((c, &items[1]));
        }
        if let Some(c) = super::exact_eval::constant_rational(&items[1]) {
            return Some((c, &items[0]));
        }
        return None;
    }
    Some((crate::num::Rat::zero(), root))
}
