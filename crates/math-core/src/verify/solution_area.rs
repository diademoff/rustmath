//! Exact area and calculus answer cross-checks used by the solution audit.

use std::cmp::Ordering;

use super::calc_support::IntegralParts;
use super::calc_verify::primitive;
use super::{domain_check, eval, interval_roots, sturm, trig_equiv};
use crate::ast::{Answer, Confidence, Expr, FuncKind, Obligation, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

pub(super) fn calc_answer(
    obligation: &Obligation,
    answer: &Answer,
    after: &Expr,
) -> Option<VerifyFailure> {
    match (obligation, answer) {
        (
            Obligation::AntiderivativeCheck | Obligation::AntiderivativeBackSubst { .. },
            Answer::Antiderivative {
                expr,
                var,
                constant,
            },
        ) if constant != var
            && !expr.free_symbols().contains(constant)
            && trig_equiv::equivalent(expr, after) =>
        {
            None
        }
        (
            Obligation::DerivativeCheck
            | Obligation::ImplicitDerivCheck
            | Obligation::GradientCheck
            | Obligation::TaylorCheck
            | Obligation::LimitCheck
            | Obligation::DefiniteIntegralCheck
            | Obligation::AreaCheck,
            Answer::Expr(value),
        ) if value == after || trig_equiv::equivalent(value, after) => None,
        (Obligation::LimitCheck | Obligation::DefiniteIntegralCheck, Answer::Diverges { .. }) => {
            None
        }
        (Obligation::AntiderivativeCheck | Obligation::AntiderivativeBackSubst { .. }, _) => {
            Some(VerifyFailure::AntiderivativeMismatch)
        }
        (Obligation::DerivativeCheck, _) => Some(VerifyFailure::DerivativeMismatch),
        (Obligation::LimitCheck, _) => Some(VerifyFailure::LimitMismatch),
        (Obligation::DefiniteIntegralCheck, _) => Some(VerifyFailure::DefiniteIntegralMismatch),
        _ => Some(VerifyFailure::AreaPartitionIncomplete),
    }
}
pub(crate) fn exact_area(parts: &IntegralParts, claimed: &Expr, step: &Step) -> Option<bool> {
    let (f, Confidence::Proved) = primitive(parts, step)? else {
        return None;
    };
    let poly = UniPoly::from_expr(&parts.body, &parts.var).ok().flatten()?;
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    if start.cmp_real(&end).ok()? == Ordering::Greater {
        std::mem::swap(&mut start, &mut end);
    }
    let mut all_roots = interval_roots::roots_of(&poly)?;
    all_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    all_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    if sturm::real_root_count(&poly).ok()? != all_roots.len() {
        return None;
    }
    let mut points = vec![start.clone()];
    points.extend(all_roots.into_iter().filter(|r| inside(r, &start, &end)));
    points.push(end);
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        total = total
            .checked_add(&area_piece(&f, &parts.var, &pair[0], &pair[1])?)
            .ok()?;
    }
    Some(eval::eval_diff_is_zero(&total.to_expr(), claimed))
}
fn inside(value: &QuadSurd, start: &QuadSurd, end: &QuadSurd) -> bool {
    value.cmp_real(start).ok() == Some(Ordering::Greater)
        && value.cmp_real(end).ok() == Some(Ordering::Less)
}
fn quad_bound(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(expr).ok().flatten()
}
fn area_piece(f: &Expr, var: &SymbolId, start: &QuadSurd, end: &QuadSurd) -> Option<QuadSurd> {
    let piece = primitive_at(f, var, end)?
        .checked_sub(&primitive_at(f, var, start)?)
        .ok()?;
    if piece.sign_real().ok() != Some(Ordering::Less) {
        return Some(piece);
    }
    piece
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()
}
fn primitive_at(f: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    eval::constant_value(&domain_check::substitute_expr(f, var, &point.to_expr()))
}

/// Independent exact check for `∫_a^b (rest(x) + c * |p(x)|) dx` over quadratic surds.
pub(crate) fn exact_abs_definite(parts: &IntegralParts, claimed: &Expr) -> Option<bool> {
    let (rest, coeff, abs_poly) = split_abs_poly(&parts.body, &parts.var)?;
    let (mut start, mut end) = (quad_bound(&parts.lower)?, quad_bound(&parts.upper)?);
    let flip = start.cmp_real(&end).ok()? == Ordering::Greater;
    if flip {
        std::mem::swap(&mut start, &mut end);
    }
    let mut all_roots = interval_roots::roots_of(&abs_poly)?;
    all_roots.sort_by(|l, r| l.cmp_real(r).unwrap_or(Ordering::Equal));
    all_roots.dedup_by(|l, r| l.cmp_real(r).ok() == Some(Ordering::Equal));
    if sturm::real_root_count(&abs_poly).ok()? != all_roots.len() {
        return None;
    }
    let mut points = vec![start.clone()];
    points.extend(all_roots.into_iter().filter(|r| inside(r, &start, &end)));
    points.push(end);
    let half = QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?);
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for pair in points.windows(2) {
        let mid = pair[0]
            .checked_add(&pair[1])
            .ok()?
            .checked_mul(&half)
            .ok()?;
        let sign = if abs_poly.eval_surd(&mid).ok()?.sign_real().ok()? == Ordering::Less {
            Rat::from_i64(-1)
        } else {
            Rat::one()
        };
        let scale = coeff.checked_mul(&sign).ok()?;
        let piece = rest
            .checked_add(&abs_poly.checked_scale(&scale).ok()?)
            .ok()?;
        let prim = poly_antiderivative(&piece)?;
        let val = prim
            .eval_surd(&pair[1])
            .ok()?
            .checked_sub(&prim.eval_surd(&pair[0]).ok()?)
            .ok()?;
        total = total.checked_add(&val).ok()?;
    }
    if flip {
        total = total
            .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?;
    }
    Some(eval::eval_diff_is_zero(&total.to_expr(), claimed))
}

fn split_abs_poly(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, Rat, UniPoly)> {
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut rest_terms = Vec::new();
    let mut found: Option<(Rat, UniPoly)> = None;
    for item in items {
        if let Some((c, inner)) = scaled_abs_term(item) {
            let poly = UniPoly::from_expr(inner, var).ok().flatten()?;
            if poly.degree().is_none_or(|d| d == 0 || d > 2) {
                return None;
            }
            match &mut found {
                None => found = Some((c, poly)),
                Some((prev_c, prev_p)) if *prev_p == poly => {
                    *prev_c = prev_c.checked_add(&c).ok()?;
                }
                _ => return None,
            }
        } else {
            rest_terms.push(item.clone());
        }
    }
    let (coeff, abs_poly) = found?;
    if coeff.is_zero() {
        return None;
    }
    let rest_poly = if rest_terms.is_empty() {
        UniPoly::zero()
    } else {
        let rest_expr = if rest_terms.len() == 1 {
            rest_terms.remove(0)
        } else {
            Expr::add(rest_terms)
        };
        UniPoly::from_expr(&rest_expr, var).ok().flatten()?
    };
    Some((rest_poly, coeff, abs_poly))
}

fn scaled_abs_term(expr: &Expr) -> Option<(Rat, &Expr)> {
    if let Expr::Func(FuncKind::Abs, args) = expr {
        return (args.len() == 1).then(|| (Rat::one(), &args[0]));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut inner = None;
    for item in items {
        if let Some(r) = super::exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Func(FuncKind::Abs, args) = item
            && args.len() == 1
            && inner.is_none()
        {
            inner = Some(&args[0]);
        } else {
            return None;
        }
    }
    Some((coeff, inner?))
}

fn poly_antiderivative(poly: &UniPoly) -> Option<UniPoly> {
    let Some(deg) = poly.degree() else {
        return Some(UniPoly::zero());
    };
    let mut coeffs = vec![Rat::zero(); deg + 2];
    for (k, slot) in coeffs.iter_mut().enumerate().skip(1) {
        let c = poly.coeff(k - 1);
        if !c.is_zero() {
            let denom = Rat::from_i64(i64::try_from(k).ok()?);
            *slot = c.checked_div(&denom).ok()?;
        }
    }
    UniPoly::from_coeffs(coeffs).ok()
}
