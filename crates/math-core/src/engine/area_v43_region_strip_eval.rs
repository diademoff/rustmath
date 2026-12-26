//! Cell evaluation, sign-filtered radical roots, and exact strip integration.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;
use crate::verify::compare_verify::prove_real_ordering;

use super::super::surd::{
    complete_poly_roots, diff_expr, eval_poly_integral, floor_surd, neg_expr, rational_between,
    semicircle_integral, sort_dedup_surds, sqrt_linear_integral,
};
use super::{BoundFn, StripProblem, XConstraint};

pub(super) fn resolve_abs_at(bound: &BoundFn, x: &Rat) -> Option<BoundFn> {
    let mut poly = bound.poly.clone();
    for (c, p) in &bound.abs_terms {
        let sign = if p.eval_rat(x).ok()?.is_negative() {
            c.neg_val()
        } else {
            c.clone()
        };
        poly = poly.checked_add(&p.checked_scale(&sign).ok()?).ok()?;
    }
    Some(BoundFn {
        poly,
        abs_terms: Vec::new(),
        semi: bound.semi.clone(),
        lin_rad: bound.lin_rad.clone(),
    })
}

/// Roots of `poly(x) + c*sqrt(a*x + b) = 0`, rejecting spurious squaring roots.
pub(super) fn x_constraint_roots(cond: &XConstraint) -> Option<Vec<QuadSurd>> {
    let Some(lr) = &cond.lin_rad else {
        return complete_poly_roots(&cond.poly);
    };
    let rad_poly = UniPoly::from_coeffs(vec![lr.b.clone(), lr.a.clone()]).ok()?;
    filter_radical_roots(&cond.poly, &lr.coeff, &rad_poly)
}

/// Intersections of two smooth pieces, rejecting spurious squaring roots.
pub(super) fn intersect_smooth(a: &BoundFn, b: &BoundFn) -> Option<Vec<QuadSurd>> {
    let dp = a.poly.checked_sub(&b.poly).ok()?;
    match (&a.semi, &b.semi, &a.lin_rad, &b.lin_rad) {
        (None, None, None, None) => complete_poly_roots(&dp),
        (Some(s), None, None, None) => {
            let rad = semi_rad_poly(&s.cx, &s.r2)?;
            filter_radical_roots(&dp, &s.coeff, &rad)
        }
        (None, Some(s), None, None) => {
            let rad = semi_rad_poly(&s.cx, &s.r2)?;
            filter_radical_roots(&dp, &s.coeff.neg_val(), &rad)
        }
        (None, None, Some(lr), None) => {
            let rad = UniPoly::from_coeffs(vec![lr.b.clone(), lr.a.clone()]).ok()?;
            filter_radical_roots(&dp, &lr.coeff, &rad)
        }
        (None, None, None, Some(lr)) => {
            let rad = UniPoly::from_coeffs(vec![lr.b.clone(), lr.a.clone()]).ok()?;
            filter_radical_roots(&dp, &lr.coeff.neg_val(), &rad)
        }
        _ => Some(Vec::new()),
    }
}

fn semi_rad_poly(cx: &Rat, r2: &Rat) -> Option<UniPoly> {
    let x_minus_c = UniPoly::from_coeffs(vec![cx.neg_val(), Rat::one()]).ok()?;
    UniPoly::constant(r2.clone())
        .checked_sub(&x_minus_c.checked_mul(&x_minus_c).ok()?)
        .ok()
}

/// Exact roots of `dp(x) + coeff * sqrt(rad(x)) = 0` (`rad(r) >= 0` and `coeff * dp(r) <= 0`).
fn filter_radical_roots(dp: &UniPoly, coeff: &Rat, rad: &UniPoly) -> Option<Vec<QuadSurd>> {
    let p_sq = dp.checked_mul(dp).ok()?;
    let c2 = coeff.checked_mul(coeff).ok()?;
    let eq = p_sq.checked_sub(&rad.checked_scale(&c2).ok()?).ok()?;
    let cands = complete_poly_roots(&eq)?;
    let c_surd = QuadSurd::from_rat(coeff);
    let mut kept = Vec::new();
    for r in cands {
        let rad_v = rad.eval_surd(&r).ok()?;
        let dp_v = dp.eval_surd(&r).ok()?;
        let prod = c_surd.checked_mul(&dp_v).ok()?;
        if rad_v.sign_real().ok()? != Ordering::Less && prod.sign_real().ok()? != Ordering::Greater
        {
            kept.push(r);
        }
    }
    Some(kept)
}

pub(super) fn check_bounded_tails(prob: &StripProblem, points: &[QuadSurd]) -> bool {
    let check_at = |x: &Rat| -> bool {
        if !x_conds_hold(prob, x) {
            return true;
        }
        let Some((_, hi)) = pick_extreme(&prob.uppers, x, true) else {
            return false;
        };
        let Some((_, lo)) = pick_extreme(&prob.lowers, x, false) else {
            return false;
        };
        matches!(
            prove_real_ordering(&hi, &lo, 0),
            Some(Ordering::Less | Ordering::Equal)
        ) || crate::verify::constant_expr_surd(&diff_expr(&hi, &lo))
            .and_then(|s| s.sign_real().ok())
            .is_some_and(|ord| ord != Ordering::Greater)
    };
    if prob.x_min.is_none() {
        let Some(left) = floor_surd(&points[0]).and_then(|v| v.checked_sub(&Int::one()).ok())
        else {
            return false;
        };
        if !check_at(&Rat::from_int(left)) {
            return false;
        }
    }
    if prob.x_max.is_none() {
        let Some(last) = points.last() else {
            return false;
        };
        let Some(right) = floor_surd(last).and_then(|v| v.checked_add(&Int::from_i64(2)).ok())
        else {
            return false;
        };
        if !check_at(&Rat::from_int(right)) {
            return false;
        }
    }
    true
}

fn x_conds_hold(prob: &StripProblem, x: &Rat) -> bool {
    let x_expr = rat_to_expr(x);
    for cond in &prob.x_conds {
        let sub = crate::verify::domain_check_substitute(&cond.raw, &prob.x_var, &x_expr);
        let ord = prove_real_ordering(&sub, &Expr::int(0), 0)
            .or_else(|| crate::verify::constant_expr_surd(&sub)?.sign_real().ok());
        let ok = if cond.strict {
            ord == Some(Ordering::Greater)
        } else {
            matches!(ord, Some(Ordering::Greater | Ordering::Equal))
        };
        if !ok {
            return false;
        }
    }
    true
}

fn eval_bound_expr_at(bound: &BoundFn, x: &Rat) -> Option<Expr> {
    let resolved = resolve_abs_at(bound, x)?;
    let mut terms = vec![rat_to_expr(&resolved.poly.eval_rat(x).ok()?)];
    if let Some(s) = &resolved.semi {
        let dx = x.checked_sub(&s.cx).ok()?;
        let rad = s.r2.checked_sub(&dx.checked_mul(&dx).ok()?).ok()?;
        if rad.is_negative() {
            return None;
        }
        terms.push(Expr::mul(vec![
            rat_to_expr(&s.coeff),
            Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&rad)]),
        ]));
    }
    if let Some(lr) = &resolved.lin_rad {
        let rad = lr.a.checked_mul(x).ok()?.checked_add(&lr.b).ok()?;
        if rad.is_negative() {
            return None;
        }
        terms.push(Expr::mul(vec![
            rat_to_expr(&lr.coeff),
            Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&rad)]),
        ]));
    }
    Some(if terms.len() == 1 {
        terms.remove(0)
    } else {
        Expr::add(terms)
    })
}

fn pick_extreme(bounds: &[BoundFn], x: &Rat, want_min: bool) -> Option<(usize, Expr)> {
    let mut best_idx = 0usize;
    let mut best_val = eval_bound_expr_at(&bounds[0], x)?;
    for (idx, b) in bounds.iter().enumerate().skip(1) {
        let val = eval_bound_expr_at(b, x)?;
        let ord = prove_real_ordering(&val, &best_val, 0)?;
        let better = if want_min {
            ord == Ordering::Less
        } else {
            ord == Ordering::Greater
        };
        if better {
            best_idx = idx;
            best_val = val;
        }
    }
    Some((best_idx, best_val))
}

pub(super) fn integrate_strip_cell(
    prob: &StripProblem,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Result<Option<Expr>, Unsupported> {
    let Some(mid) = rational_between(lo, hi) else {
        return Ok(None);
    };
    if !x_conds_hold(prob, &mid) {
        return Ok(None);
    }
    let Some((hi_idx, hi_val)) = pick_extreme(&prob.uppers, &mid, true) else {
        return Ok(None);
    };
    let Some((lo_idx, lo_val)) = pick_extreme(&prob.lowers, &mid, false) else {
        return Ok(None);
    };
    let pos = prove_real_ordering(&hi_val, &lo_val, 0) == Some(Ordering::Greater)
        || crate::verify::constant_expr_surd(&diff_expr(&hi_val, &lo_val))
            .and_then(|s| s.sign_real().ok())
            == Some(Ordering::Greater);
    if !pos {
        return Ok(None);
    }
    let Some(hi_fn) = resolve_abs_at(&prob.uppers[hi_idx], &mid) else {
        return Ok(None);
    };
    let Some(lo_fn) = resolve_abs_at(&prob.lowers[lo_idx], &mid) else {
        return Ok(None);
    };
    let Some(val) = integrate_smooth_diff(&hi_fn, &lo_fn, lo, hi) else {
        return Ok(None);
    };
    Ok(Some(canon(&val)?))
}

fn integrate_smooth_diff(
    hi_fn: &BoundFn,
    lo_fn: &BoundFn,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let dp = hi_fn.poly.checked_sub(&lo_fn.poly).ok()?;
    let mut terms = vec![eval_poly_integral(&dp, lo, hi)?];
    if let Some(s) = &hi_fn.semi {
        terms.push(Expr::mul(vec![
            rat_to_expr(&s.coeff),
            semicircle_integral(&s.r2, &s.cx, lo, hi)?,
        ]));
    }
    if let Some(s) = &lo_fn.semi {
        terms.push(neg_expr(&Expr::mul(vec![
            rat_to_expr(&s.coeff),
            semicircle_integral(&s.r2, &s.cx, lo, hi)?,
        ])));
    }
    if let Some(lr) = &hi_fn.lin_rad {
        terms.push(Expr::mul(vec![
            rat_to_expr(&lr.coeff),
            sqrt_linear_integral(&lr.a, &lr.b, lo, hi)?,
        ]));
    }
    if let Some(lr) = &lo_fn.lin_rad {
        terms.push(neg_expr(&Expr::mul(vec![
            rat_to_expr(&lr.coeff),
            sqrt_linear_integral(&lr.a, &lr.b, lo, hi)?,
        ])));
    }
    Some(Expr::add(terms))
}

/// Evaluates `int_lo^hi (m*x + c) dx` when `m, c` are `QuadSurd`.
pub(in super::super) fn linear_surd_integral(
    m: &QuadSurd,
    c: &QuadSurd,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let half = QuadSurd::from_rat(&Rat::new(Int::one(), Int::from_i64(2)).ok()?);
    let eval_at = |x: &QuadSurd| -> Option<QuadSurd> {
        let q = m
            .checked_mul(x)
            .ok()?
            .checked_mul(x)
            .ok()?
            .checked_mul(&half)
            .ok()?;
        q.checked_add(&c.checked_mul(x).ok()?).ok()
    };
    Some(eval_at(hi)?.checked_sub(&eval_at(lo)?).ok()?.to_expr())
}

pub(super) fn collect_breakpoints(prob: &StripProblem) -> Option<Vec<QuadSurd>> {
    let mut abs_zeros = Vec::new();
    for b in prob.lowers.iter().chain(prob.uppers.iter()) {
        for (_, p) in &b.abs_terms {
            abs_zeros.extend(complete_poly_roots(p)?);
        }
    }
    let abs_zeros = sort_dedup_surds(abs_zeros)?;
    let mut pts = abs_zeros.clone();
    pts.extend(prob.x_min.iter().cloned());
    pts.extend(prob.x_max.iter().cloned());
    for cond in &prob.x_conds {
        pts.extend(x_constraint_roots(cond)?);
    }
    for sample in build_abs_sample_points(&abs_zeros)? {
        collect_cell_intersections(prob, &sample, &mut pts)?;
    }
    clip_breakpoints(sort_dedup_surds(pts)?, &prob.x_min, &prob.x_max)
}

fn collect_cell_intersections(
    prob: &StripProblem,
    sample: &Rat,
    pts: &mut Vec<QuadSurd>,
) -> Option<()> {
    let lo: Vec<BoundFn> = prob
        .lowers
        .iter()
        .map(|b| resolve_abs_at(b, sample))
        .collect::<Option<Vec<_>>>()?;
    let hi: Vec<BoundFn> = prob
        .uppers
        .iter()
        .map(|b| resolve_abs_at(b, sample))
        .collect::<Option<Vec<_>>>()?;
    for a in &lo {
        for b in &hi {
            pts.extend(intersect_smooth(a, b)?);
        }
    }
    for group in [&lo, &hi] {
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                pts.extend(intersect_smooth(&group[i], &group[j])?);
            }
        }
    }
    Some(())
}

fn clip_breakpoints(
    sorted: Vec<QuadSurd>,
    x_min: &Option<QuadSurd>,
    x_max: &Option<QuadSurd>,
) -> Option<Vec<QuadSurd>> {
    let mut clipped = Vec::new();
    for pt in sorted {
        let lo_ok = x_min
            .as_ref()
            .is_none_or(|lo| pt.cmp_real(lo).ok() != Some(Ordering::Less));
        let hi_ok = x_max
            .as_ref()
            .is_none_or(|hi| pt.cmp_real(hi).ok() != Some(Ordering::Greater));
        if lo_ok && hi_ok {
            clipped.push(pt);
        }
    }
    Some(clipped)
}

fn build_abs_sample_points(zeros: &[QuadSurd]) -> Option<Vec<Rat>> {
    if zeros.is_empty() {
        return Some(vec![Rat::zero()]);
    }
    let mut samples = Vec::with_capacity(zeros.len() + 1);
    let left_int = floor_surd(&zeros[0])?.checked_sub(&Int::one()).ok()?;
    samples.push(Rat::from_int(left_int));
    for pair in zeros.windows(2) {
        samples.push(rational_between(&pair[0], &pair[1])?);
    }
    let right_int = floor_surd(zeros.last()?)?
        .checked_add(&Int::from_i64(2))
        .ok()?;
    samples.push(Rat::from_int(right_int));
    Some(samples)
}
