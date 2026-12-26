//! Independent TCB breakpoint certification, cell sign check, and verified strip integration.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::super::numeric_eval::rat_expr;
use super::super::super::{diff, domain_check, eval, exact_eval, interval_roots, rat_interval};
use super::super::surd::{
    certified_poly_roots, diff_expr, eval_poly_surd, floor_surd, neg_expr, poly_integral_verified,
    rational_between, semicircle_integral_verified, sqrt_linear_integral_verified,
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

pub(super) fn x_constraint_roots(cond: &XConstraint) -> Option<Vec<QuadSurd>> {
    let Some(lr) = &cond.lin_rad else {
        return certified_poly_roots(&cond.poly);
    };
    let rad = UniPoly::from_coeffs(vec![lr.b.clone(), lr.a.clone()]).ok()?;
    let c2 = lr.coeff.checked_mul(&lr.coeff).ok()?;
    let eq = cond
        .poly
        .checked_mul(&cond.poly)
        .ok()?
        .checked_sub(&rad.checked_scale(&c2).ok()?)
        .ok()?;
    filter_radical_roots(&certified_poly_roots(&eq)?, &cond.poly, &lr.coeff, &rad)
}

pub(super) fn intersect_smooth(a: &BoundFn, b: &BoundFn) -> Option<Vec<QuadSurd>> {
    let dp = a.poly.checked_sub(&b.poly).ok()?;
    match (&a.semi, &b.semi, &a.lin_rad, &b.lin_rad) {
        (None, None, None, None) => certified_poly_roots(&dp),
        (Some(s), None, None, None) => semi_poly_roots(&dp, &s.coeff, s),
        (None, Some(s), None, None) => semi_poly_roots(&dp, &s.coeff.neg_val(), s),
        (None, None, Some(lr), None) => linrad_poly_roots(&dp, &lr.coeff, lr),
        (None, None, None, Some(lr)) => linrad_poly_roots(&dp, &lr.coeff.neg_val(), lr),
        _ => None,
    }
}

fn semi_poly_roots(dp: &UniPoly, c: &Rat, s: &super::SemiRad) -> Option<Vec<QuadSurd>> {
    let t = UniPoly::from_coeffs(vec![s.cx.neg_val(), Rat::one()]).ok()?;
    let rad = UniPoly::constant(s.r2.clone())
        .checked_sub(&t.checked_mul(&t).ok()?)
        .ok()?;
    let c2 = c.checked_mul(c).ok()?;
    let eq = dp
        .checked_mul(dp)
        .ok()?
        .checked_sub(&rad.checked_scale(&c2).ok()?)
        .ok()?;
    filter_radical_roots(&certified_poly_roots(&eq)?, dp, c, &rad)
}

fn linrad_poly_roots(dp: &UniPoly, c: &Rat, lr: &super::LinRad) -> Option<Vec<QuadSurd>> {
    let rad = UniPoly::from_coeffs(vec![lr.b.clone(), lr.a.clone()]).ok()?;
    let c2 = c.checked_mul(c).ok()?;
    let eq = dp
        .checked_mul(dp)
        .ok()?
        .checked_sub(&rad.checked_scale(&c2).ok()?)
        .ok()?;
    filter_radical_roots(&certified_poly_roots(&eq)?, dp, c, &rad)
}

fn filter_radical_roots(
    candidates: &[QuadSurd],
    dp: &UniPoly,
    c: &Rat,
    rad: &UniPoly,
) -> Option<Vec<QuadSurd>> {
    let mut kept = Vec::new();
    for r in candidates {
        let rad_v = eval_poly_surd(rad, r)?;
        if rad_v.sign_real().ok()? == Ordering::Less {
            continue;
        }
        let dp_v = eval_poly_surd(dp, r)?;
        let prod = dp_v.checked_mul(&QuadSurd::from_rat(c)).ok()?;
        if prod.sign_real().ok()? != Ordering::Greater {
            kept.push(r.clone());
        }
    }
    Some(kept)
}

pub(super) fn check_bounded_tails(prob: &StripProblem, points: &[QuadSurd]) -> bool {
    if prob.x_min.is_none()
        && let Some(first) = points.first()
        && let Some(lo_int) = floor_surd(first).and_then(|f| f.checked_sub(&Int::from_i64(2)).ok())
        && is_active_at(prob, &Rat::from_int(lo_int)).unwrap_or(true)
    {
        return false;
    }
    if prob.x_max.is_none()
        && let Some(last) = points.last()
        && let Some(hi_int) = floor_surd(last).and_then(|f| f.checked_add(&Int::from_i64(3)).ok())
        && is_active_at(prob, &Rat::from_int(hi_int)).unwrap_or(true)
    {
        return false;
    }
    true
}

fn is_active_at(prob: &StripProblem, x: &Rat) -> Option<bool> {
    if !x_conds_hold(prob, x)? {
        return Some(false);
    }
    let lo_i = pick_extreme(&prob.lowers, x, true)?;
    let hi_i = pick_extreme(&prob.uppers, x, false)?;
    let lo_e = eval_bound_expr(&resolve_abs_at(&prob.lowers[lo_i], x)?, x)?;
    let hi_e = eval_bound_expr(&resolve_abs_at(&prob.uppers[hi_i], x)?, x)?;
    Some(compare_const_exprs(&hi_e, &lo_e)? == Ordering::Greater)
}

fn x_conds_hold(prob: &StripProblem, x: &Rat) -> Option<bool> {
    let rx = rat_expr(x);
    for cond in &prob.x_conds {
        let sub = domain_check::substitute_expr(&cond.raw, &prob.x_var, &rx);
        let ord = compare_const_exprs(&sub, &Expr::int(0))?;
        if ord == Ordering::Less || (cond.strict && ord == Ordering::Equal) {
            return Some(false);
        }
    }
    Some(true)
}

fn pick_extreme(bounds: &[BoundFn], x: &Rat, want_max: bool) -> Option<usize> {
    let mut best_i = 0;
    let mut best_e = eval_bound_expr(&resolve_abs_at(&bounds[0], x)?, x)?;
    for (i, b) in bounds.iter().enumerate().skip(1) {
        let cand_e = eval_bound_expr(&resolve_abs_at(b, x)?, x)?;
        let ord = compare_const_exprs(&cand_e, &best_e)?;
        let better = if want_max {
            ord == Ordering::Greater
        } else {
            ord == Ordering::Less
        };
        if better {
            best_i = i;
            best_e = cand_e;
        }
    }
    Some(best_i)
}

fn eval_bound_expr(smooth: &BoundFn, x: &Rat) -> Option<Expr> {
    let mut terms = vec![rat_expr(&smooth.poly.eval_rat(x).ok()?)];
    if let Some(s) = &smooth.semi {
        let dx = x.checked_sub(&s.cx).ok()?;
        let rad = s.r2.checked_sub(&dx.checked_mul(&dx).ok()?).ok()?;
        if rad.is_negative() {
            return None;
        }
        terms.push(Expr::mul(vec![
            rat_expr(&s.coeff),
            Expr::func(FuncKind::Sqrt, vec![rat_expr(&rad)]),
        ]));
    }
    if let Some(lr) = &smooth.lin_rad {
        let rad = lr.a.checked_mul(x).ok()?.checked_add(&lr.b).ok()?;
        if rad.is_negative() {
            return None;
        }
        terms.push(Expr::mul(vec![
            rat_expr(&lr.coeff),
            Expr::func(FuncKind::Sqrt, vec![rat_expr(&rad)]),
        ]));
    }
    Some(Expr::add(terms))
}

fn compare_const_exprs(a: &Expr, b: &Expr) -> Option<Ordering> {
    let diff = diff_expr(a, b);
    if let Some(v) = exact_eval::constant_expr_value(&diff) {
        return v.sign_real().ok();
    }
    if rat_interval::is_interval_positive(&diff) {
        return Some(Ordering::Greater);
    }
    if rat_interval::is_interval_negative(&diff) {
        return Some(Ordering::Less);
    }
    if let Some(ord) = super::super::super::compare_verify::prove_real_ordering(a, b, 0) {
        return Some(ord);
    }
    eval::eval_diff_is_zero(a, b).then_some(Ordering::Equal)
}

pub(super) fn integrate_strip_cell_verified(
    prob: &StripProblem,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let mid = rational_between(lo, hi)?;
    if !x_conds_hold(prob, &mid)? {
        return None;
    }
    let lo_idx = pick_extreme(&prob.lowers, &mid, true)?;
    let hi_idx = pick_extreme(&prob.uppers, &mid, false)?;
    let lo_fn = resolve_abs_at(&prob.lowers[lo_idx], &mid)?;
    let hi_fn = resolve_abs_at(&prob.uppers[hi_idx], &mid)?;
    let lo_e = eval_bound_expr(&lo_fn, &mid)?;
    let hi_e = eval_bound_expr(&hi_fn, &mid)?;
    if compare_const_exprs(&hi_e, &lo_e)? != Ordering::Greater {
        return None;
    }
    integrate_smooth_diff_verified(&hi_fn, &lo_fn, lo, hi)
}

fn integrate_smooth_diff_verified(
    hi_fn: &BoundFn,
    lo_fn: &BoundFn,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let poly_diff = hi_fn.poly.checked_sub(&lo_fn.poly).ok()?;
    let mut terms = vec![poly_integral_verified(&poly_diff, lo, hi)?];
    if let Some(s) = &hi_fn.semi {
        terms.push(Expr::mul(vec![
            rat_expr(&s.coeff),
            semicircle_integral_verified(&s.r2, &s.cx, lo, hi)?,
        ]));
    }
    if let Some(s) = &lo_fn.semi {
        terms.push(neg_expr(&Expr::mul(vec![
            rat_expr(&s.coeff),
            semicircle_integral_verified(&s.r2, &s.cx, lo, hi)?,
        ])));
    }
    if let Some(lr) = &hi_fn.lin_rad {
        terms.push(Expr::mul(vec![
            rat_expr(&lr.coeff),
            sqrt_linear_integral_verified(&lr.a, &lr.b, lo, hi)?,
        ]));
    }
    if let Some(lr) = &lo_fn.lin_rad {
        terms.push(neg_expr(&Expr::mul(vec![
            rat_expr(&lr.coeff),
            sqrt_linear_integral_verified(&lr.a, &lr.b, lo, hi)?,
        ])));
    }
    Some(Expr::add(terms))
}

/// Evaluates `int_lo^hi (m*x + c) dx` after verifying `d/dx[(m/2)x^2 + c*x] == m*x + c`.
pub(in super::super) fn linear_surd_integral_verified(
    m: &QuadSurd,
    c: &QuadSurd,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<Expr> {
    let x = SymbolId::new("x");
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let prim = Expr::add(vec![
        Expr::mul(vec![
            rat_expr(&half),
            m.to_expr(),
            Expr::pow(Expr::Symbol(x.clone()), Expr::int(2)),
        ]),
        Expr::mul(vec![c.to_expr(), Expr::Symbol(x.clone())]),
    ]);
    let integrand = Expr::add(vec![
        Expr::mul(vec![m.to_expr(), Expr::Symbol(x.clone())]),
        c.to_expr(),
    ]);
    let deriv = diff::differentiate(&prim, &x).ok()?;
    if !eval::eval_diff_is_zero(&deriv, &integrand) {
        return None;
    }
    let hs = QuadSurd::from_rat(&half);
    let eval_at = |pt: &QuadSurd| -> Option<QuadSurd> {
        let q = m
            .checked_mul(pt)
            .ok()?
            .checked_mul(pt)
            .ok()?
            .checked_mul(&hs)
            .ok()?;
        q.checked_add(&c.checked_mul(pt).ok()?).ok()
    };
    Some(eval_at(hi)?.checked_sub(&eval_at(lo)?).ok()?.to_expr())
}

pub(super) fn collect_breakpoints(prob: &StripProblem) -> Option<Vec<QuadSurd>> {
    let mut abs_zeros = Vec::new();
    for b in prob.lowers.iter().chain(prob.uppers.iter()) {
        for (_, p) in &b.abs_terms {
            abs_zeros.extend(certified_poly_roots(p)?);
        }
    }
    let abs_zeros = interval_roots::sorted_critical(abs_zeros)?;
    let mut pts = abs_zeros.clone();
    pts.extend(prob.x_min.iter().cloned());
    pts.extend(prob.x_max.iter().cloned());
    for cond in &prob.x_conds {
        pts.extend(x_constraint_roots(cond)?);
    }
    for sample in build_abs_sample_points(&abs_zeros)? {
        collect_cell_intersections(prob, &sample, &mut pts)?;
    }
    clip_breakpoints(
        interval_roots::sorted_critical(pts)?,
        &prob.x_min,
        &prob.x_max,
    )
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
