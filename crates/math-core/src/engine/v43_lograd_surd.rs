//! Quadratic-surd denesting, shifted-biquadratic quartic roots, `Q(sqrt(d))`
//! quadratics, and symbolic Vieta-factored quadratics for `v43_lograd`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::poly_extract::rat_expr;
use super::dom::{CritPt, crit_from_expr, crit_from_surd, eval_const_f64, sort_dedup_crits};
use super::poly::{flatten_add, flatten_mul, mul_expr, neg_expr, poly_all_real_crits, sum_expr};

/// Solves `a*(x + s)^4 + p*(x + s)^2 + q = 0` including nested-radical roots.
pub(super) fn shifted_biquad_roots(poly: &UniPoly) -> Option<Vec<CritPt>> {
    let (a, s, p, q) = shifted_biquad_params(poly)?;
    let disc = p
        .checked_mul(&p)
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&a)
                .ok()?
                .checked_mul(&q)
                .ok()?,
        )
        .ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let two_a = QuadSurd::from_rat(&Rat::from_i64(2).checked_mul(&a).ok()?);
    let neg_p = QuadSurd::from_rat(&p.neg_val());
    let t_vals = if disc.is_zero() {
        vec![neg_p.checked_div(&two_a).ok()?]
    } else {
        vec![
            neg_p.checked_add(&sd).ok()?.checked_div(&two_a).ok()?,
            neg_p.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?,
        ]
    };
    let shift = rat_expr(&s.neg_val());
    let mut out = Vec::new();
    for t in t_vals {
        match t.sign_real().ok()? {
            Ordering::Less => {}
            Ordering::Equal => out.push(crit_from_expr(shift.clone())?),
            Ordering::Greater => {
                let rad = sqrt_surd_expr(&t)?;
                let (pos, neg) = if s.is_zero() {
                    (rad.clone(), neg_expr(rad))
                } else {
                    (
                        Expr::add(vec![shift.clone(), rad.clone()]),
                        Expr::add(vec![shift.clone(), neg_expr(rad)]),
                    )
                };
                out.push(crit_from_expr(pos)?);
                out.push(crit_from_expr(neg)?);
            }
        }
    }
    Some(out)
}

fn shifted_biquad_params(poly: &UniPoly) -> Option<(Rat, Rat, Rat, Rat)> {
    if poly.degree() != Some(4) {
        return None;
    }
    let (a, b, c, d, e) = (
        poly.coeff(4),
        poly.coeff(3),
        poly.coeff(2),
        poly.coeff(1),
        poly.coeff(0),
    );
    if a.is_zero() || !is_shifted_biquad_sym(&a, &b, &c, &d)? {
        return None;
    }
    let s = b
        .checked_div(&Rat::from_i64(4).checked_mul(&a).ok()?)
        .ok()?;
    let s2 = s.checked_mul(&s).ok()?;
    let six_as2 = Rat::from_i64(6)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&s2)
        .ok()?;
    let p = c.checked_sub(&six_as2).ok()?;
    let three_as4 = Rat::from_i64(3)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&s2)
        .ok()?
        .checked_mul(&s2)
        .ok()?;
    let q = e
        .checked_sub(&d.checked_mul(&s).ok()?)
        .ok()?
        .checked_add(&c.checked_mul(&s2).ok()?)
        .ok()?
        .checked_sub(&three_as4)
        .ok()?;
    Some((a, s, p, q))
}

fn is_shifted_biquad_sym(a: &Rat, b: &Rat, c: &Rat, d: &Rat) -> Option<bool> {
    let b3 = b.checked_pow(3).ok()?;
    let t2 = Rat::from_i64(4)
        .checked_mul(a)
        .ok()?
        .checked_mul(b)
        .ok()?
        .checked_mul(c)
        .ok()?;
    let t3 = Rat::from_i64(8)
        .checked_mul(a)
        .ok()?
        .checked_mul(a)
        .ok()?
        .checked_mul(d)
        .ok()?;
    Some(b3.checked_sub(&t2).ok()?.checked_add(&t3).ok()?.is_zero())
}

/// Computes `sqrt(t)` as a simplified `QuadSurd` if denestable, else `sqrt(t.to_expr())`.
fn sqrt_surd_expr(t: &QuadSurd) -> Option<Expr> {
    if t.sign_real().ok()? == Ordering::Less {
        return None;
    }
    if t.b().is_zero() {
        return Some(QuadSurd::from_sqrt_rat(t.a()).ok()?.to_expr());
    }
    if let Some(denested) = denest_quad_surd(t) {
        return Some(denested.to_expr());
    }
    Some(Expr::func(FuncKind::Sqrt, vec![canon(&t.to_expr()).ok()?]))
}

pub(super) fn denest_quad_surd(v: &QuadSurd) -> Option<QuadSurd> {
    if v.b().is_zero() {
        return (!v.a().is_negative())
            .then(|| QuadSurd::from_sqrt_rat(v.a()).ok())
            .flatten();
    }
    let (a, b) = (v.a(), v.b());
    let d_rat = Rat::from_int(v.d().clone());
    let norm = a
        .checked_mul(a)
        .ok()?
        .checked_sub(&b.checked_mul(b).ok()?.checked_mul(&d_rat).ok()?)
        .ok()?;
    let nr = norm.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    for first in [
        a.checked_add(&nr).ok()?.checked_div(&two).ok()?,
        a.checked_sub(&nr).ok()?.checked_div(&two).ok()?,
    ] {
        let Some(fr) = first.checked_exact_sqrt().ok().flatten() else {
            continue;
        };
        if fr.is_zero() {
            continue;
        }
        let sec = b.checked_div(&two.checked_mul(&fr).ok()?).ok()?;
        let Ok(cand) = QuadSurd::new(fr, sec, v.d().clone()) else {
            continue;
        };
        let pos = if cand.sign_real().ok()? == Ordering::Less {
            cand.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                .ok()?
        } else {
            cand
        };
        if pos.checked_pow(2).ok().as_ref() == Some(v) {
            return Some(pos);
        }
    }
    None
}

/// Solves `a*x^2 + b*x + c = 0` over `Q(sqrt(d))`.
fn surd_quad_roots(a: &QuadSurd, b: &QuadSurd, c: &QuadSurd) -> Option<Vec<CritPt>> {
    if a.is_zero() {
        if b.is_zero() {
            return Some(Vec::new());
        }
        let r = c
            .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()?
            .checked_div(b)
            .ok()?;
        return Some(vec![crit_from_surd(r)?]);
    }
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let neg_b = b
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?;
    let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    match disc.sign_real().ok()? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => Some(vec![crit_from_surd(neg_b.checked_div(&two_a).ok()?)?]),
        Ordering::Greater => {
            if let Some(sd) = denest_quad_surd(&disc) {
                let r1 = neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?;
                let r2 = neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?;
                return sort_dedup_crits(vec![crit_from_surd(r1)?, crit_from_surd(r2)?]);
            }
            let sd_e = sqrt_surd_expr(&disc)?;
            let inv = QuadSurd::from_rat(&Rat::one()).checked_div(&two_a).ok()?;
            let e1 = Expr::mul(vec![
                inv.to_expr(),
                Expr::add(vec![neg_b.to_expr(), neg_expr(sd_e.clone())]),
            ]);
            let e2 = Expr::mul(vec![inv.to_expr(), Expr::add(vec![neg_b.to_expr(), sd_e])]);
            sort_dedup_crits(vec![crit_from_expr(e1)?, crit_from_expr(e2)?])
        }
    }
}

/// Extracts roots of a degree 1-2 polynomial with `QuadSurd`, Vieta-factored,
/// or general symbolic constant coefficients (e.g. `x^2 - log_2(c) = 0`).
pub(super) fn surd_or_vieta_roots(expr: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let exp = canon_expand(expr).ok()?;
    if let Ok(Some(p)) = UniPoly::from_expr(&exp, var) {
        return poly_all_real_crits(&p);
    }
    if let Some((a, b, c)) = extract_surd_quad(&exp, var) {
        return surd_quad_roots(&a, &b, &c);
    }
    const_coeff_poly_roots(&exp, var)
}

fn extract_surd_quad(expr: &Expr, var: &SymbolId) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let zero = QuadSurd::from_rat(&Rat::zero());
    let (mut c0, mut c1, mut c2) = (zero.clone(), zero.clone(), zero);
    for t in terms {
        let (deg, coef) = surd_monomial(t, var)?;
        match deg {
            0 => c0 = c0.checked_add(&coef).ok()?,
            1 => c1 = c1.checked_add(&coef).ok()?,
            2 => c2 = c2.checked_add(&coef).ok()?,
            _ => return None,
        }
    }
    (!c2.is_zero() || !c1.is_zero()).then_some((c2, c1, c0))
}

fn surd_monomial(expr: &Expr, var: &SymbolId) -> Option<(u32, QuadSurd)> {
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut deg, mut coef) = (0u32, QuadSurd::from_rat(&Rat::one()));
    for f in fs {
        if matches!(f, Expr::Symbol(s) if s == var) {
            deg = deg.checked_add(1)?;
        } else if let Expr::Pow(b, e) = f
            && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
            && let Some(k) = as_rat(e).and_then(|r| r.is_integer().then(|| r.numer().to_i64())?)
            && (0..=2).contains(&k)
        {
            deg = deg.checked_add(k as u32)?;
        } else if f.free_symbols().is_empty() {
            coef = coef.checked_mul(&QuadSurd::try_from_expr(f).ok()??).ok()?;
        } else {
            return None;
        }
    }
    (deg <= 2).then_some((deg, coef))
}

fn const_coeff_poly_roots(expr: &Expr, var: &SymbolId) -> Option<Vec<CritPt>> {
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    let (mut c0s, mut c1s, mut c2s) = (Vec::new(), Vec::new(), Vec::new());
    for t in terms {
        let (deg, coeff) = const_coeff_monomial(t, var)?;
        match deg {
            0 => c0s.push(coeff),
            1 => c1s.push(coeff),
            2 => c2s.push(coeff),
            _ => return None,
        }
    }
    let a = canon(&sum_expr(c2s)).ok()?;
    let b = canon(&sum_expr(c1s.clone())).ok()?;
    let c = canon(&sum_expr(c0s)).ok()?;
    let av = eval_const_f64(&a)?;
    if av.abs() <= 1e-12 {
        let bv = eval_const_f64(&b)?;
        if bv.abs() <= 1e-12 {
            return None;
        }
        let root = Expr::mul(vec![neg_expr(c), Expr::pow(b, Expr::int(-1))]);
        return Some(vec![crit_from_expr(root)?]);
    }
    if let Some(vieta) = try_vieta_split(&a, &c1s, &c) {
        return Some(vieta);
    }
    general_const_quad_roots(&a, &b, &c)
}

fn try_vieta_split(a: &Expr, c1s: &[Expr], c: &Expr) -> Option<Vec<CritPt>> {
    let inv_a = Expr::pow(a.clone(), Expr::int(-1));
    let mut neg_b_parts = Vec::new();
    for term in c1s {
        let expanded =
            canon_expand(&Expr::mul(vec![Expr::int(-1), inv_a.clone(), term.clone()])).ok()?;
        let mut flat = Vec::new();
        flatten_add(&expanded, &mut flat);
        for p in flat {
            neg_b_parts.push(p.clone());
        }
    }
    if neg_b_parts.len() != 2 {
        return None;
    }
    let c_norm = canon(&Expr::mul(vec![inv_a, c.clone()])).ok()?;
    let c_val = eval_const_f64(&c_norm)?;
    let (r1, r2) = (neg_b_parts[0].clone(), neg_b_parts[1].clone());
    let prod = canon(&Expr::mul(vec![r1.clone(), r2.clone()])).ok()?;
    let ok = crate::verify::trans_const_eq_holds(&prod, &c_norm)
        || eval_const_f64(&prod)
            .is_some_and(|pv| (pv - c_val).abs() <= 1e-11 * (1.0 + c_val.abs()));
    ok.then(|| sort_dedup_crits(vec![crit_from_expr(r1)?, crit_from_expr(r2)?]))
        .flatten()
}

fn general_const_quad_roots(a: &Expr, b: &Expr, c: &Expr) -> Option<Vec<CritPt>> {
    let disc = canon(&Expr::add(vec![
        Expr::pow(b.clone(), Expr::int(2)),
        Expr::mul(vec![Expr::int(-4), a.clone(), c.clone()]),
    ]))
    .ok()?;
    let dv = eval_const_f64(&disc)?;
    let two_a = canon(&Expr::mul(vec![Expr::int(2), a.clone()])).ok()?;
    let inv = Expr::pow(two_a, Expr::int(-1));
    if dv < -1e-11 {
        return Some(Vec::new());
    }
    if dv.abs() <= 1e-11 {
        return Some(vec![crit_from_expr(Expr::mul(vec![
            neg_expr(b.clone()),
            inv,
        ]))?]);
    }
    let sd = Expr::func(FuncKind::Sqrt, vec![disc]);
    let r1 = Expr::mul(vec![
        inv.clone(),
        Expr::add(vec![neg_expr(b.clone()), neg_expr(sd.clone())]),
    ]);
    let r2 = Expr::mul(vec![inv, Expr::add(vec![neg_expr(b.clone()), sd])]);
    sort_dedup_crits(vec![crit_from_expr(r1)?, crit_from_expr(r2)?])
}

fn const_coeff_monomial(expr: &Expr, var: &SymbolId) -> Option<(u32, Expr)> {
    if !expr.free_symbols().contains(var) {
        return Some((0, expr.clone()));
    }
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut deg, mut rest) = (0u32, Vec::new());
    for f in fs {
        if matches!(f, Expr::Symbol(s) if s == var) {
            deg = deg.checked_add(1)?;
        } else if let Expr::Pow(b, e) = f
            && matches!(b.as_ref(), Expr::Symbol(s) if s == var)
            && let Some(k) = as_rat(e).and_then(|r| r.is_integer().then(|| r.numer().to_i64())?)
            && (0..=2).contains(&k)
        {
            deg = deg.checked_add(k as u32)?;
        } else if !f.free_symbols().contains(var) {
            rest.push(f.clone());
        } else {
            return None;
        }
    }
    (deg <= 2).then(|| (deg, mul_expr(rest)))
}
