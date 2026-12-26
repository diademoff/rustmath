//! Shared exact evaluation, root-finding, comparison, and domain helpers for `opt_v43`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{BaseSet, Domain, Expr, PeriodicFamily, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::{
    constant_expr_surd, domain_check_const, domain_check_substitute, trig_v43_interval_verify,
};

use super::super::alg_eq::real_roots;
use super::super::eval_point::eval_closed_real;
use super::super::eval_where_v43::collect_intrinsic_domain;
use super::super::poly_extract::rat_expr;
use super::parse::{OptBounds, OptKind};

/// Solved 1-variable optimization result (value + achieving points or periodic families).
#[derive(Clone, Debug)]
pub(super) struct UnivarSolve {
    pub(super) val: Expr,
    pub(super) pts: Vec<Expr>,
    pub(super) periodic: Option<Vec<PeriodicFamily>>,
}

/// Collects all intrinsic real-domain constraints required by `expr`.
pub(super) fn collect_opt_domain(expr: &Expr, domain: &mut Domain) {
    collect_intrinsic_domain(expr, domain);
}

/// Simplifies a closed real expression to clean canonical exact form.
pub(super) fn eval_clean(expr: &Expr) -> Expr {
    let step1 = trig_v43_interval_verify::simplify_const(expr, 0);
    let step2 = eval_closed_real(&step1, 0).unwrap_or(step1);
    canon(&step2).unwrap_or(step2)
}

/// Evaluates `obj` at `var = pt` and simplifies, returning `None` if undefined on `R`.
pub(super) fn eval_at(obj: &Expr, var: &SymbolId, pt: &Expr) -> Option<Expr> {
    let raw = domain_check_substitute(obj, var, pt);
    let val = eval_clean(&raw);
    if !val.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(&val, BaseSet::Real).is_err()
    {
        return None;
    }
    Some(val)
}

/// Exact rational conversion of a constant expression.
pub(super) fn const_rat(expr: &Expr) -> Option<Rat> {
    let s = constant_expr_surd(expr)?;
    s.b().is_zero().then(|| s.a().clone())
}

/// Canonical `Expr` for a `Rat`.
pub(super) fn rat_to_expr(r: &Rat) -> Expr {
    rat_expr(r)
}

/// Checks whether closed constant `pt` lies inside `bounds`.
pub(super) fn point_in_bounds(pt: &Expr, bounds: &OptBounds) -> bool {
    if !pt.free_symbols().is_empty()
        || domain_check_const::reject_unsatisfiable_const(pt, BaseSet::Real).is_err()
    {
        return false;
    }
    if let Some((lo, closed)) = &bounds.lo {
        let Some(ord) = trig_v43_interval_verify::cmp_const_real(pt, lo) else {
            return false;
        };
        if ord == Ordering::Less || (ord == Ordering::Equal && !closed) {
            return false;
        }
    }
    if let Some((hi, closed)) = &bounds.hi {
        let Some(ord) = trig_v43_interval_verify::cmp_const_real(pt, hi) else {
            return false;
        };
        if ord == Ordering::Greater || (ord == Ordering::Equal && !closed) {
            return false;
        }
    }
    true
}

/// Extracts exact rational bounds `(lo, hi)` from `OptBounds`.
pub(super) fn rational_bounds(bounds: &OptBounds) -> Option<(Option<Rat>, Option<Rat>)> {
    let lo = match &bounds.lo {
        Some((e, _)) => Some(const_rat(e)?),
        None => None,
    };
    let hi = match &bounds.hi {
        Some((e, _)) => Some(const_rat(e)?),
        None => None,
    };
    if let (Some(a), Some(b)) = (&lo, &hi)
        && a >= b
    {
        return None;
    }
    Some((lo, hi))
}

/// Extracts all real roots of `poly` lying inside `bounds`.
pub(super) fn poly_roots_in_bounds(poly: &UniPoly, bounds: &OptBounds) -> Option<Vec<Expr>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let extracted = real_roots(poly).ok()?;
    if extracted.unresolved_real {
        return None;
    }
    let mut out = Vec::new();
    for (r, _) in extracted.roots {
        let clean = eval_clean(&r);
        if point_in_bounds(&clean, bounds) && !contains_const(&out, &clean) {
            out.push(clean);
        }
    }
    Some(out)
}

/// Extracts all rational roots of `poly` strictly inside `(lo, hi)`.
pub(super) fn rational_roots_open(
    poly: &UniPoly,
    lo: Option<&Rat>,
    hi: Option<&Rat>,
) -> Option<Vec<Rat>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let extracted = real_roots(poly).ok()?;
    if extracted.unresolved_real {
        return None;
    }
    let mut pts = Vec::new();
    for (r, _) in extracted.roots {
        let rat = const_rat(&r)?;
        if lo.is_none_or(|a| &rat > a) && hi.is_none_or(|b| &rat < b) {
            pts.push(rat);
        }
    }
    pts.sort();
    pts.dedup();
    Some(pts)
}

/// Checks if `list` already contains a constant equal to `val`.
pub(super) fn contains_const(list: &[Expr], val: &Expr) -> bool {
    list.iter()
        .any(|p| trig_v43_interval_verify::const_eq(p, val))
}

/// Evaluates `obj` at every candidate point and selects all global minimizers or maximizers.
pub(super) fn best_of_candidates(
    obj: &Expr,
    var: &SymbolId,
    kind: OptKind,
    bounds: &OptBounds,
    candidates: &[Expr],
) -> Option<UnivarSolve> {
    let mut best_val: Option<Expr> = None;
    let mut best_pts: Vec<Expr> = Vec::new();
    for pt in candidates {
        if !point_in_bounds(pt, bounds) {
            continue;
        }
        let Some(fv) = eval_at(obj, var, pt) else {
            continue;
        };
        let pt_clean = eval_clean(pt);
        match &best_val {
            None => {
                best_val = Some(fv);
                best_pts = vec![pt_clean];
            }
            Some(cur) => {
                let ord = trig_v43_interval_verify::cmp_const_real(&fv, cur)?;
                let better = if kind.is_min() {
                    ord == Ordering::Less
                } else {
                    ord == Ordering::Greater
                };
                if better {
                    best_val = Some(fv);
                    best_pts = vec![pt_clean];
                } else if ord == Ordering::Equal && !contains_const(&best_pts, &pt_clean) {
                    best_pts.push(pt_clean);
                }
            }
        }
    }
    Some(UnivarSolve {
        val: best_val?,
        pts: best_pts,
        periodic: None,
    })
}

/// Pushes closed endpoints of `bounds` into `out`.
pub(super) fn push_closed_endpoints(bounds: &OptBounds, out: &mut Vec<Expr>) {
    if let Some((e, true)) = &bounds.lo {
        out.push(eval_clean(e));
    }
    if let Some((e, true)) = &bounds.hi {
        out.push(eval_clean(e));
    }
}

/// Evaluates a `UniPoly` at a rational point.
pub(super) fn eval_poly_rat(p: &UniPoly, r: &Rat) -> Option<Rat> {
    p.eval_rat(r).ok()
}

/// Solves a quadratic `a*u^2 + b*u + c = 0` over `QuadSurd` and filters roots into `[-1, 1]`.
pub(super) fn surd_poly_roots_in_unit(coeffs: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let (lo, hi) = (
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    );
    let in_unit = |r: &QuadSurd| {
        r.cmp_real(&lo).ok() != Some(Ordering::Less)
            && r.cmp_real(&hi).ok() != Some(Ordering::Greater)
    };
    if coeffs.iter().all(|c| c.b().is_zero()) {
        let poly = UniPoly::from_coeffs(coeffs.iter().map(|c| c.a().clone()).collect()).ok()?;
        let extracted = real_roots(&poly).ok()?;
        if extracted.unresolved_real {
            return None;
        }
        let mut out = Vec::new();
        for (r, _) in extracted.roots {
            let s = constant_expr_surd(&r)?;
            if in_unit(&s) {
                out.push(s);
            }
        }
        return Some(out);
    }
    match coeffs.len() {
        1 => coeffs[0].is_zero().then_some(Vec::new()),
        2 => {
            let r = QuadSurd::from_rat(&Rat::zero())
                .checked_sub(&coeffs[0])
                .ok()?
                .checked_div(&coeffs[1])
                .ok()?;
            Some(if in_unit(&r) { vec![r] } else { Vec::new() })
        }
        3 => quad_surd_unit_roots(&coeffs[2], &coeffs[1], &coeffs[0], in_unit),
        _ => None,
    }
}

fn quad_surd_unit_roots(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    in_unit: impl Fn(&QuadSurd) -> bool,
) -> Option<Vec<QuadSurd>> {
    let four = QuadSurd::from_rat(&Rat::from_i64(4));
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(&four.checked_mul(a).ok()?.checked_mul(c).ok()?)
        .ok()?;
    let sign = disc.sign_real().ok()?;
    if sign == Ordering::Less {
        return Some(Vec::new());
    }
    let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
    let nb = QuadSurd::from_rat(&Rat::zero()).checked_sub(b).ok()?;
    if sign == Ordering::Equal {
        let r = nb.checked_div(&two_a).ok()?;
        return Some(if in_unit(&r) { vec![r] } else { Vec::new() });
    }
    if !disc.b().is_zero() {
        return None;
    }
    let sqrt_d = QuadSurd::from_sqrt_rat(disc.a()).ok()?;
    let r1 = nb.checked_add(&sqrt_d).ok()?.checked_div(&two_a).ok()?;
    let r2 = nb.checked_sub(&sqrt_d).ok()?.checked_div(&two_a).ok()?;
    Some([r1, r2].into_iter().filter(in_unit).collect())
}

pub(super) fn poly_quad_coeff(p: &MultiPoly, v: &SymbolId) -> Option<Rat> {
    let mut m = BTreeMap::new();
    m.insert(v.clone(), 2);
    p.terms().get(&m).cloned()
}

pub(super) fn poly_lin_coeff(p: &MultiPoly, v: &SymbolId) -> Rat {
    let mut m = BTreeMap::new();
    m.insert(v.clone(), 1);
    p.terms().get(&m).cloned().unwrap_or_else(Rat::zero)
}

pub(super) fn poly_cross_coeff(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Rat {
    let mut m = BTreeMap::new();
    m.insert(x.clone(), 1);
    m.insert(y.clone(), 1);
    p.terms().get(&m).cloned().unwrap_or_else(Rat::zero)
}

pub(super) fn poly_const(p: &MultiPoly) -> Rat {
    p.terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero)
}
