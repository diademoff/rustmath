//! 2-var polynomial, biquadratic, and homogeneous pair solvers for log/exp lifts (LE1b).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::alg_eq::real_roots;
use super::common::{
    Tuple, clean, const_rat, exact_cmp, poly_coeff_1, poly_const, rat_expr, sqrt_expr, sub_one,
};

pub(super) fn solve_2var_poly_pair(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    if let Some(ts) = solve_2var_linear_elim(p1, p2, vx, vy)? {
        return Ok(Some(ts));
    }
    if let Some(ts) = solve_2var_biquad(p1, p2, vx, vy)? {
        return Ok(Some(ts));
    }
    solve_2var_homog_deg(p1, p2, vx, vy)
}

pub(super) fn solve_2var_linear_elim(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    for (lin, other) in [(p1, p2), (p2, p1)] {
        if !lin.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            continue;
        }
        for (elim, keep) in [(vx, vy), (vy, vx)] {
            let ce = poly_coeff_1(lin, elim, 1);
            if ce.is_zero() {
                continue;
            }
            let ck = poly_coeff_1(lin, keep, 1);
            let c0 = poly_const(lin);
            let Ok(inv) = ce.neg_val().checked_recip() else {
                continue;
            };
            let repl = MultiPoly::var(keep.clone())
                .checked_scale(&ck.checked_mul(&inv).unwrap_or_else(|_| Rat::zero()))?
                .checked_add(&MultiPoly::constant(
                    c0.checked_mul(&inv).unwrap_or_else(|_| Rat::zero()),
                ))?;
            let sub = other.substitute_var(elim, &repl)?;
            if sub.is_zero() {
                return Ok(None);
            }
            let Some(uni) = UniPoly::from_expr(&sub.to_expr(), keep)? else {
                continue;
            };
            let ext = real_roots(&uni)?;
            if ext.unresolved_real {
                return Ok(None);
            }
            let repl_e = repl.to_expr();
            let mut out = Vec::new();
            for (kv, _) in ext.roots {
                let ev = clean(&sub_one(&repl_e, keep, &kv));
                out.push(BTreeMap::from([
                    (keep.clone(), clean(&kv)),
                    (elim.clone(), ev),
                ]));
            }
            return Ok(Some(out));
        }
    }
    Ok(None)
}

fn solve_2var_biquad(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let even_only = |p: &MultiPoly| p.terms().keys().all(|m| m.values().all(|&e| e % 2 == 0));
    if !even_only(p1) || !even_only(p2) {
        return Ok(None);
    }
    let (u, v) = (SymbolId::new("__u_sq"), SymbolId::new("__v_sq"));
    let halve = |p: &MultiPoly| -> Result<MultiPoly, Unsupported> {
        let mut terms = BTreeMap::new();
        for (m, c) in p.terms() {
            let mut nm = BTreeMap::new();
            for (s, &e) in m {
                let ns = if s == vx { u.clone() } else { v.clone() };
                nm.insert(ns, e / 2);
            }
            terms.insert(nm, c.clone());
        }
        MultiPoly::from_terms(terms)
    };
    let (q1, q2) = (halve(p1)?, halve(p2)?);
    let Some(uv_ts) = solve_2var_linear_elim(&q1, &q2, &u, &v)? else {
        return Ok(None);
    };
    let mut out = Vec::new();
    for t in uv_ts {
        let (Some(uv), Some(vv)) = (t.get(&u), t.get(&v)) else {
            continue;
        };
        let (Some(xs), Some(ys)) = (sqrt_branches(uv), sqrt_branches(vv)) else {
            continue;
        };
        for x in &xs {
            for y in &ys {
                out.push(BTreeMap::from([
                    (vx.clone(), x.clone()),
                    (vy.clone(), y.clone()),
                ]));
            }
        }
    }
    Ok(Some(out))
}

fn sqrt_branches(val: &Expr) -> Option<Vec<Expr>> {
    match exact_cmp(val, &Expr::int(0))? {
        Ordering::Less => Some(Vec::new()),
        Ordering::Equal => Some(vec![Expr::int(0)]),
        Ordering::Greater => {
            let s = clean(&sqrt_expr(val.clone()));
            Some(vec![clean(&Expr::mul(vec![Expr::int(-1), s.clone()])), s])
        }
    }
}

fn solve_2var_homog_deg(
    p1: &MultiPoly,
    p2: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
) -> Result<Option<Vec<Tuple>>, Unsupported> {
    let (Some((d1, k1)), Some((d2, k2))) = (homog_deg_const(p1), homog_deg_const(p2)) else {
        return Ok(None);
    };
    if d1 != d2 || !(2..=4).contains(&d1) || k1.is_zero() || k2.is_zero() {
        return Ok(None);
    }
    let h1 = p1.checked_add(&MultiPoly::constant(k1.clone()))?;
    let h2 = p2.checked_add(&MultiPoly::constant(k2.clone()))?;
    let elim = h1
        .checked_scale(&k2)?
        .checked_sub(&h2.checked_scale(&k1)?)?;
    let dehom = elim.substitute_var(vy, &MultiPoly::one())?;
    let Some(t_poly) = UniPoly::from_expr(&dehom.to_expr(), vx)? else {
        return Ok(None);
    };
    if t_poly.is_zero() {
        return Ok(None);
    }
    let ext = real_roots(&t_poly)?;
    if ext.unresolved_real {
        return Ok(None);
    }
    let h1_te = h1.substitute_var(vy, &MultiPoly::one())?.to_expr();
    Ok(Some(lift_homog_t_roots(vx, vy, d1, &k1, &h1_te, ext.roots)))
}

fn homog_deg_const(p: &MultiPoly) -> Option<(u32, Rat)> {
    let c = poly_const(p);
    let mut deg: Option<u32> = None;
    for m in p.terms().keys() {
        let d: u32 = m.values().sum();
        if d == 0 {
            continue;
        }
        if deg.is_some_and(|prev| prev != d) {
            return None;
        }
        deg = Some(d);
    }
    Some((deg?, c.neg_val()))
}

fn lift_homog_t_roots(
    vx: &SymbolId,
    vy: &SymbolId,
    deg: u32,
    k1: &Rat,
    h1_te: &Expr,
    roots: Vec<(Expr, u8)>,
) -> Vec<Tuple> {
    let mut out = Vec::new();
    for (t_rt, _) in roots {
        let Some(t_rat) = const_rat(&t_rt) else {
            continue;
        };
        let Some(den_r) = const_rat(&clean(&sub_one(h1_te, vx, &rat_expr(&t_rat)))) else {
            continue;
        };
        let Ok(yd) = k1.checked_div(&den_r) else {
            continue;
        };
        for y in nth_root_branches(&yd, deg) {
            let x = clean(&Expr::mul(vec![rat_expr(&t_rat), y.clone()]));
            out.push(BTreeMap::from([(vx.clone(), x), (vy.clone(), y)]));
        }
    }
    out
}

fn nth_root_branches(val: &Rat, deg: u32) -> Vec<Expr> {
    if deg == 2 {
        return sqrt_branches(&rat_expr(val)).unwrap_or_default();
    }
    if deg == 3 {
        if val.is_zero() {
            return vec![Expr::int(0)];
        }
        if val.is_one() {
            return vec![Expr::int(1)];
        }
        if *val == Rat::from_i64(-1) {
            return vec![Expr::int(-1)];
        }
        return vec![clean(&Expr::root(Expr::int(3), rat_expr(val)))];
    }
    Vec::new()
}
