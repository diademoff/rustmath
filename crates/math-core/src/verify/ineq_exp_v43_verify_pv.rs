//! Independent TCB prime-vector rational-fraction evaluator for mixed-base
//! exponential inequalities (e.g. `3^{x-1}/(2^x - 1) < 0` or `4^{x-2}/(4^x - 3^x) > ...`).
//! Zero `engine`, `canon::canon`, or `poly::factor` imports.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_eval::{
    add_scaled_vec, const_base_primes, eval_const_exp_rat, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::ineq_exp_subst_parse::{PrimeVec, norm_unit_gt_one};

type PvPoly = BTreeMap<PrimeVec, Rat>;
type PvFrac = (PvPoly, PvPoly);

fn pv_one() -> PvPoly {
    let mut m = BTreeMap::new();
    m.insert(BTreeMap::new(), Rat::one());
    m
}

fn pv_const(c: Rat) -> PvPoly {
    let mut m = BTreeMap::new();
    if !c.is_zero() {
        m.insert(BTreeMap::new(), c);
    }
    m
}

fn pv_add(a: &PvPoly, b: &PvPoly, s: i64) -> Option<PvPoly> {
    let mut out = a.clone();
    let sr = Rat::from_i64(s);
    for (k, v) in b {
        let sv = v.checked_mul(&sr).ok()?;
        let cur = out.entry(k.clone()).or_insert_with(Rat::zero);
        *cur = cur.checked_add(&sv).ok()?;
    }
    out.retain(|_, v| !v.is_zero());
    (out.len() <= 24).then_some(out)
}

fn pv_mul(a: &PvPoly, b: &PvPoly) -> Option<PvPoly> {
    let mut out: PvPoly = BTreeMap::new();
    for (k1, v1) in a {
        for (k2, v2) in b {
            let mut k = k1.clone();
            add_scaled_vec(&mut k, k2, &Rat::one())?;
            let prod = v1.checked_mul(v2).ok()?;
            let cur = out.entry(k).or_insert_with(Rat::zero);
            *cur = cur.checked_add(&prod).ok()?;
        }
    }
    out.retain(|_, v| !v.is_zero());
    (out.len() <= 32).then_some(out)
}

fn pv_pow(p: &PvPoly, k: u32) -> Option<PvPoly> {
    let mut acc = pv_one();
    for _ in 0..k {
        acc = pv_mul(&acc, p)?;
    }
    Some(acc)
}

fn pv_frac_add(a: &PvFrac, b: &PvFrac, s: i64) -> Option<PvFrac> {
    if a.1 == b.1 {
        return Some((pv_add(&a.0, &b.0, s)?, a.1.clone()));
    }
    let n1 = pv_mul(&a.0, &b.1)?;
    let n2 = pv_mul(&b.0, &a.1)?;
    Some((pv_add(&n1, &n2, s)?, pv_mul(&a.1, &b.1)?))
}

fn parse_affine_pow_pv(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    delta: &Rat,
) -> Option<(Rat, PrimeVec)> {
    let bp = const_base_primes(base)?;
    if bp.is_empty() {
        return None;
    }
    let ep = UniPoly::from_expr(exp, var).ok()??;
    if ep.degree() != Some(1) {
        return None;
    }
    let (a, b) = (ep.coeff(1), ep.coeff(0));
    let shift = b.checked_add(&a.checked_mul(delta).ok()?).ok()?;
    let c = if shift.is_zero() {
        Rat::one()
    } else {
        vec_to_const_rat(&scale_vec(&bp, &shift)?)?
    };
    let mut v = BTreeMap::new();
    add_scaled_vec(&mut v, &bp, &a)?;
    Some((c, v))
}

fn eval_pv_frac(
    expr: &Expr,
    var: &SymbolId,
    delta: &Rat,
    poles: &mut Vec<PvPoly>,
    neq: &mut Vec<Expr>,
) -> Option<PvFrac> {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return Some((pv_const(r), pv_one()));
    }
    match expr {
        Expr::Add(xs) => xs.iter().try_fold((BTreeMap::new(), pv_one()), |a, x| {
            pv_frac_add(&a, &eval_pv_frac(x, var, delta, poles, neq)?, 1)
        }),
        Expr::Mul(xs) => xs.iter().try_fold((pv_one(), pv_one()), |a, x| {
            let f = eval_pv_frac(x, var, delta, poles, neq)?;
            Some((pv_mul(&a.0, &f.0)?, pv_mul(&a.1, &f.1)?))
        }),
        Expr::Pow(b, e) if b.free_symbols().is_empty() && e.free_symbols().contains(var) => {
            let (c, v) = parse_affine_pow_pv(b, e, var, delta)?;
            let mut m = BTreeMap::new();
            m.insert(v, c);
            Some((m, pv_one()))
        }
        Expr::Pow(b, e) => {
            let k = eval_const_exp_rat(e, 0)
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64())
                .filter(|k| (1..=4).contains(&k.unsigned_abs()))?;
            let (bn, bd) = eval_pv_frac(b, var, delta, poles, neq)?;
            let mag = k.unsigned_abs() as u32;
            if k > 0 {
                return Some((pv_pow(&bn, mag)?, pv_pow(&bd, mag)?));
            }
            if bn.is_empty() {
                return None;
            }
            poles.push(bn.clone());
            if !neq.contains(b.as_ref()) {
                neq.push(b.as_ref().clone());
            }
            Some((pv_pow(&bd, mag)?, pv_pow(&bn, mag)?))
        }
        _ => None,
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    (a, b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a, b);
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

fn pv_diff(a: &PrimeVec, b: &PrimeVec) -> Option<PrimeVec> {
    let mut out = a.clone();
    add_scaled_vec(&mut out, b, &Rat::from_i64(-1))?;
    Some(out)
}

pub(super) type PvRatResult = (PrimeVec, UniPoly, UniPoly, Vec<UniPoly>, Vec<Expr>);

fn pv_poly_to_uni(p: &PvPoly, unit: &PrimeVec) -> Option<UniPoly> {
    let Some(origin) = p.keys().next() else {
        return Some(UniPoly::zero());
    };
    let (mut lo, mut hi, mut es) = (0i64, 0i64, Vec::with_capacity(p.len()));
    for (k, c) in p {
        let df = pv_diff(k, origin)?;
        let d = if df.is_empty() {
            0
        } else {
            vec_ratio(&df, unit)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())?
        };
        (lo, hi) = (lo.min(d), hi.max(d));
        es.push((d, c.clone()));
    }
    let span = usize::try_from(hi - lo).ok().filter(|&s| s <= 6)?;
    let mut cs = vec![Rat::zero(); span + 1];
    for (d, c) in es {
        let i = usize::try_from(d - lo).ok()?;
        cs[i] = cs[i].checked_add(&c).ok()?;
    }
    UniPoly::from_coeffs(cs).ok()
}

/// Evaluates `left - right` in the prime-vector ring and collapses all exponent
/// differences within each polynomial factor to a single common unit base `> 1`.
pub(super) fn extract_pv_rat(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    delta: &Rat,
) -> Option<PvRatResult> {
    let (mut pv_poles, mut neq) = (Vec::new(), Vec::new());
    let lf = eval_pv_frac(left, var, delta, &mut pv_poles, &mut neq)?;
    let rf = eval_pv_frac(right, var, delta, &mut pv_poles, &mut neq)?;
    let (np, dp) = pv_frac_add(&lf, &rf, -1)?;
    let mut diffs = Vec::new();
    for p in [&np, &dp].into_iter().chain(&pv_poles) {
        if let Some(origin) = p.keys().next() {
            for k in p.keys().skip(1) {
                let d = pv_diff(k, origin)?;
                if !d.is_empty() {
                    diffs.push(d);
                }
            }
        }
    }
    let base = norm_unit_gt_one(diffs.first()?)?;
    let (mut rs, mut lcm, mut g) = (Vec::with_capacity(diffs.len()), 1i64, 0i64);
    for d in &diffs {
        let r = vec_ratio(d, &base)?;
        lcm = lcm_i64(lcm, r.denom().to_i64()?)?;
        if lcm > 12 {
            return None;
        }
        rs.push(r);
    }
    for r in rs {
        g = gcd_i64(
            g,
            r.checked_mul(&Rat::from_i64(lcm)).ok()?.numer().to_i64()?,
        );
    }
    if g <= 0 {
        return None;
    }
    let unit = scale_vec(&base, &Rat::new(Int::from_i64(g), Int::from_i64(lcm)).ok()?)?;
    let e_num = pv_poly_to_uni(&np, &unit)?;
    let e_den = pv_poly_to_uni(&dp, &unit)?;
    let e_poles = pv_poles
        .iter()
        .map(|p| pv_poly_to_uni(p, &unit))
        .collect::<Option<Vec<_>>>()?;
    Some((unit, e_num, e_den, e_poles, neq))
}
