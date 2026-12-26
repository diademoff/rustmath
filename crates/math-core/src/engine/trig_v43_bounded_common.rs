//! Shared AST, linear-pi, surd, and periodic-family helpers for v4.3.0
//! extended trigonometric equation solving.
#![forbid(unsafe_code)]

use crate::ast::{Expr, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use crate::engine::m3_trig_eq_equal::pi_multiple;
use crate::engine::m3_trig_eq_forms::{linear_argument, surd_of};
use crate::engine::poly_extract::rat_expr;

const PI_LO_NUM: i64 = 314_159;
const PI_HI_NUM: i64 = 314_160;
const PI_DEN: i64 = 100_000;

/// Recursively transforms `e`, short-circuiting whenever `f(e)` returns `Some`.
pub(crate) fn map_expr(e: &Expr, f: &mut impl FnMut(&Expr) -> Option<Expr>) -> Expr {
    if let Some(rw) = f(e) {
        return rw;
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| map_expr(x, f)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| map_expr(x, f)).collect()),
        Expr::Pow(b, ex) => Expr::pow(map_expr(b, f), map_expr(ex, f)),
        Expr::Func(k, a) => Expr::func(*k, a.iter().map(|x| map_expr(x, f)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, map_expr(l, f), map_expr(r, f)),
        _ => e.clone(),
    }
}

/// Folds every symbol-free subexpression using exact trig-table + canonicalization.
pub(crate) fn fold_const_trig(expr: &Expr) -> Expr {
    map_expr(expr, &mut |e| {
        if e.free_symbols().is_empty() {
            let sub = crate::engine::m3_trig_steps::substitute_table_leaves(e)
                .ok()
                .flatten()
                .unwrap_or_else(|| e.clone());
            return Some(canon(&sub).unwrap_or(sub));
        }
        None
    })
}

/// Parses `k * var + b_pi * pi` with non-zero rational `k` and rational `b_pi`.
pub(crate) fn linear_pi_arg(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (k, b_expr) = linear_argument(expr, var)?;
    Some((k, pi_multiple(&b_expr)?))
}

/// Parses a degree-1 rational polynomial `a * var + b`.
pub(crate) fn linear_rat_poly(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let p = UniPoly::from_expr(expr, var).ok()??;
    (p.degree() == Some(1)).then(|| (p.coeff(1), p.coeff(0)))
}

/// Renders `r * pi` cleanly.
pub(crate) fn pi_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(r), Expr::constant(MathConst::Pi)])
    }
}

/// Builds `k * var + b_pi * pi`.
pub(crate) fn build_lin_pi(k: &Rat, b_pi: &Rat, var: &SymbolId) -> Expr {
    let kx = if k.is_one() {
        Expr::Symbol(var.clone())
    } else {
        Expr::mul(vec![rat_expr(k), Expr::Symbol(var.clone())])
    };
    if b_pi.is_zero() {
        kx
    } else {
        Expr::add(vec![kx, pi_expr(b_pi)])
    }
}

/// Maps a solution family `u = ub + up * n` of `k * x + b = u` back to `x`.
pub(crate) fn shift_family_expr(ub: Expr, up: Expr, k: &Rat, b: &Expr) -> Option<(Expr, Expr)> {
    let inv = Rat::one().checked_div(k).ok()?;
    let ps = Rat::one().checked_div(&k.abs()).ok()?;
    let shifted = Expr::add(vec![ub, Expr::mul(vec![Expr::int(-1), b.clone()])]);
    let base = canon(&Expr::mul(vec![shifted, rat_expr(&inv)])).ok()?;
    let period = canon(&Expr::mul(vec![up, rat_expr(&ps)])).ok()?;
    Some((base, period))
}

/// Splits a product into an exact `QuadSurd` scalar factor and the remaining body.
/// Fails closed if two surd factors lie in incompatible quadratic fields.
pub(crate) fn split_surd_coeff(expr: &Expr) -> Option<(QuadSurd, Expr)> {
    let items = match expr {
        Expr::Mul(v) => v.as_slice(),
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut core) = (QuadSurd::from_rat(&Rat::one()), Vec::new());
    for item in items {
        if let Some(v) = surd_of(item) {
            coeff = coeff.checked_mul(&v).ok()?;
        } else {
            core.push(item.clone());
        }
    }
    let body = match core.len() {
        0 => Expr::int(1),
        1 => core.remove(0),
        _ => Expr::mul(core),
    };
    Some((coeff, body))
}

/// Decides `|r * pi / k| < 1` strictly using certified rational bounds on `pi`.
pub(crate) fn unit_pi_ratio(r: &Rat, k: &QuadSurd) -> Option<bool> {
    let k2 = k.checked_mul(k).ok()?;
    if !k2.b().is_zero() || k2.a().is_zero() {
        return None;
    }
    let q = r.checked_mul(r).ok()?.checked_div(k2.a()).ok()?;
    let pi_lo = Rat::new(Int::from_i64(PI_LO_NUM), Int::from_i64(PI_DEN)).ok()?;
    let pi_hi = Rat::new(Int::from_i64(PI_HI_NUM), Int::from_i64(PI_DEN)).ok()?;
    if q.checked_mul(&pi_hi.checked_pow(2).ok()?).ok()? < Rat::one() {
        Some(true)
    } else if q.checked_mul(&pi_lo.checked_pow(2).ok()?).ok()? > Rat::one() {
        Some(false)
    } else {
        None
    }
}

/// Rational-multiple-of-`pi` periodic family `base*pi + period*pi*k` (`period > 0`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PiFamily {
    pub(crate) base: Rat,
    pub(crate) period: Rat,
}

pub(crate) fn norm_pi_family(base: &Rat, period: &Rat) -> Option<PiFamily> {
    if !period.is_positive() {
        return None;
    }
    let ratio = base.checked_div(period).ok()?;
    let rem = ratio.numer().checked_rem_euclid(&ratio.denom()).ok()?;
    let reduced = Rat::new(rem, ratio.denom())
        .ok()?
        .checked_mul(period)
        .ok()?;
    Some(PiFamily {
        base: reduced,
        period: period.clone(),
    })
}

fn ext_gcd(a: i128, b: i128) -> (i128, i128, i128) {
    if b == 0 {
        return (a.abs(), if a < 0 { -1 } else { 1 }, 0);
    }
    let (g, x1, y1) = ext_gcd(b, a.rem_euclid(b));
    (g, y1, x1 - a.div_euclid(b) * y1)
}

pub(crate) fn intersect_pi(f1: &PiFamily, f2: &PiFamily) -> Option<PiFamily> {
    let mut denom: i128 = 1;
    for r in [&f1.base, &f1.period, &f2.base, &f2.period] {
        let d = i128::from(r.denom().to_i64()?);
        denom = (denom / ext_gcd(denom, d).0)
            .checked_mul(d)
            .filter(|&v| v <= 1_000_000_000)?;
    }
    let sc = |r: &Rat| {
        i128::from(r.numer().to_i64()?).checked_mul(denom / i128::from(r.denom().to_i64()?))
    };
    let (b1, p1, b2, p2) = (
        sc(&f1.base)?,
        sc(&f1.period)?,
        sc(&f2.base)?,
        sc(&f2.period)?,
    );
    let (g, s, _) = ext_gcd(p1, p2);
    let diff = b2.checked_sub(b1)?;
    if diff % g != 0 {
        return None;
    }
    let lcm = (p1 / g)
        .checked_mul(p2)
        .filter(|&v| v <= 1_000_000_000_000)?;
    let step = (diff / g).rem_euclid(p2 / g).checked_mul(s)?;
    let b = b1.checked_add(p1.checked_mul(step)?)?.rem_euclid(lcm);
    let di = Int::from_i64(i64::try_from(denom).ok()?);
    let br = Rat::new(Int::from_i64(i64::try_from(b).ok()?), di.clone()).ok()?;
    let pr = Rat::new(Int::from_i64(i64::try_from(lcm).ok()?), di).ok()?;
    norm_pi_family(&br, &pr)
}

pub(crate) fn intersect_lists(a: &[PiFamily], b: &[PiFamily]) -> Vec<PiFamily> {
    let mut out = Vec::new();
    for fa in a {
        for fb in b {
            if let Some(f) = intersect_pi(fa, fb)
                && !out.contains(&f)
            {
                out.push(f);
            }
        }
    }
    out.sort();
    out
}
