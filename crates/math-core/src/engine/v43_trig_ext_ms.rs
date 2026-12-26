//! Exact multi-surd arithmetic over `Q(sqrt(d_1), ..., sqrt(d_k))`, nested
//! quadratic-surd denesting, and quadratic equation solver over `Ms`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::poly_extract::rat_expr;
use super::common::{neg_expr, rat_f64};

/// Element of `Q(sqrt(d_1), ..., sqrt(d_m))` keyed by square-free `d >= 1`.
pub(super) type Ms = BTreeMap<i64, Rat>;

pub(super) fn ms_zero() -> Ms {
    BTreeMap::new()
}

pub(super) fn ms_rat(r: Rat) -> Ms {
    if r.is_zero() {
        BTreeMap::new()
    } else {
        BTreeMap::from([(1, r)])
    }
}

pub(super) fn ms_i64(n: i64) -> Ms {
    ms_rat(Rat::from_i64(n))
}

pub(super) fn ms_neg(a: &Ms) -> Ms {
    a.iter().map(|(&d, c)| (d, c.neg_val())).collect()
}

pub(super) fn ms_add(a: &Ms, b: &Ms) -> Option<Ms> {
    let mut out = a.clone();
    for (&d, c) in b {
        let cur = out.get(&d).cloned().unwrap_or_else(Rat::zero);
        let v = cur.checked_add(c).ok()?;
        if v.is_zero() {
            out.remove(&d);
        } else {
            out.insert(d, v);
        }
    }
    (out.len() <= 8).then_some(out)
}

pub(super) fn ms_sub(a: &Ms, b: &Ms) -> Option<Ms> {
    ms_add(a, &ms_neg(b))
}

pub(super) fn ms_mul(a: &Ms, b: &Ms) -> Option<Ms> {
    let mut out: Ms = BTreeMap::new();
    for (&d1, c1) in a {
        for (&d2, c2) in b {
            let (mut x, mut y) = (d1.abs(), d2.abs());
            while y != 0 {
                (x, y) = (y, x % y);
            }
            let dn = (d1 / x).checked_mul(d2 / x).filter(|&v| v <= 200_000)?;
            let p = c1
                .checked_mul(c2)
                .ok()?
                .checked_mul(&Rat::from_i64(x))
                .ok()?;
            let cur = out.get(&dn).cloned().unwrap_or_else(Rat::zero);
            let v = cur.checked_add(&p).ok()?;
            if v.is_zero() {
                out.remove(&dn);
            } else {
                out.insert(dn, v);
            }
        }
    }
    (out.len() <= 8).then_some(out)
}

pub(super) fn ms_div(num: &Ms, den: &Ms) -> Option<Ms> {
    let es: Vec<(i64, Rat)> = den.iter().map(|(&d, c)| (d, c.clone())).collect();
    let inv = match es.as_slice() {
        [(d, c)] => {
            let denom = c.checked_mul(&Rat::from_i64(*d)).ok()?;
            BTreeMap::from([(*d, Rat::one().checked_div(&denom).ok()?)])
        }
        [(d1, c1), (d2, c2)] => {
            let t1 = c1
                .checked_mul(c1)
                .ok()?
                .checked_mul(&Rat::from_i64(*d1))
                .ok()?;
            let t2 = c2
                .checked_mul(c2)
                .ok()?
                .checked_mul(&Rat::from_i64(*d2))
                .ok()?;
            let norm = t1.checked_sub(&t2).ok()?;
            if norm.is_zero() {
                return None;
            }
            BTreeMap::from([
                (*d1, c1.checked_div(&norm).ok()?),
                (*d2, c2.neg_val().checked_div(&norm).ok()?),
            ])
        }
        _ => return None,
    };
    ms_mul(num, &inv)
}

fn ms_sqrt_rat(r: &Rat) -> Option<Ms> {
    if r.is_negative() {
        return None;
    }
    if r.is_zero() {
        return Some(BTreeMap::new());
    }
    let prod = r.numer().checked_mul(&r.denom()).ok()?;
    let (k, d) = prod.square_free_part().ok()?;
    let di = d.to_i64().filter(|&v| (1..=200_000).contains(&v))?;
    Some(BTreeMap::from([(di, Rat::new(k, r.denom()).ok()?)]))
}

/// Denests `sqrt(a + b * sqrt(d))` into a `QuadSurd` when `a^2 - b^2 * d` is a square.
pub(super) fn ms_sqrt_quad(q: &QuadSurd) -> Option<QuadSurd> {
    if q.sign_real().ok()? == Ordering::Less {
        return None;
    }
    if q.is_zero() {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    }
    if q.b().is_zero() {
        return QuadSurd::from_sqrt_rat(q.a()).ok();
    }
    let b2d = q
        .b()
        .checked_mul(q.b())
        .ok()?
        .checked_mul(&Rat::from_int(q.d().clone()))
        .ok()?;
    let norm = q.a().checked_mul(q.a()).ok()?.checked_sub(&b2d).ok()?;
    let m = norm.checked_exact_sqrt().ok()??;
    let two = Rat::from_i64(2);
    let su = ms_sqrt_rat(&q.a().checked_add(&m).ok()?.checked_div(&two).ok()?)?;
    let sv = ms_sqrt_rat(&q.a().checked_sub(&m).ok()?.checked_div(&two).ok()?)?;
    let combined = if q.b().is_negative() {
        ms_sub(&su, &sv)?
    } else {
        ms_add(&su, &sv)?
    };
    let res = ms_to_quad(&combined)?;
    if res.sign_real().ok()? == Ordering::Less {
        QuadSurd::from_rat(&Rat::zero()).checked_sub(&res).ok()
    } else {
        Some(res)
    }
}

pub(super) fn ms_to_quad(m: &Ms) -> Option<QuadSurd> {
    let (mut r, mut rad) = (Rat::zero(), None);
    for (&d, c) in m {
        if d == 1 {
            r = c.clone();
        } else if rad.is_none() {
            rad = Some((d, c.clone()));
        } else {
            return None;
        }
    }
    match rad {
        None => Some(QuadSurd::from_rat(&r)),
        Some((d, b)) => QuadSurd::new(r, b, Int::from_i64(d)).ok(),
    }
}

pub(super) fn ms_to_expr(m: &Ms) -> Expr {
    let mut terms: Vec<Expr> = m
        .iter()
        .map(|(&d, c)| {
            if d == 1 {
                rat_expr(c)
            } else {
                let sq = Expr::func(FuncKind::Sqrt, vec![Expr::int(d)]);
                if c.is_one() {
                    sq
                } else {
                    Expr::mul(vec![rat_expr(c), sq])
                }
            }
        })
        .collect();
    match terms.len() {
        0 => Expr::int(0),
        1 => terms.remove(0),
        _ => Expr::add(terms),
    }
}

pub(super) fn ms_to_f64(m: &Ms) -> Option<f64> {
    let mut acc = 0.0;
    for (&d, c) in m {
        acc += rat_f64(c)? * (d as f64).sqrt();
    }
    acc.is_finite().then_some(acc)
}

pub(super) fn ms_from_expr(e: &Expr, depth: usize) -> Option<Ms> {
    if depth > 24 {
        return None;
    }
    match e {
        Expr::Int(v) => Some(ms_rat(Rat::from_int(v.clone()))),
        Expr::Rat(v) => Some(ms_rat(v.clone())),
        Expr::Add(xs) => xs.iter().try_fold(BTreeMap::new(), |acc, x| {
            ms_add(&acc, &ms_from_expr(x, depth + 1)?)
        }),
        Expr::Mul(xs) => xs.iter().try_fold(ms_i64(1), |acc, x| {
            ms_mul(&acc, &ms_from_expr(x, depth + 1)?)
        }),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let inner = ms_from_expr(&a[0], depth + 1)?;
            let q = ms_to_quad(&inner)?;
            if q.b().is_zero() {
                ms_sqrt_rat(q.a())
            } else {
                let denested = ms_sqrt_quad(&q)?;
                ms_from_expr(&denested.to_expr(), depth + 1)
            }
        }
        Expr::Pow(b, exp) => ms_pow_expr(b, exp, depth + 1),
        _ => None,
    }
}

fn ms_pow_expr(b: &Expr, exp: &Expr, depth: usize) -> Option<Ms> {
    let ev = ms_to_quad(&ms_from_expr(exp, depth)?)?;
    let k = (ev.b().is_zero() && ev.a().is_integer())
        .then(|| ev.a().numer().to_i64())
        .flatten()
        .filter(|v| v.unsigned_abs() <= 6)?;
    let bv = ms_from_expr(b, depth)?;
    let mut acc = ms_i64(1);
    for _ in 0..k.unsigned_abs() {
        acc = ms_mul(&acc, &bv)?;
    }
    if k < 0 {
        ms_div(&ms_i64(1), &acc)
    } else {
        Some(acc)
    }
}

/// Solves `a*t^2 + b*t + c = 0` over `Ms`, returning exact `Expr` roots.
pub(super) fn solve_ms_quad_expr(a: &Ms, b: &Ms, c: &Ms) -> Option<Vec<Expr>> {
    if a.is_empty() {
        if b.is_empty() {
            return c.is_empty().then(Vec::new);
        }
        return Some(vec![canon(&ms_to_expr(&ms_div(&ms_neg(c), b)?)).ok()?]);
    }
    let four_ac = ms_mul(&ms_mul(&ms_i64(-4), a)?, c)?;
    let disc = ms_add(&ms_mul(b, b)?, &four_ac)?;
    let two_a = ms_mul(&ms_i64(2), a)?;
    if disc.is_empty() {
        return Some(vec![canon(&ms_to_expr(&ms_div(&ms_neg(b), &two_a)?)).ok()?]);
    }
    if let Some(q) = ms_to_quad(&disc) {
        if q.sign_real().ok()? == Ordering::Less {
            return Some(Vec::new());
        }
        if let Some(sd_q) = ms_sqrt_quad(&q)
            && let Some(sd) = ms_from_expr(&sd_q.to_expr(), 0)
            && let (Some(r1), Some(r2)) = (
                ms_div(&ms_add(&ms_neg(b), &sd)?, &two_a),
                ms_div(&ms_sub(&ms_neg(b), &sd)?, &two_a),
            )
        {
            let e1 = canon(&ms_to_expr(&r1)).ok()?;
            let e2 = canon(&ms_to_expr(&r2)).ok()?;
            return Some(if e1 == e2 { vec![e1] } else { vec![e1, e2] });
        }
    } else if ms_to_f64(&disc)? < -1e-11 {
        return Some(Vec::new());
    }
    let nb = ms_to_expr(&ms_neg(b));
    let sd = Expr::func(FuncKind::Sqrt, vec![ms_to_expr(&disc)]);
    let inv = Expr::pow(ms_to_expr(&two_a), Expr::int(-1));
    let r1 = canon(&Expr::mul(vec![
        Expr::add(vec![nb.clone(), sd.clone()]),
        inv.clone(),
    ]))
    .ok()?;
    let r2 = canon(&Expr::mul(vec![Expr::add(vec![nb, neg_expr(sd)]), inv])).ok()?;
    Some(vec![r1, r2])
}
