//! Exact multi-surd arithmetic over `Q(sqrt(d_1), ..., sqrt(d_m))` and
//! trigonometric polynomial extraction with factored TCB witnesses.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::common::{build_lin_pi, linear_pi_arg};
use crate::engine::m3_trig_eq_forms::flatten_add;
use crate::engine::poly_extract::rat_expr;

/// Exact element of `Q(sqrt(d_1), ..., sqrt(d_m))` keyed by square-free `d >= 1`.
type Ms = BTreeMap<i64, Rat>;

/// Denominator powers cleared while reducing a trigonometric expression.
#[derive(Clone, Debug, Default)]
pub(crate) struct DenomInfo {
    pub(crate) sin_pow: i64,
    pub(crate) cos_pow: i64,
    pub(crate) tan_pow: i64,
    pub(crate) arg: Option<Expr>,
    pub(crate) has_tan: bool,
    pub(crate) has_cot: bool,
}

fn ms_rat(r: Rat) -> Ms {
    if r.is_zero() {
        BTreeMap::new()
    } else {
        BTreeMap::from([(1, r)])
    }
}

fn ms_neg(a: &Ms) -> Ms {
    a.iter().map(|(&d, c)| (d, c.neg_val())).collect()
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
    let di = d.to_i64().filter(|&v| (1..=100_000).contains(&v))?;
    Some(BTreeMap::from([(di, Rat::new(k, r.denom()).ok()?)]))
}

fn ms_add(a: &Ms, b: &Ms) -> Option<Ms> {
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

fn ms_mul(a: &Ms, b: &Ms) -> Option<Ms> {
    let mut out: Ms = BTreeMap::new();
    for (&d1, c1) in a {
        for (&d2, c2) in b {
            let (mut x, mut y) = (d1.abs(), d2.abs());
            while y != 0 {
                (x, y) = (y, x % y);
            }
            let dn = (d1 / x).checked_mul(d2 / x).filter(|&v| v <= 100_000)?;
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

fn ms_div(num: &Ms, den: &Ms) -> Option<Ms> {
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

fn ms_to_quad(m: &Ms) -> Option<QuadSurd> {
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

fn ms_to_expr(m: &Ms) -> Expr {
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

fn ms_from_expr(e: &Expr, depth: usize) -> Option<Ms> {
    if depth > 24 {
        return None;
    }
    match e {
        Expr::Int(v) => Some(ms_rat(Rat::from_int(v.clone()))),
        Expr::Rat(v) => Some(ms_rat(v.clone())),
        Expr::Add(xs) => xs.iter().try_fold(BTreeMap::new(), |acc, x| {
            ms_add(&acc, &ms_from_expr(x, depth + 1)?)
        }),
        Expr::Mul(xs) => xs.iter().try_fold(ms_rat(Rat::one()), |acc, x| {
            ms_mul(&acc, &ms_from_expr(x, depth + 1)?)
        }),
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let q = ms_to_quad(&ms_from_expr(&a[0], depth + 1)?)?;
            q.b().is_zero().then(|| ms_sqrt_rat(q.a()))?
        }
        Expr::Pow(b, exp) => {
            let ev = ms_to_quad(&ms_from_expr(exp, depth + 1)?)?;
            let k = (ev.b().is_zero() && ev.a().is_integer())
                .then(|| ev.a().numer().to_i64())
                .flatten()
                .filter(|v| v.unsigned_abs() <= 6)?;
            let bv = ms_from_expr(b, depth + 1)?;
            let mut acc = ms_rat(Rat::one());
            for _ in 0..k.unsigned_abs() {
                acc = ms_mul(&acc, &bv)?;
            }
            if k < 0 {
                ms_div(&ms_rat(Rat::one()), &acc)
            } else {
                Some(acc)
            }
        }
        _ => None,
    }
}

fn ms_solve_quad(a: &Ms, b: &Ms, c: &Ms) -> Option<Vec<QuadSurd>> {
    let four_ac = ms_mul(&ms_mul(&ms_rat(Rat::from_i64(-4)), a)?, c)?;
    let disc = ms_add(&ms_mul(b, b)?, &four_ac)?;
    let two_a = ms_mul(&ms_rat(Rat::from_i64(2)), a)?;
    if disc.is_empty() {
        return Some(vec![ms_to_quad(&ms_div(&ms_neg(b), &two_a)?)?]);
    }
    let q = ms_to_quad(&disc)?;
    let sd = match q.sign_real().ok()? {
        Ordering::Less => return Some(Vec::new()),
        Ordering::Equal => BTreeMap::new(),
        Ordering::Greater if q.b().is_zero() => ms_sqrt_rat(q.a())?,
        Ordering::Greater => {
            let (p, qb, dr) = (q.a(), q.b(), Rat::from_int(q.d().clone()));
            let q2d = qb.checked_mul(qb).ok()?.checked_mul(&dr).ok()?;
            let s = p
                .checked_mul(p)
                .ok()?
                .checked_sub(&q2d)
                .ok()?
                .checked_exact_sqrt()
                .ok()??;
            let two = Rat::from_i64(2);
            let su = ms_sqrt_rat(&p.checked_add(&s).ok()?.checked_div(&two).ok()?)?;
            let sv = ms_sqrt_rat(&p.checked_sub(&s).ok()?.checked_div(&two).ok()?)?;
            if qb.is_negative() {
                ms_add(&su, &ms_neg(&sv))?
            } else {
                ms_add(&su, &sv)?
            }
        }
    };
    let r1 = ms_to_quad(&ms_div(&ms_add(&ms_neg(b), &sd)?, &two_a)?)?;
    let r2 = ms_to_quad(&ms_div(&ms_add(&ms_neg(b), &ms_neg(&sd))?, &two_a)?)?;
    Some(if r1 == r2 { vec![r1] } else { vec![r1, r2] })
}

fn mul_ms_poly(a: &BTreeMap<u32, Ms>, b: &BTreeMap<u32, Ms>) -> Option<BTreeMap<u32, Ms>> {
    let mut out: BTreeMap<u32, Ms> = BTreeMap::new();
    for (&da, ca) in a {
        for (&db, cb) in b {
            let d = da.checked_add(db).filter(|&v| v <= 4)?;
            let prod = ms_mul(ca, cb)?;
            let next = match out.get(&d) {
                Some(prev) => ms_add(prev, &prod)?,
                None => prod,
            };
            if next.is_empty() {
                out.remove(&d);
            } else {
                out.insert(d, next);
            }
        }
    }
    Some(out)
}

fn pow_ms_poly(base: &BTreeMap<u32, Ms>, exp: u32) -> Option<BTreeMap<u32, Ms>> {
    let mut acc = BTreeMap::from([(0u32, ms_rat(Rat::one()))]);
    for _ in 0..exp {
        acc = mul_ms_poly(&acc, base)?;
    }
    Some(acc)
}

/// Extracts a polynomial in `target(tk*var + tb*pi)` with multi-surd coefficients.
pub(crate) fn extract_trig_ms_poly(
    expr: &Expr,
    var: &SymbolId,
    target: FuncKind,
    tk: &Rat,
    tb: &Rat,
) -> Option<BTreeMap<u32, Ms>> {
    let mut acc: BTreeMap<u32, Ms> = BTreeMap::new();
    for term in flatten_add(expr) {
        let factors = match &term {
            Expr::Mul(xs) => xs.as_slice(),
            other => core::slice::from_ref(other),
        };
        let mut poly = BTreeMap::from([(0u32, ms_rat(Rat::one()))]);
        for f in factors {
            let fp = if !f.free_symbols().contains(var) {
                BTreeMap::from([(0u32, ms_from_expr(f, 0)?)])
            } else {
                factor_to_ms_poly(f, var, target, tk, tb)?
            };
            poly = mul_ms_poly(&poly, &fp)?;
        }
        for (deg, c) in poly {
            let next = match acc.get(&deg) {
                Some(prev) => ms_add(prev, &c)?,
                None => c,
            };
            if next.is_empty() {
                acc.remove(&deg);
            } else {
                acc.insert(deg, next);
            }
        }
    }
    (!acc.is_empty()).then_some(acc)
}

fn parse_trig_power(f: &Expr) -> Option<(FuncKind, &Expr, u32)> {
    match f {
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) if a.len() == 1 => {
            Some((*k, &a[0], 1))
        }
        Expr::Pow(b, e) => {
            let Expr::Int(n) = e.as_ref() else {
                return None;
            };
            let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan), a) = b.as_ref()
            else {
                return None;
            };
            if a.len() != 1 {
                return None;
            }
            let p = n.to_i64().filter(|&v| (1..=4).contains(&v))?;
            Some((*k, &a[0], u32::try_from(p).ok()?))
        }
        _ => None,
    }
}

fn factor_to_ms_poly(
    f: &Expr,
    var: &SymbolId,
    target: FuncKind,
    tk: &Rat,
    tb: &Rat,
) -> Option<BTreeMap<u32, Ms>> {
    let (kind, arg, exp) = parse_trig_power(f)?;
    let (k, b) = linear_pi_arg(arg, var)?;
    let ratio = k.checked_div(tk).ok()?;
    if b != tb.checked_mul(&ratio).ok()? {
        return None;
    }
    if target == FuncKind::Tan {
        return (ratio == Rat::one() && kind == FuncKind::Tan)
            .then(|| pow_ms_poly(&BTreeMap::from([(1, ms_rat(Rat::one()))]), exp))?;
    }
    if kind == FuncKind::Tan {
        return None;
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let unit = if ratio == Rat::one() && kind == target {
        BTreeMap::from([(1, ms_rat(Rat::one()))])
    } else if ratio == Rat::one() && exp.is_multiple_of(2) {
        let pyth = BTreeMap::from([(0, ms_rat(Rat::one())), (2, ms_rat(Rat::from_i64(-1)))]);
        return pow_ms_poly(&pyth, exp / 2);
    } else if ratio == Rat::from_i64(2) && kind == FuncKind::Cos {
        let s = if target == FuncKind::Cos { 1 } else { -1 };
        BTreeMap::from([
            (0, ms_rat(Rat::from_i64(-s))),
            (2, ms_rat(Rat::from_i64(2 * s))),
        ])
    } else if ratio == half && target == FuncKind::Cos && exp.is_multiple_of(2) {
        let sgn = if kind == FuncKind::Cos {
            half.clone()
        } else {
            half.neg_val()
        };
        return pow_ms_poly(
            &BTreeMap::from([(0, ms_rat(half)), (1, ms_rat(sgn))]),
            exp / 2,
        );
    } else {
        return None;
    };
    pow_ms_poly(&unit, exp)
}

/// Solves a degree <= 2 multi-surd polynomial (up to `t^min_d`) and constructs
/// an exact factored/irreducible witness for independent verification.
pub(crate) fn solve_and_witness_poly(
    coeffs: &BTreeMap<u32, Ms>,
    target: FuncKind,
    tk: &Rat,
    tb: &Rat,
    var: &SymbolId,
    info: &DenomInfo,
) -> Option<(Vec<QuadSurd>, Expr)> {
    let (min_d, max_d) = (*coeffs.keys().next()?, *coeffs.keys().next_back()?);
    let deg = max_d - min_d;
    if deg > 2 {
        return None;
    }
    let t_expr = Expr::func(target, vec![build_lin_pi(tk, tb, var)]);
    let get = |i: u32| coeffs.get(&(min_d + i)).cloned().unwrap_or_default();
    let (mut factors, mut roots) = (Vec::new(), Vec::new());
    if min_d > 0 {
        roots.push(QuadSurd::from_rat(&Rat::zero()));
        factors.push(if min_d == 1 {
            t_expr.clone()
        } else {
            Expr::pow(t_expr.clone(), Expr::int(i64::from(min_d)))
        });
    }
    push_core_witness(
        deg,
        &get(0),
        &get(1),
        &get(2),
        &t_expr,
        &mut factors,
        &mut roots,
    )?;
    append_pole_factors(&mut factors, info);
    Some((roots, Expr::mul(factors)))
}

fn push_core_witness(
    deg: u32,
    c0: &Ms,
    c1: &Ms,
    c2: &Ms,
    t_expr: &Expr,
    factors: &mut Vec<Expr>,
    roots: &mut Vec<QuadSurd>,
) -> Option<()> {
    let lin_f = |r: &QuadSurd| {
        Expr::add(vec![
            t_expr.clone(),
            Expr::mul(vec![Expr::int(-1), r.to_expr()]),
        ])
    };
    match deg {
        0 => factors.push(ms_to_expr(c0)),
        1 => {
            let r = ms_to_quad(&ms_div(&ms_neg(c0), c1)?)?;
            factors.extend([ms_to_expr(c1), lin_f(&r)]);
            if !roots.contains(&r) {
                roots.push(r);
            }
        }
        _ => {
            let qr = ms_solve_quad(c2, c1, c0)?;
            if qr.is_empty() {
                factors.push(Expr::add(vec![
                    Expr::mul(vec![
                        ms_to_expr(c2),
                        Expr::pow(t_expr.clone(), Expr::int(2)),
                    ]),
                    Expr::mul(vec![ms_to_expr(c1), t_expr.clone()]),
                    ms_to_expr(c0),
                ]));
            } else {
                factors.push(ms_to_expr(c2));
                for r in &qr {
                    factors.push(lin_f(r));
                    if !roots.contains(r) {
                        roots.push(r.clone());
                    }
                }
                if qr.len() == 1 {
                    factors.push(lin_f(&qr[0]));
                }
            }
        }
    }
    Some(())
}

fn append_pole_factors(factors: &mut Vec<Expr>, info: &DenomInfo) {
    let Some(ref u) = info.arg else {
        return;
    };
    let pole = |k: FuncKind, p: i64| Expr::pow(Expr::func(k, vec![u.clone()]), Expr::int(-p));
    if info.sin_pow > 0 {
        factors.push(pole(FuncKind::Sin, info.sin_pow));
    }
    if info.cos_pow > 0 {
        factors.push(pole(FuncKind::Cos, info.cos_pow));
    }
    if info.tan_pow > 0 {
        factors.push(pole(FuncKind::Tan, info.tan_pow));
    }
}
