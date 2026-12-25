//! Shared independent prime-factorized common-base exponential decomposition for `verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::{exact_eval, rational_eval};

/// Independently decomposes rational-base exponential products/roots/powers `left` vs `right`
/// into `(base_ord, (numer, denom), exponent_denoms)`.
pub(crate) fn common_base_exp(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Ordering, (UniPoly, UniPoly), Vec<UniPoly>)> {
    let mut map: BTreeMap<i64, Vec<Expr>> = BTreeMap::new();
    let mut denoms = Vec::new();
    if !decompose(left, &Expr::int(1), &mut map, &mut denoms, var)
        || !decompose(right, &Expr::int(-1), &mut map, &mut denoms, var)
    {
        return None;
    }
    let mut forms: Vec<(i64, UniPoly, UniPoly)> = Vec::new();
    for (p, items) in map {
        let sum = if items.len() == 1 {
            items[0].clone()
        } else {
            Expr::add(items)
        };
        let (n, d) = rational_eval::univariate_fraction(&sum, &Expr::int(0), var)?;
        if d.degree().is_some_and(|deg| deg >= 1) {
            denoms.push(d.clone());
        }
        if !n.is_zero() {
            forms.push((p, n, d));
        }
    }
    let (p0, n0, d0) = forms.first()?;
    let mut weights = vec![(*p0, Rat::one())];
    for (p, np, dp) in forms.iter().skip(1) {
        let ratio = poly_frac_ratio(np, dp, n0, d0)?;
        weights.push((*p, ratio));
    }
    let ord = weighted_prime_order(&weights)?;
    (ord != Ordering::Equal).then(|| (ord, (n0.clone(), d0.clone()), denoms))
}

/// Independently decomposes `left` vs `right` when every base shares a single prime,
/// returning the raw equated exponent difference (supporting radical/nested exponents).
pub(crate) fn common_base_single_prime(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Expr> {
    let mut map: BTreeMap<i64, Vec<Expr>> = BTreeMap::new();
    let mut denoms = Vec::new();
    if !decompose(left, &Expr::int(1), &mut map, &mut denoms, var)
        || !decompose(right, &Expr::int(-1), &mut map, &mut denoms, var)
        || map.len() != 1
    {
        return None;
    }
    let (_, items) = map.into_iter().next()?;
    Some(if items.len() == 1 {
        items[0].clone()
    } else {
        Expr::add(items)
    })
}

fn decompose(
    expr: &Expr,
    scale: &Expr,
    out: &mut BTreeMap<i64, Vec<Expr>>,
    denoms: &mut Vec<UniPoly>,
    var: &SymbolId,
) -> bool {
    if let Some(r) = exact_eval::constant_rational(expr) {
        return r.is_positive() && add_rat_primes(&r, scale, out);
    }
    match expr {
        Expr::Mul(items) => items.iter().all(|i| decompose(i, scale, out, denoms, var)),
        Expr::Pow(base, exp) => {
            if let Some((_, d)) = rational_eval::univariate_fraction(exp, &Expr::int(0), var)
                && d.degree().is_some_and(|deg| deg >= 1)
            {
                denoms.push(d);
            }
            let next = Expr::mul(vec![scale.clone(), exp.as_ref().clone()]);
            decompose(base, &next, out, denoms, var)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let Ok(half) = Rat::new(Int::from_i64(1), Int::from_i64(2)) else {
                return false;
            };
            let next = Expr::mul(vec![scale.clone(), Expr::Rat(half)]);
            decompose(&args[0], &next, out, denoms, var)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let Some(n) = exact_eval::constant_rational(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=12).contains(&n))
            else {
                return false;
            };
            let Ok(inv) = Rat::new(Int::from_i64(1), Int::from_i64(n)) else {
                return false;
            };
            let next = Expr::mul(vec![scale.clone(), Expr::Rat(inv)]);
            decompose(&args[1], &next, out, denoms, var)
        }
        _ => false,
    }
}

fn add_rat_primes(r: &Rat, scale: &Expr, out: &mut BTreeMap<i64, Vec<Expr>>) -> bool {
    let (Some(n), Some(d)) = (r.numer().to_i64(), r.denom().to_i64()) else {
        return false;
    };
    if n <= 0 || d <= 0 || n > 10_000_000 || d > 10_000_000 {
        return false;
    }
    for (p, e) in factor_int(n) {
        out.entry(p)
            .or_default()
            .push(Expr::mul(vec![Expr::int(e), scale.clone()]));
    }
    for (p, e) in factor_int(d) {
        out.entry(p)
            .or_default()
            .push(Expr::mul(vec![Expr::int(-e), scale.clone()]));
    }
    true
}

pub(crate) fn factor_int(mut n: i64) -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    let mut p = 2_i64;
    while p * p <= n {
        if n % p == 0 {
            let mut e = 0;
            while n % p == 0 {
                n /= p;
                e += 1;
            }
            out.push((p, e));
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

fn poly_frac_ratio(na: &UniPoly, da: &UniPoly, nb: &UniPoly, db: &UniPoly) -> Option<Rat> {
    let lhs = na.checked_mul(db).ok()?;
    let rhs = nb.checked_mul(da).ok()?;
    if lhs.degree() != rhs.degree() {
        return None;
    }
    let deg = rhs.degree()?;
    let ratio = lhs.coeff(deg).checked_div(&rhs.coeff(deg)).ok()?;
    for k in 0..=deg {
        if lhs.coeff(k) != rhs.coeff(k).checked_mul(&ratio).ok()? {
            return None;
        }
    }
    Some(ratio)
}

fn weighted_prime_order(weights: &[(i64, Rat)]) -> Option<Ordering> {
    let mut lcm: i64 = 1;
    for (_, w) in weights {
        let d = w.denom().to_i64()?;
        let g = gcd_i64(lcm, d);
        lcm = lcm.checked_mul(d / g)?;
        if lcm > 24 {
            return None;
        }
    }
    let mut prod = Rat::one();
    for &(p, ref w) in weights {
        let s = w.checked_mul(&Rat::from_i64(lcm)).ok()?;
        let exp = s
            .is_integer()
            .then(|| s.numer().to_i64())
            .flatten()
            .and_then(|v| i32::try_from(v).ok())
            .filter(|v| v.unsigned_abs() <= 32)?;
        prod = prod
            .checked_mul(&Rat::from_i64(p).checked_pow(exp).ok()?)
            .ok()?;
    }
    Some(prod.cmp(&Rat::one()))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

pub(crate) fn flatten_signed<'a>(expr: &'a Expr, sign: i8, out: &mut Vec<(i8, &'a Expr)>) {
    match expr {
        Expr::Add(items) => items.iter().for_each(|i| flatten_signed(i, sign, out)),
        other => out.push((sign, other)),
    }
}
