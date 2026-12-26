//! Independent TCB verifier for 2-variable bilinear/hyperbolic integer divisor
//! enumeration (`y * (a*x + b) = P(x)`) for `sys_v43_int_box`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::eval_v::{Tuple, diff_expr, tuple_valid};
use super::int_spec_v::{IntSpecTcb, satisfies_int_spec_tcb};

pub(super) fn bilinear_divisors_tcb(
    problem: &Expr,
    rels: &[Expr],
    specs: &[IntSpecTcb],
    vars: &[SymbolId],
) -> Option<Vec<Tuple>> {
    let Expr::Rel(RelOp::Eq, l, r) = rels
        .iter()
        .find(|r| matches!(r, Expr::Rel(RelOp::Eq, _, _)))?
    else {
        return None;
    };
    let poly = MultiPoly::from_expr(&diff_expr(l, r)).ok()??;
    for (x, y) in [(&vars[0], &vars[1]), (&vars[1], &vars[0])] {
        if let Some(out) = try_bilinear_tcb(problem, &poly, rels, specs, x, y) {
            return Some(out);
        }
    }
    None
}

fn try_bilinear_tcb(
    problem: &Expr,
    poly: &MultiPoly,
    rels: &[Expr],
    specs: &[IntSpecTcb],
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Vec<Tuple>> {
    let (d_uni, n_uni, a1, b0, k) = extract_bilinear_target_tcb(poly, x, y)?;
    let mut out = Vec::new();
    for div in signed_divisors_tcb(k) {
        if (div - b0) % a1 != 0 {
            continue;
        }
        let xi = (div - b0) / a1;
        let Some(yi) = eval_int_quot_tcb(&n_uni, &d_uni, xi) else {
            continue;
        };
        let t = BTreeMap::from([(x.clone(), Expr::int(xi)), (y.clone(), Expr::int(yi))]);
        if specs
            .iter()
            .all(|s| t.get(&s.var).is_some_and(|v| satisfies_int_spec_tcb(v, s)))
            && tuple_valid(problem, rels, &t)
        {
            out.push(t);
        }
    }
    Some(out)
}

fn extract_bilinear_target_tcb(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(UniPoly, UniPoly, i64, i64, i64)> {
    let cs = poly.coeffs_in(y);
    if cs.keys().any(|&d| d > 1) {
        return None;
    }
    let d_uni = UniPoly::from_expr(&cs.get(&1)?.to_expr(), x).ok()??;
    if d_uni.degree() != Some(1) || !d_uni.coeff(1).is_integer() || !d_uni.coeff(0).is_integer() {
        return None;
    }
    let n_uni = UniPoly::from_expr(&cs.get(&0)?.to_expr(), x)
        .ok()??
        .checked_neg()
        .ok()?;
    if !n_uni.degree().is_some_and(|deg| deg <= 2) {
        return None;
    }
    let (_, rem) = n_uni.checked_div_rem(&d_uni).ok()?;
    if rem.degree() != Some(0) || rem.coeff(0).is_zero() {
        return None;
    }
    let (a1, b0) = (
        d_uni.coeff(1).numer().to_i64()?,
        d_uni.coeff(0).numer().to_i64()?,
    );
    let scaled = rem
        .coeff(0)
        .checked_mul(&Rat::from_i64(a1.checked_mul(a1)?))
        .ok()?;
    let k = scaled
        .is_integer()
        .then(|| scaled.numer().to_i64())
        .flatten()?;
    (k != 0 && k.abs() <= 50_000).then_some((d_uni, n_uni, a1, b0, k))
}

fn eval_int_quot_tcb(n_uni: &UniPoly, d_uni: &UniPoly, xi: i64) -> Option<i64> {
    let xr = Rat::from_i64(xi);
    let den = d_uni.eval_rat(&xr).ok()?;
    if den.is_zero() {
        return None;
    }
    let yv = n_uni.eval_rat(&xr).ok()?.checked_div(&den).ok()?;
    yv.is_integer().then(|| yv.numer().to_i64()).flatten()
}

fn signed_divisors_tcb(n: i64) -> Vec<i64> {
    let m = n.abs();
    let (mut out, mut d) = (Vec::new(), 1i64);
    while d * d <= m {
        if m % d == 0 {
            out.push(d);
            out.push(-d);
            if d * d != m {
                out.push(m / d);
                out.push(-(m / d));
            }
        }
        d += 1;
    }
    out
}
