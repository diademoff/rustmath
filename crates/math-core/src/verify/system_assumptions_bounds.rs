//! Exact 1-variable rational bound sign proving and quadratic perfect-square
//! detection for `system_assumptions_verify`.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Domain, Expr};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::system_assumptions_verify::SignFact;

/// Proves the sign of a 1-variable linear expression from 1-variable linear bounds in `domain`.
pub(super) fn linear_bound_sign(expr: &Expr, domain: &Domain) -> Option<SignFact> {
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let target = UniPoly::from_expr(expr, &var).ok()??;
    if target.degree() != Some(1) {
        return None;
    }
    let (m, b) = (target.coeff(1), target.coeff(0));
    let (lo, hi) = collect_var_bounds(&var, domain);
    let eval_at = |x: &Rat| m.checked_mul(x).and_then(|mx| mx.checked_add(&b)).ok();
    if m.is_positive() {
        if lo
            .as_ref()
            .and_then(eval_at)
            .is_some_and(|v| !v.is_negative())
        {
            return Some(SignFact::NonNeg);
        }
        if hi
            .as_ref()
            .and_then(eval_at)
            .is_some_and(|v| !v.is_positive())
        {
            return Some(SignFact::NonPos);
        }
    } else {
        if lo
            .as_ref()
            .and_then(eval_at)
            .is_some_and(|v| !v.is_positive())
        {
            return Some(SignFact::NonPos);
        }
        if hi
            .as_ref()
            .and_then(eval_at)
            .is_some_and(|v| !v.is_negative())
        {
            return Some(SignFact::NonNeg);
        }
    }
    None
}

fn collect_var_bounds(var: &crate::ast::SymbolId, domain: &Domain) -> (Option<Rat>, Option<Rat>) {
    let (mut lo, mut hi): (Option<Rat>, Option<Rat>) = (None, None);
    for c in &domain.constraints {
        let (e, want_ge) = match c {
            Constraint::Positive(e) | Constraint::NonNegative(e) => (e, true),
            Constraint::Negative(e) => (e, false),
            _ => continue,
        };
        let Ok(Some(p)) = UniPoly::from_expr(e, var) else {
            continue;
        };
        if p.degree() != Some(1) {
            continue;
        }
        let (a, d) = (p.coeff(1), p.coeff(0));
        let Ok(bound) = Rat::zero()
            .checked_sub(&d)
            .and_then(|nd| nd.checked_div(&a))
        else {
            continue;
        };
        if want_ge == a.is_positive() {
            lo = Some(lo.map_or(bound.clone(), |prev| prev.max(bound)));
        } else {
            hi = Some(hi.map_or(bound.clone(), |prev| prev.min(bound)));
        }
    }
    (lo, hi)
}

/// Factors an exact 1-variable rational quadratic perfect square `A*u^2 + B*u + C = (p*u + q)^2`.
pub(super) fn perfect_square_root(expr: &Expr) -> Option<Expr> {
    let syms = expr.free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let var = syms.into_iter().next()?;
    let poly = UniPoly::from_expr(expr, &var).ok()??;
    if poly.degree() != Some(2) {
        return None;
    }
    let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    if !a.is_positive() || c.is_negative() {
        return None;
    }
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &Rat::from_i64(4)
                .checked_mul(&a)
                .ok()?
                .checked_mul(&c)
                .ok()?,
        )
        .ok()?;
    if !disc.is_zero() {
        return None;
    }
    let sa = crate::canon::surd::QuadSurd::from_sqrt_rat(&a).ok()?;
    let sc = crate::canon::surd::QuadSurd::from_sqrt_rat(&c).ok()?;
    if !sa.b().is_zero() || !sc.b().is_zero() {
        return None;
    }
    let q = if b.is_negative() {
        Rat::zero().checked_sub(sc.a()).ok()?
    } else {
        sc.a().clone()
    };
    Some(
        UniPoly::from_coeffs(vec![q, sa.a().clone()])
            .ok()?
            .to_expr(&var),
    )
}

/// Splits a positive integer `v` into `(out^deg, rem)` for small primes `<= 97`.
pub(super) fn split_int_nth_power(mut v: i64, deg: i64) -> (i64, i64) {
    let (mut out, mut rem, mut p) = (1i64, 1i64, 2i64);
    while p * p <= v && p <= 97 {
        let mut cnt = 0i64;
        while v % p == 0 {
            v /= p;
            cnt += 1;
        }
        for _ in 0..(cnt / deg) {
            out = out.saturating_mul(p);
        }
        for _ in 0..(cnt % deg) {
            rem = rem.saturating_mul(p);
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if v > 1 {
        rem = rem.saturating_mul(v);
    }
    (out, rem)
}
