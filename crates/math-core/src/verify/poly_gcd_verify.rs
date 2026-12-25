//! Independent TCB verifier for multivariate polynomial GCD and LCM over `Z[x_1, ..., x_n]`.
//!
//! Zero solver imports: checks exact integral divisibility and cofactor
//! coprimality (`gcd(p_i / g) = 1` for GCD, `gcd(L / p_i) = 1` for LCM).

#![forbid(unsafe_code)]

use crate::ast::{Confidence, Expr, FuncKind, Step, VerifyFailure};
use crate::poly::{MultiPoly, mgcd};

/// Verifies `gcd(p_1, ..., p_k) = g` or `lcm(p_1, ..., p_k) = L` over `Z[x_1, ..., x_n]`.
pub(super) fn check_poly_gcd_lcm(step: &Step) -> Result<Confidence, VerifyFailure> {
    let (is_gcd, args) = match &step.before {
        Expr::Func(FuncKind::Gcd, args) if args.len() >= 2 => (true, args.as_slice()),
        Expr::Func(FuncKind::Lcm, args) if args.len() >= 2 => (false, args.as_slice()),
        _ => return Err(VerifyFailure::NumberTheoryMismatch),
    };
    let mut polys = Vec::with_capacity(args.len());
    for arg in args {
        let poly = parse_nonzero_int_poly(arg)?;
        polys.push(poly);
    }
    let claimed = parse_nonzero_int_poly(&step.after)?;
    let normalized =
        mgcd::normalize_sign(&claimed).map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    if claimed != normalized {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    if is_gcd {
        verify_gcd(&polys, &claimed)
    } else {
        verify_lcm(&polys, &claimed)
    }
}

fn verify_gcd(polys: &[MultiPoly], g: &MultiPoly) -> Result<Confidence, VerifyFailure> {
    let mut quotients = Vec::with_capacity(polys.len());
    for p in polys {
        let Some(q) = p
            .exact_div_by(g)
            .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        else {
            return Err(VerifyFailure::NumberTheoryMismatch);
        };
        if !mgcd::is_integral_poly(&q) {
            return Err(VerifyFailure::NumberTheoryMismatch);
        }
        let recomposed = q
            .checked_mul(g)
            .map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
        if recomposed != *p {
            return Err(VerifyFailure::NumberTheoryMismatch);
        }
        quotients.push(q);
    }
    let cofactor_gcd =
        mgcd::poly_gcd_many(&quotients).map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    if cofactor_gcd == MultiPoly::one() {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NumberTheoryMismatch)
    }
}

fn verify_lcm(polys: &[MultiPoly], l: &MultiPoly) -> Result<Confidence, VerifyFailure> {
    let mut cofactors = Vec::with_capacity(polys.len());
    for p in polys {
        let Some(c) = l
            .exact_div_by(p)
            .map_err(|_| VerifyFailure::NumberTheoryMismatch)?
        else {
            return Err(VerifyFailure::NumberTheoryMismatch);
        };
        if !mgcd::is_integral_poly(&c) {
            return Err(VerifyFailure::NumberTheoryMismatch);
        }
        let recomposed = c
            .checked_mul(p)
            .map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
        if recomposed != *l {
            return Err(VerifyFailure::NumberTheoryMismatch);
        }
        cofactors.push(c);
    }
    let cofactor_gcd =
        mgcd::poly_gcd_many(&cofactors).map_err(|_| VerifyFailure::NumberTheoryMismatch)?;
    if cofactor_gcd == MultiPoly::one() {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::NumberTheoryMismatch)
    }
}

fn parse_nonzero_int_poly(expr: &Expr) -> Result<MultiPoly, VerifyFailure> {
    let Some(poly) = MultiPoly::from_expr(expr).map_err(|_| VerifyFailure::NumberTheoryMismatch)?
    else {
        return Err(VerifyFailure::NumberTheoryMismatch);
    };
    if poly.is_zero() || !mgcd::is_integral_poly(&poly) {
        return Err(VerifyFailure::NumberTheoryMismatch);
    }
    Ok(poly)
}
