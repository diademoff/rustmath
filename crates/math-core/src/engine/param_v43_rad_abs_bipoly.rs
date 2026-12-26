//! Bivariate polynomial arithmetic, evaluation and discriminants.
#![forbid(unsafe_code)]

use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ir::BiPoly;

/// Adds two bivariate polynomials in `(x, param)`.
pub(super) fn bipoly_add(a: &BiPoly, b: &BiPoly) -> Option<BiPoly> {
    let n = a.coeffs.len().max(b.coeffs.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(a.coeff(i).checked_add(&b.coeff(i)).ok()?);
    }
    Some(BiPoly::from_coeffs(out))
}

/// Subtracts two bivariate polynomials in `(x, param)`.
pub(super) fn bipoly_sub(a: &BiPoly, b: &BiPoly) -> Option<BiPoly> {
    let n = a.coeffs.len().max(b.coeffs.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(a.coeff(i).checked_sub(&b.coeff(i)).ok()?);
    }
    Some(BiPoly::from_coeffs(out))
}

/// Multiplies two bivariate polynomials up to degree 4 in `x`.
pub(super) fn bipoly_mul(a: &BiPoly, b: &BiPoly) -> Option<BiPoly> {
    let (Some(da), Some(db)) = (a.deg_x(), b.deg_x()) else {
        return Some(BiPoly::zero());
    };
    if da + db > 4 {
        return None;
    }
    let mut out = vec![UniPoly::zero(); da + db + 1];
    for (i, ca) in a.coeffs.iter().enumerate() {
        for (j, cb) in b.coeffs.iter().enumerate() {
            let prod = ca.checked_mul(cb).ok()?;
            out[i + j] = out[i + j].checked_add(&prod).ok()?;
        }
    }
    Some(BiPoly::from_coeffs(out))
}

/// Evaluates `BiPoly` at `x = x_of_p(param)` -> `UniPoly` in `param`.
pub(super) fn bipoly_eval_x(bp: &BiPoly, x_of_p: &UniPoly) -> Option<UniPoly> {
    let mut acc = UniPoly::zero();
    for c in bp.coeffs.iter().rev() {
        acc = acc.checked_mul(x_of_p).ok()?.checked_add(c).ok()?;
    }
    Some(acc)
}

/// Evaluates each coefficient of `BiPoly` at `p_val` -> trimmed `Vec<QuadSurd>`.
pub(super) fn eval_bipoly_param(bp: &BiPoly, p_val: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let mut out = Vec::with_capacity(bp.coeffs.len());
    for c in &bp.coeffs {
        out.push(c.eval_surd(p_val).ok()?);
    }
    while out.last().is_some_and(QuadSurd::is_zero) {
        out.pop();
    }
    Some(out)
}

/// Discriminant `B(p)^2 - 4 A(p) C(p)` of a degree `<= 2` `BiPoly`.
pub(super) fn bipoly_disc_quad(bp: &BiPoly) -> Option<UniPoly> {
    if bp.deg_x().unwrap_or(0) > 2 {
        return None;
    }
    let (a, b, c) = (bp.coeff(2), bp.coeff(1), bp.coeff(0));
    let four_ac = a
        .checked_mul(&c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()
}
