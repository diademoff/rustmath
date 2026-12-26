//! Bivariate polynomial (`BiPoly`) arithmetic, evaluation, discriminant,
//! Sylvester resultant, and exact univariate perfect-square test.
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

/// Exact resultant `Res_x(p, q)` in `Q[param]` for `deg_x <= 2`.
pub(super) fn bipoly_resultant_deg2(p: &BiPoly, q: &BiPoly) -> Option<UniPoly> {
    let (dp, dq) = (p.deg_x()?, q.deg_x()?);
    if dp == 0 || dq == 0 {
        return Some(UniPoly::one());
    }
    if dp > 2 || dq > 2 {
        return None;
    }
    if dp == 1 && dq == 1 {
        let t1 = p.coeff(1).checked_mul(&q.coeff(0)).ok()?;
        let t2 = p.coeff(0).checked_mul(&q.coeff(1)).ok()?;
        return t1.checked_sub(&t2).ok();
    }
    if dp == 1 {
        let (a1, a0) = (p.coeff(1), p.coeff(0));
        let t0 = q.coeff(2).checked_mul(&a0).ok()?.checked_mul(&a0).ok()?;
        let t1 = q.coeff(1).checked_mul(&a0).ok()?.checked_mul(&a1).ok()?;
        let t2 = q.coeff(0).checked_mul(&a1).ok()?.checked_mul(&a1).ok()?;
        return t0.checked_sub(&t1).ok()?.checked_add(&t2).ok();
    }
    if dq == 1 {
        return bipoly_resultant_deg2(q, p);
    }
    let (a2, a1, a0) = (p.coeff(2), p.coeff(1), p.coeff(0));
    let (b2, b1, b0) = (q.coeff(2), q.coeff(1), q.coeff(0));
    let c0 = a2
        .checked_mul(&b0)
        .ok()?
        .checked_sub(&a0.checked_mul(&b2).ok()?)
        .ok()?;
    let c1 = a2
        .checked_mul(&b1)
        .ok()?
        .checked_sub(&a1.checked_mul(&b2).ok()?)
        .ok()?;
    let c2 = a1
        .checked_mul(&b0)
        .ok()?
        .checked_sub(&a0.checked_mul(&b1).ok()?)
        .ok()?;
    c0.checked_mul(&c0)
        .ok()?
        .checked_sub(&c1.checked_mul(&c2).ok()?)
        .ok()
}

/// Checks if a univariate polynomial `p(a)` equals `q(a)^2` (with rational sqrt lead).
pub(super) fn perfect_square_unipoly(poly: &UniPoly) -> Option<UniPoly> {
    if poly.is_zero() {
        return Some(UniPoly::zero());
    }
    let deg = poly.degree()?;
    if deg % 2 != 0 {
        return None;
    }
    let lead = poly.coeff(deg);
    if lead.is_negative() {
        return None;
    }
    let sqrt_lead = lead.checked_exact_sqrt().ok()??;
    if deg == 0 {
        return Some(UniPoly::constant(sqrt_lead));
    }
    let monic = poly.monic().ok()?;
    let half = deg / 2;
    let mut root = vec![Rat::zero(); half + 1];
    root[half] = Rat::one();
    let two = Rat::from_i64(2);
    for k in (0..half).rev() {
        let mut sum = Rat::zero();
        for i in (k + 1)..half {
            sum = sum
                .checked_add(&root[i].checked_mul(&root[half + k - i]).ok()?)
                .ok()?;
        }
        root[k] = monic
            .coeff(half + k)
            .checked_sub(&sum)
            .ok()?
            .checked_div(&two)
            .ok()?;
    }
    let q = UniPoly::from_coeffs(root).ok()?;
    if q.checked_mul(&q).ok()? != monic {
        return None;
    }
    q.checked_scale(&sqrt_lead).ok()
}
