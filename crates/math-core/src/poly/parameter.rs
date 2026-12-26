//! Polynomial primitives for algebraic boundaries with a real parameter.
use super::UniPoly;
use crate::num::Rat;

/// Checks if a univariate polynomial `p(a)` equals `q(a)^2` (with rational sqrt lead).
pub(crate) fn perfect_square_unipoly(poly: &UniPoly) -> Option<UniPoly> {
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

/// Save a nonconstant polynomial once up to a nonzero scalar factor.
/// Keep the original when monic normalization would exceed a numeric budget.
pub(crate) fn add_cut(out: &mut Vec<UniPoly>, poly: UniPoly) {
    if poly.degree().is_some_and(|d| d > 0) {
        let cut = poly.monic().unwrap_or(poly);
        if !out.contains(&cut) {
            out.push(cut);
        }
    }
}

/// Linear factors in x on cells where the leading coefficient is nonzero.
/// 4 A P(x) = (2 A x + B - sqrt(D)) (2 A x + B + sqrt(D)).
pub(crate) fn linear_factors(coeffs: &[UniPoly]) -> Option<Vec<[UniPoly; 2]>> {
    match coeffs {
        [] | [_] => Some(Vec::new()),
        [b, a] => Some(vec![[b.clone(), a.clone()]]),
        [c, b, a] => {
            let two_a = a.checked_scale(&Rat::from_i64(2)).ok()?;
            let ac4 = a
                .checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?;
            let disc = b.checked_mul(b).ok()?.checked_sub(&ac4).ok()?;
            let d = perfect_square_unipoly(&disc)?;
            Some(vec![
                [b.checked_sub(&d).ok()?, two_a.clone()],
                [b.checked_add(&d).ok()?, two_a],
            ])
        }
        _ => None,
    }
}
