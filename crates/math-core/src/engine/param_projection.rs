//! Critical parameters where independent moving polynomial boundaries meet.
use crate::poly::UniPoly as P;

fn det(a: &P, b: &P, c: &P, d: &P) -> Option<P> {
    a.checked_mul(d)
        .ok()?
        .checked_sub(&b.checked_mul(c).ok()?)
        .ok()
}

/// Coefficients are in ascending powers of x. Degree changes and multiple
/// roots of one polynomial are already cuts in the calling decomposition.
pub(super) fn intersection_cut(p: &[P], q: &[P]) -> Option<P> {
    match (p, q) {
        ([] | [_], _) | (_, [] | [_]) => Some(P::one()),
        ([b, a], [d, c]) => det(a, b, c, d),
        ([e, d], [c, b, a]) | ([c, b, a], [e, d]) => {
            // d² P(-e/d), with no division by a parameter polynomial.
            let ae_bd = det(a, b, d, e)?;
            ae_bd
                .checked_mul(e)
                .ok()?
                .checked_add(&c.checked_mul(d).ok()?.checked_mul(d).ok()?)
                .ok()
        }
        ([c, b, a], [f, e, d]) => {
            let af_cd = det(a, c, d, f)?;
            let ae_bd = det(a, b, d, e)?;
            let bf_ce = det(b, c, e, f)?;
            let resultant = det(&af_cd, &ae_bd, &bf_ce, &af_cd)?;
            // A persistent common root kills the resultant. With nonzero
            // leading coefficients the other roots meet exactly when the
            // normalized linear coefficients agree (Vieta's sum).
            Some(if resultant.is_zero() {
                ae_bd
            } else {
                resultant
            })
        }
        _ => None,
    }
}
