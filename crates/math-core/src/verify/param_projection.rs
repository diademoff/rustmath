//! Independent boundary checks by eliminating the leading power of x.
use crate::poly::UniPoly as P;

/// For Lx + M = 0 test L² P(-M/L). Dropped degrees and repeated
/// roots are checked independently by the caller.
fn at_linear_root(p: &[P], l: &P, m: &P) -> Option<P> {
    let [c, b, a] = p else { return None };
    let square = m.checked_mul(m).ok()?;
    let linear = b.checked_mul(m).ok()?;
    let tail = c.checked_mul(l).ok()?.checked_sub(&linear).ok()?;
    a.checked_mul(&square)
        .ok()?
        .checked_add(&l.checked_mul(&tail).ok()?)
        .ok()
}

pub(super) fn intersection_cut(p: &[P], q: &[P]) -> Option<P> {
    let eliminate = |a: &P, b: &P, c: &P, d: &P| {
        a.checked_mul(b)
            .ok()?
            .checked_sub(&c.checked_mul(d).ok()?)
            .ok()
    };
    match (p, q) {
        ([] | [_], _) | (_, [] | [_]) => Some(P::one()),
        ([b, a], [d, c]) => eliminate(b, c, a, d),
        ([m, l], [_, _, _]) => at_linear_root(q, l, m),
        ([_, _, _], [m, l]) => at_linear_root(p, l, m),
        ([c, b, a], [f, e, d]) => {
            let l = eliminate(a, e, d, b)?;
            let m = eliminate(a, f, d, c)?;
            if l.is_zero() {
                return Some(m);
            }
            let r = at_linear_root(p, &l, &m)?;
            // When the line itself gives a common root identically, only
            // its degeneration can allow the two quadratics to coincide.
            if r.is_zero() {
                return Some(l);
            }
            let (cut, remainder) = r.checked_div_rem(a).ok()?;
            remainder.is_zero().then_some(cut)
        }
        _ => None,
    }
}
