//! Exact radical arithmetic, Sylvester resultants, and critical-point tools
//! for 1D parametric quadratic/polynomial/rational solving.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ir::{BiPoly, RadicalNum};

/// Exact sign of `a + b * sqrt(r)` where `a, b, r` share a `QuadSurd` field and `r >= 0`.
pub(super) fn sign_one_sqrt(a: &QuadSurd, b: &QuadSurd, r: &QuadSurd) -> Option<Ordering> {
    let rs = r.sign_real().ok()?;
    if rs == Ordering::Less {
        return None;
    }
    if b.is_zero() || rs == Ordering::Equal {
        return a.sign_real().ok();
    }
    let sa = a.sign_real().ok()?;
    let sb = b.sign_real().ok()?;
    if sa == Ordering::Equal || sa == sb {
        return Some(sb);
    }
    let a2 = a.checked_mul(a).ok()?;
    let b2r = b.checked_mul(b).ok()?.checked_mul(r).ok()?;
    let diff = a2.checked_sub(&b2r).ok()?.sign_real().ok()?;
    Some(match diff {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sa,
        Ordering::Less => sb,
    })
}

/// Exact sign of `y * sqrt(d1) + z * sqrt(d2)` for `d1, d2 >= 0` in one `QuadSurd` field.
fn sign_two_sqrts(y: &QuadSurd, d1: &QuadSurd, z: &QuadSurd, d2: &QuadSurd) -> Option<Ordering> {
    let s1 = d1.sign_real().ok()?;
    let s2 = d2.sign_real().ok()?;
    if s1 == Ordering::Less || s2 == Ordering::Less {
        return None;
    }
    let sy = if s1 == Ordering::Equal {
        Ordering::Equal
    } else {
        y.sign_real().ok()?
    };
    let sz = if s2 == Ordering::Equal {
        Ordering::Equal
    } else {
        z.sign_real().ok()?
    };
    if sy == Ordering::Equal {
        return Some(sz);
    }
    if sz == Ordering::Equal || sy == sz {
        return Some(sy);
    }
    let lhs = y.checked_mul(y).ok()?.checked_mul(d1).ok()?;
    let rhs = z.checked_mul(z).ok()?.checked_mul(d2).ok()?;
    let cmp = lhs.checked_sub(&rhs).ok()?.sign_real().ok()?;
    Some(match cmp {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sy,
        Ordering::Less => sz,
    })
}

/// Exact real ordering of two `RadicalNum` values sharing a `QuadSurd` base field.
pub(super) fn cmp_radical(lhs: &RadicalNum, rhs: &RadicalNum) -> Option<Ordering> {
    let x = lhs.base.checked_sub(&rhs.base).ok()?;
    let y = lhs.coeff.clone();
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let z = rhs.coeff.checked_mul(&neg_one).ok()?;
    if z.is_zero() || rhs.rad.is_zero() {
        return sign_one_sqrt(&x, &y, &lhs.rad);
    }
    if y.is_zero() || lhs.rad.is_zero() {
        return sign_one_sqrt(&x, &z, &rhs.rad);
    }
    if lhs.rad == rhs.rad {
        let sum_c = y.checked_add(&z).ok()?;
        return sign_one_sqrt(&x, &sum_c, &lhs.rad);
    }
    let su = sign_two_sqrts(&y, &lhs.rad, &z, &rhs.rad)?;
    if su == Ordering::Equal {
        return x.sign_real().ok();
    }
    let sx = x.sign_real().ok()?;
    if sx == Ordering::Equal || sx == su {
        return Some(su);
    }
    let y2d1 = y.checked_mul(&y).ok()?.checked_mul(&lhs.rad).ok()?;
    let z2d2 = z.checked_mul(&z).ok()?.checked_mul(&rhs.rad).ok()?;
    let x2 = x.checked_mul(&x).ok()?;
    let p_part = y2d1.checked_add(&z2d2).ok()?.checked_sub(&x2).ok()?;
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    let q_part = two.checked_mul(&y).ok()?.checked_mul(&z).ok()?;
    let r_part = lhs.rad.checked_mul(&rhs.rad).ok()?;
    let cmp = sign_one_sqrt(&p_part, &q_part, &r_part)?;
    Some(match cmp {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => su,
        Ordering::Less => sx,
    })
}

/// Evaluates `a + b*sqrt(r)` at a polynomial `c_0 + c_1 x + c_2 x^2` -> `(A, B)` for `A + B*sqrt(r)`.
pub(super) fn eval_poly_at_rad(
    coeffs: &[QuadSurd],
    x: &RadicalNum,
) -> Option<(QuadSurd, QuadSurd)> {
    let mut acc_a = QuadSurd::from_rat(&Rat::zero());
    let mut acc_b = QuadSurd::from_rat(&Rat::zero());
    for c in coeffs.iter().rev() {
        let next_a = acc_a
            .checked_mul(&x.base)
            .ok()?
            .checked_add(&acc_b.checked_mul(&x.coeff).ok()?.checked_mul(&x.rad).ok()?)
            .ok()?
            .checked_add(c)
            .ok()?;
        let next_b = acc_a
            .checked_mul(&x.coeff)
            .ok()?
            .checked_add(&acc_b.checked_mul(&x.base).ok()?)
            .ok()?;
        acc_a = next_a;
        acc_b = next_b;
    }
    Some((acc_a, acc_b))
}

/// Evaluates a rational quotient `N(x) / D(x)` at a `RadicalNum`, returning a `RadicalNum`.
pub(super) fn eval_rat_at_rad(
    num: &[QuadSurd],
    den: &[QuadSurd],
    x: &RadicalNum,
) -> Option<RadicalNum> {
    let (na, nb) = eval_poly_at_rad(num, x)?;
    let (da, db) = eval_poly_at_rad(den, x)?;
    if db.is_zero() {
        if da.is_zero() {
            return None;
        }
        return RadicalNum::new(
            na.checked_div(&da).ok()?,
            nb.checked_div(&da).ok()?,
            x.rad.clone(),
        );
    }
    let norm = da
        .checked_mul(&da)
        .ok()?
        .checked_sub(&db.checked_mul(&db).ok()?.checked_mul(&x.rad).ok()?)
        .ok()?;
    if norm.is_zero() {
        return None;
    }
    let a = na
        .checked_mul(&da)
        .ok()?
        .checked_sub(&nb.checked_mul(&db).ok()?.checked_mul(&x.rad).ok()?)
        .ok()?
        .checked_div(&norm)
        .ok()?;
    let b = nb
        .checked_mul(&da)
        .ok()?
        .checked_sub(&na.checked_mul(&db).ok()?)
        .ok()?
        .checked_div(&norm)
        .ok()?;
    RadicalNum::new(a, b, x.rad.clone())
}

/// Exact sign of polynomial `coeffs` evaluated at `x: RadicalNum`.
pub(super) fn sign_poly_at_rad(coeffs: &[QuadSurd], x: &RadicalNum) -> Option<Ordering> {
    let (a, b) = eval_poly_at_rad(coeffs, x)?;
    sign_one_sqrt(&a, &b, &x.rad)
}

/// Evaluates each coefficient of `BiPoly` at `p_val`, trimming trailing zeros.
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

/// Substitutes `x = x_of_p` into `BiPoly`, yielding a `UniPoly` in `param`.
pub(super) fn eval_bipoly_at_x_poly(bp: &BiPoly, x_of_p: &UniPoly) -> Option<UniPoly> {
    let mut acc = UniPoly::zero();
    for c in bp.coeffs.iter().rev() {
        acc = acc.checked_mul(x_of_p).ok()?.checked_add(c).ok()?;
    }
    Some(acc)
}

/// Discriminant `B(p)^2 - 4 A(p) C(p)` of a degree `<= 2` `BiPoly`.
pub(super) fn bipoly_disc_quad(bp: &BiPoly) -> Option<UniPoly> {
    if bp.deg_x().unwrap_or(0) > 2 {
        return None;
    }
    let a = bp.coeff(2);
    let b = bp.coeff(1);
    let c = bp.coeff(0);
    let b2 = b.checked_mul(&b).ok()?;
    let four_ac = a
        .checked_mul(&c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    b2.checked_sub(&four_ac).ok()
}

/// Exact resultant `Res_x(p, q)` in `Q[param]` for polynomials with `deg_x <= 2`.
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
    let sq = c0.checked_mul(&c0).ok()?;
    let cross = c1.checked_mul(&c2).ok()?;
    sq.checked_sub(&cross).ok()
}

/// Computes `W(x) = N'(x) D(x) - N(x) D'(x)` for `deg_x(N), deg_x(D) <= 2` (`deg_x(W) <= 2`).
pub(super) fn wronskian_deg2(num: &BiPoly, den: &BiPoly) -> Option<BiPoly> {
    if num.deg_x().unwrap_or(0) > 2 || den.deg_x().unwrap_or(0) > 2 {
        return None;
    }
    let (n2, n1, n0) = (num.coeff(2), num.coeff(1), num.coeff(0));
    let (d2, d1, d0) = (den.coeff(2), den.coeff(1), den.coeff(0));
    let w2 = n2
        .checked_mul(&d1)
        .ok()?
        .checked_sub(&n1.checked_mul(&d2).ok()?)
        .ok()?;
    let w1 = n2
        .checked_mul(&d0)
        .ok()?
        .checked_sub(&n0.checked_mul(&d2).ok()?)
        .ok()?
        .checked_scale(&Rat::from_i64(2))
        .ok()?;
    let w0 = n1
        .checked_mul(&d0)
        .ok()?
        .checked_sub(&n0.checked_mul(&d1).ok()?)
        .ok()?;
    Some(BiPoly::from_coeffs(vec![w0, w1, w2]))
}

/// Checks if `op` holds for ordering `ord`.
pub(super) fn rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

/// Exact certified real roots of `poly` as `QuadSurd`s (returns `None` if any real root is non-surd).
pub(super) fn certified_poly_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let roots = super::super::ineq_extra::roots_of(poly).ok()?;
    let expected = crate::verify::sturm_real_root_count(poly).ok()?;
    let sorted = super::super::ineq_extra::sorted_roots(roots).ok()?;
    (sorted.len() == expected).then_some(sorted)
}

/// Exact rational sample strictly between `lo` and `hi` (`lo < hi`).
pub(super) fn sample_between_surds(lo: &QuadSurd, hi: &QuadSurd) -> Option<QuadSurd> {
    let two = QuadSurd::from_rat(&Rat::from_i64(2));
    if let Ok(sum) = lo.checked_add(hi)
        && let Ok(mid) = sum.checked_div(&two)
        && mid.cmp_real(lo).ok() == Some(Ordering::Greater)
        && mid.cmp_real(hi).ok() == Some(Ordering::Less)
    {
        return Some(mid);
    }
    let mut a = Rat::from_i64(-1);
    let mut b = Rat::from_i64(1);
    while QuadSurd::from_rat(&a).cmp_real(lo).ok()? != Ordering::Less {
        a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    while QuadSurd::from_rat(&b).cmp_real(hi).ok()? != Ordering::Greater {
        b = b.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let half = Rat::from_i64(2);
    for _ in 0..96 {
        let mid = a.checked_add(&b).ok()?.checked_div(&half).ok()?;
        let cand = QuadSurd::from_rat(&mid);
        match (cand.cmp_real(lo).ok()?, cand.cmp_real(hi).ok()?) {
            (Ordering::Greater, Ordering::Less) => return Some(cand),
            (Ordering::Less | Ordering::Equal, _) => a = mid,
            (_, Ordering::Greater | Ordering::Equal) => b = mid,
        }
    }
    None
}

/// Exact sample strictly below `first` and strictly above `last`.
pub(super) fn outer_samples(crit: &[QuadSurd]) -> Option<Vec<QuadSurd>> {
    let Some(first) = crit.first() else {
        return Some(vec![QuadSurd::from_rat(&Rat::zero())]);
    };
    let last = crit.last().unwrap_or(first);
    let one = QuadSurd::from_rat(&Rat::one());
    let mut out = Vec::with_capacity(crit.len() + 1);
    let mut below = Rat::from_i64(-1);
    while QuadSurd::from_rat(&below).cmp_real(first).ok()? != Ordering::Less {
        below = below.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    let _ = &one;
    out.push(QuadSurd::from_rat(&below));
    for pair in crit.windows(2) {
        out.push(sample_between_surds(&pair[0], &pair[1])?);
    }
    let mut above = Rat::from_i64(1);
    while QuadSurd::from_rat(&above).cmp_real(last).ok()? != Ordering::Greater {
        above = above.checked_mul(&Rat::from_i64(2)).ok()?;
    }
    out.push(QuadSurd::from_rat(&above));
    Some(out)
}
