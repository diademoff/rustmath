//! Independent TCB exact radical algebra, Sylvester resultants, perfect-square
//! polynomial checks, and Sturm-certified real root extraction.
//!
//! Strict TCB boundary: zero `engine`, `canon::canon`, or `poly::factor` imports.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::RelOp;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{interval_roots, sturm};
use super::ir::{VBiPoly, VRadical};

/// Exact sign of `a + b * sqrt(r)` over one `Q(sqrt(d))` field with `r >= 0`.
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

/// Exact real ordering of two `VRadical` numbers sharing a `QuadSurd` base field.
pub(super) fn cmp_vrad(lhs: &VRadical, rhs: &VRadical) -> Option<Ordering> {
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
        return sign_one_sqrt(&x, &y.checked_add(&z).ok()?, &lhs.rad);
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
    let q_part = QuadSurd::from_rat(&Rat::from_i64(2))
        .checked_mul(&y)
        .ok()?
        .checked_mul(&z)
        .ok()?;
    let r_part = lhs.rad.checked_mul(&rhs.rad).ok()?;
    Some(match sign_one_sqrt(&p_part, &q_part, &r_part)? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => su,
        Ordering::Less => sx,
    })
}

pub(super) fn eval_poly_at_vrad(coeffs: &[QuadSurd], x: &VRadical) -> Option<(QuadSurd, QuadSurd)> {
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

pub(super) fn eval_rat_at_vrad(
    num: &[QuadSurd],
    den: &[QuadSurd],
    x: &VRadical,
) -> Option<VRadical> {
    let (na, nb) = eval_poly_at_vrad(num, x)?;
    let (da, db) = eval_poly_at_vrad(den, x)?;
    if db.is_zero() {
        if da.is_zero() {
            return None;
        }
        return VRadical::new(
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
    VRadical::new(a, b, x.rad.clone())
}

pub(super) fn sign_poly_at_vrad(coeffs: &[QuadSurd], x: &VRadical) -> Option<Ordering> {
    let (a, b) = eval_poly_at_vrad(coeffs, x)?;
    sign_one_sqrt(&a, &b, &x.rad)
}

pub(super) fn eval_bipoly_param(bp: &VBiPoly, p_val: &QuadSurd) -> Option<Vec<QuadSurd>> {
    let mut out = Vec::with_capacity(bp.coeffs.len());
    for c in &bp.coeffs {
        out.push(c.eval_surd(p_val).ok()?);
    }
    while out.last().is_some_and(QuadSurd::is_zero) {
        out.pop();
    }
    Some(out)
}

pub(super) fn eval_bipoly_at_x_poly(bp: &VBiPoly, x_of_p: &UniPoly) -> Option<UniPoly> {
    let mut acc = UniPoly::zero();
    for c in bp.coeffs.iter().rev() {
        acc = acc.checked_mul(x_of_p).ok()?.checked_add(c).ok()?;
    }
    Some(acc)
}

pub(super) fn bipoly_disc_quad(bp: &VBiPoly) -> Option<UniPoly> {
    if bp.deg_x().unwrap_or(0) > 2 {
        return None;
    }
    let (a, b, c) = (bp.coeff(2), bp.coeff(1), bp.coeff(0));
    let b2 = b.checked_mul(&b).ok()?;
    let four_ac = a
        .checked_mul(&c)
        .ok()?
        .checked_scale(&Rat::from_i64(4))
        .ok()?;
    b2.checked_sub(&four_ac).ok()
}

pub(super) fn bipoly_resultant_deg2(p: &VBiPoly, q: &VBiPoly) -> Option<UniPoly> {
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

pub(super) fn wronskian_deg2(num: &VBiPoly, den: &VBiPoly) -> Option<VBiPoly> {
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
    Some(VBiPoly::from_coeffs(vec![w0, w1, w2]))
}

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

/// Independent Sturm-certified real roots of `poly` as `QuadSurd`s.
pub(super) fn certified_tcb_roots(poly: &UniPoly) -> Option<Vec<QuadSurd>> {
    if poly.degree().is_none_or(|d| d == 0) {
        return Some(Vec::new());
    }
    let expected = sturm::real_root_count(poly).ok()?;
    if expected == 0 {
        return Some(Vec::new());
    }
    let roots = interval_roots::roots_of(poly)?;
    let sorted = interval_roots::sorted_critical(roots)?;
    (sorted.len() == expected).then_some(sorted)
}

/// Independent TCB exact polynomial square root `Q` such that `Q^2 == poly` (no `poly::factor`).
pub(super) fn exact_poly_sqrt_tcb(poly: &MultiPoly) -> Option<MultiPoly> {
    if poly.is_zero() {
        return Some(MultiPoly::zero());
    }
    if let Some(c) = poly.as_constant() {
        if c.is_negative() {
            return None;
        }
        return Some(MultiPoly::constant(c.checked_exact_sqrt().ok()??));
    }
    let syms = poly.to_expr().free_symbols();
    if syms.len() != 1 {
        return None;
    }
    let sym = syms.into_iter().next()?;
    let uni = UniPoly::from_expr(&poly.to_expr(), &sym).ok()??;
    let deg = uni.degree()?;
    if deg % 2 != 0 || deg > 4 {
        return None;
    }
    let half = deg / 2;
    let lead = uni.leading_coeff()?;
    if !lead.is_positive() {
        return None;
    }
    let q_lead = lead.checked_exact_sqrt().ok()??;
    let two_lead = q_lead.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut q_coeffs = vec![Rat::zero(); half + 1];
    q_coeffs[half] = q_lead;
    for step in 1..=half {
        let idx = half - step;
        let target_deg = half + idx;
        let mut sum = Rat::zero();
        for j in (idx + 1)..half {
            let k = target_deg - j;
            if k < half {
                let prod = q_coeffs[j].checked_mul(&q_coeffs[k]).ok()?;
                sum = sum.checked_add(&prod).ok()?;
            }
        }
        let rem = uni.coeff(target_deg).checked_sub(&sum).ok()?;
        q_coeffs[idx] = rem.checked_div(&two_lead).ok()?;
    }
    let q_uni = UniPoly::from_coeffs(q_coeffs).ok()?;
    if q_uni.checked_mul(&q_uni).ok()? != uni {
        return None;
    }
    MultiPoly::from_expr(&q_uni.to_expr(&sym)).ok()?
}
