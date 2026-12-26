//! Independent TCB radical arithmetic, bivariate polynomials, and certified
//! Sturm root extraction for `param_v43_sys_deriv_verify`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{exact_eval, interval_roots, sturm};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VRad {
    pub(super) base: QuadSurd,
    pub(super) coeff: QuadSurd,
    pub(super) rad: QuadSurd,
}

impl VRad {
    pub(super) fn from_surd(value: QuadSurd) -> Self {
        Self {
            base: value,
            coeff: QuadSurd::from_rat(&Rat::zero()),
            rad: QuadSurd::from_rat(&Rat::one()),
        }
    }

    pub(super) fn from_rat(value: &Rat) -> Self {
        Self::from_surd(QuadSurd::from_rat(value))
    }

    pub(super) fn new(base: QuadSurd, coeff: QuadSurd, rad: QuadSurd) -> Option<Self> {
        let rs = rad.sign_real().ok()?;
        if rs == Ordering::Less {
            return None;
        }
        if coeff.is_zero() || rs == Ordering::Equal {
            return Some(Self::from_surd(base));
        }
        if rad.b().is_zero() && rad.a().is_one() {
            return Some(Self::from_surd(base.checked_add(&coeff).ok()?));
        }
        Some(Self { base, coeff, rad })
    }

    pub(super) fn as_surd(&self) -> Option<QuadSurd> {
        if self.coeff.is_zero() || self.rad.is_zero() {
            return Some(self.base.clone());
        }
        if self.base.b().is_zero() && self.coeff.b().is_zero() && self.rad.b().is_zero() {
            let sq = QuadSurd::from_sqrt_rat(self.rad.a()).ok()?;
            return self
                .base
                .checked_add(&self.coeff.checked_mul(&sq).ok()?)
                .ok();
        }
        None
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VBiPoly {
    pub(super) coeffs: Vec<UniPoly>,
}

impl VBiPoly {
    pub(super) fn one() -> Self {
        Self {
            coeffs: vec![UniPoly::one()],
        }
    }

    pub(super) fn from_coeffs(mut coeffs: Vec<UniPoly>) -> Self {
        while coeffs.last().is_some_and(UniPoly::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub(super) fn from_multi(poly: &MultiPoly, x: &SymbolId, param: &SymbolId) -> Option<Self> {
        let grouped = poly.coeffs_in(x);
        let deg = grouped.keys().next_back().copied().unwrap_or(0);
        if deg > 6 {
            return None;
        }
        let mut coeffs = Vec::with_capacity(usize::try_from(deg).ok()? + 1);
        for k in 0..=deg {
            let c_mp = grouped.get(&k).cloned().unwrap_or_else(MultiPoly::zero);
            coeffs.push(UniPoly::from_expr(&c_mp.to_expr(), param).ok()??);
        }
        Some(Self::from_coeffs(coeffs))
    }

    pub(super) fn deg_x(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    pub(super) fn coeff(&self, k: usize) -> UniPoly {
        self.coeffs.get(k).cloned().unwrap_or_else(UniPoly::zero)
    }

    pub(super) fn eval_param(&self, p_val: &QuadSurd) -> Option<Vec<QuadSurd>> {
        let mut out = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            out.push(c.eval_surd(p_val).ok()?);
        }
        while out.last().is_some_and(QuadSurd::is_zero) {
            out.pop();
        }
        Some(out)
    }

    pub(super) fn eval_at_x_poly(&self, x_of_p: &UniPoly) -> Option<UniPoly> {
        let mut acc = UniPoly::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc.checked_mul(x_of_p).ok()?.checked_add(c).ok()?;
        }
        Some(acc)
    }

    pub(super) fn disc_quad(&self) -> Option<UniPoly> {
        if self.deg_x().unwrap_or(0) > 2 {
            return None;
        }
        let (a, b, c) = (self.coeff(2), self.coeff(1), self.coeff(0));
        let four_ac = a
            .checked_mul(&c)
            .ok()?
            .checked_scale(&Rat::from_i64(4))
            .ok()?;
        b.checked_mul(&b).ok()?.checked_sub(&four_ac).ok()
    }
}

pub(super) fn sign_one_sqrt(a: &QuadSurd, b: &QuadSurd, r: &QuadSurd) -> Option<Ordering> {
    let rs = r.sign_real().ok()?;
    if rs == Ordering::Less {
        return None;
    }
    if b.is_zero() || rs == Ordering::Equal {
        return a.sign_real().ok();
    }
    let (sa, sb) = (a.sign_real().ok()?, b.sign_real().ok()?);
    if sa == Ordering::Equal || sa == sb {
        return Some(sb);
    }
    let a2 = a.checked_mul(a).ok()?;
    let b2r = b.checked_mul(b).ok()?.checked_mul(r).ok()?;
    Some(match a2.checked_sub(&b2r).ok()?.sign_real().ok()? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sa,
        Ordering::Less => sb,
    })
}

fn sign_two_sqrts(y: &QuadSurd, d1: &QuadSurd, z: &QuadSurd, d2: &QuadSurd) -> Option<Ordering> {
    let (s1, s2) = (d1.sign_real().ok()?, d2.sign_real().ok()?);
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
    Some(match lhs.checked_sub(&rhs).ok()?.sign_real().ok()? {
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => sy,
        Ordering::Less => sz,
    })
}

pub(super) fn cmp_vrad(lhs: &VRad, rhs: &VRad) -> Option<Ordering> {
    let x = lhs.base.checked_sub(&rhs.base).ok()?;
    let y = lhs.coeff.clone();
    let z = rhs
        .coeff
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
        .ok()?;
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
    let p_part = y
        .checked_mul(&y)
        .ok()?
        .checked_mul(&lhs.rad)
        .ok()?
        .checked_add(&z.checked_mul(&z).ok()?.checked_mul(&rhs.rad).ok()?)
        .ok()?
        .checked_sub(&x.checked_mul(&x).ok()?)
        .ok()?;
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

pub(super) fn bipoly_res_deg2(p: &VBiPoly, q: &VBiPoly) -> Option<UniPoly> {
    let (dp, dq) = (p.deg_x()?, q.deg_x()?);
    if dp == 0 || dq == 0 {
        return Some(UniPoly::one());
    }
    if dp > 2 || dq > 2 {
        return None;
    }
    if dp == 1 && dq == 1 {
        return p
            .coeff(1)
            .checked_mul(&q.coeff(0))
            .ok()?
            .checked_sub(&p.coeff(0).checked_mul(&q.coeff(1)).ok()?)
            .ok();
    }
    if dp == 1 {
        let (a1, a0) = (p.coeff(1), p.coeff(0));
        let t0 = q.coeff(2).checked_mul(&a0).ok()?.checked_mul(&a0).ok()?;
        let t1 = q.coeff(1).checked_mul(&a0).ok()?.checked_mul(&a1).ok()?;
        let t2 = q.coeff(0).checked_mul(&a1).ok()?.checked_mul(&a1).ok()?;
        return t0.checked_sub(&t1).ok()?.checked_add(&t2).ok();
    }
    if dq == 1 {
        return bipoly_res_deg2(q, p);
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

pub(super) fn v_rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

pub(super) fn v_flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        other => other,
    }
}

pub(super) fn v_const_rat(expr: &Expr) -> Option<Rat> {
    exact_eval::constant_rational(expr)
}

pub(super) fn v_int_to_rat(n: i64) -> Rat {
    Rat::from_int(Int::from_i64(n))
}

pub(super) fn v_rat_to_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

pub(super) fn push_crit(out: &mut Vec<UniPoly>, poly: UniPoly) {
    if poly.degree().is_some_and(|d| d >= 1)
        && let Ok(mon) = poly.monic()
        && !out.contains(&mon)
    {
        out.push(mon);
    }
}

pub(super) fn floor_vrad_i64(val: &VRad) -> Option<i64> {
    let (mut lo, mut hi) = (-1_000_001i64, 1_000_001i64);
    if cmp_vrad(val, &VRad::from_rat(&Rat::from_i64(lo)))? == Ordering::Less
        || cmp_vrad(val, &VRad::from_rat(&Rat::from_i64(hi)))? != Ordering::Less
    {
        return None;
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if cmp_vrad(val, &VRad::from_rat(&Rat::from_i64(mid)))? != Ordering::Less {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

pub(super) fn ceil_vrad_i64(val: &VRad) -> Option<i64> {
    let f = floor_vrad_i64(val)?;
    if cmp_vrad(val, &VRad::from_rat(&Rat::from_i64(f)))? == Ordering::Equal {
        Some(f)
    } else {
        f.checked_add(1)
    }
}

pub(super) fn floor_rat_i64(r: &Rat) -> Option<i64> {
    r.numer().checked_div_euclid(&r.denom()).ok()?.to_i64()
}

pub(super) fn sign_poly_at_vrad(coeffs: &[QuadSurd], x: &VRad) -> Option<Ordering> {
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
    sign_one_sqrt(&acc_a, &acc_b, &x.rad)
}
