//! Metered bivariate polynomial arithmetic in `Q[a][x]` for independent CAD replay.
#![forbid(unsafe_code)]

use super::wire::BiPolyWire;
use crate::real::{
    Meter, Result,
    arithmetic::{P, coefficients, constant},
};
use crate::{CertError, ExactRat as Q};

/// Dense bivariate polynomial in `Q[a][x]`, ascending powers of `x`, no trailing empty `P`.
pub(super) type BiP = Vec<P>;

pub(super) fn trim_bi(mut p: BiP) -> BiP {
    while p.last().is_some_and(Vec::is_empty) {
        p.pop();
    }
    p
}

pub(super) fn parse_bipoly(raw: &BiPolyWire, m: &mut Meter<'_>) -> Result<BiP> {
    if raw.last().is_some_and(Vec::is_empty) {
        return Err(CertError::NonCanonicalWitness);
    }
    m.coefficients(raw.len())?;
    let mut out = Vec::with_capacity(raw.len());
    for c in raw {
        out.push(coefficients(c, m)?);
    }
    Ok(out)
}

pub(super) fn bi_one() -> BiP {
    vec![vec![Q::one()]]
}

pub(super) fn bi_const_a(p: P) -> BiP {
    if p.is_empty() { vec![] } else { vec![p] }
}

pub(super) fn bi_add(a: &[P], b: &[P], minus: bool, m: &mut Meter<'_>) -> Result<BiP> {
    let n = a.len().max(b.len());
    m.coefficients(n)?;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let l = a.get(i).map_or(&[][..], Vec::as_slice);
        let r = b.get(i).map_or(&[][..], Vec::as_slice);
        out.push(m.combine(l, r, minus)?);
    }
    Ok(trim_bi(out))
}

pub(super) fn bi_neg(a: &[P], m: &mut Meter<'_>) -> Result<BiP> {
    bi_add(&[], a, true, m)
}

pub(super) fn bi_scale_a(a: &[P], factor: &[Q], m: &mut Meter<'_>) -> Result<BiP> {
    if a.is_empty() || factor.is_empty() {
        return Ok(vec![]);
    }
    m.coefficients(a.len())?;
    let out = a
        .iter()
        .map(|c| m.product(c, factor))
        .collect::<Result<Vec<_>>>()?;
    Ok(trim_bi(out))
}

pub(super) fn bi_mul(a: &[P], b: &[P], m: &mut Meter<'_>) -> Result<BiP> {
    if a.is_empty() || b.is_empty() {
        return Ok(vec![]);
    }
    let n = a.len().saturating_add(b.len() - 1);
    m.coefficients(n)?;
    m.pay(a.len().saturating_mul(b.len()), 0)?;
    let mut out: BiP = vec![Vec::new(); n];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_empty() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if cb.is_empty() {
                continue;
            }
            let prod = m.product(ca, cb)?;
            out[i + j] = m.combine(&out[i + j], &prod, false)?;
        }
    }
    Ok(trim_bi(out))
}

pub(super) fn bi_pow(base: &[P], mut exp: u32, m: &mut Meter<'_>) -> Result<BiP> {
    if exp > m.limit.arithmetic.max_exponent {
        return Err(CertError::BudgetExceeded("exponent"));
    }
    let mut acc = bi_one();
    let mut cur = base.to_vec();
    while exp > 0 {
        m.pay(1, 0)?;
        if exp & 1 != 0 {
            acc = bi_mul(&acc, &cur, m)?;
        }
        exp >>= 1;
        if exp > 0 {
            cur = bi_mul(&cur, &cur, m)?;
        }
    }
    Ok(acc)
}

pub(super) fn bi_deriv_x(a: &[P], m: &mut Meter<'_>) -> Result<BiP> {
    if a.len() <= 1 {
        return Ok(vec![]);
    }
    m.coefficients(a.len())?;
    let mut out = Vec::with_capacity(a.len() - 1);
    for (k, c) in a.iter().enumerate().skip(1) {
        let ki = i64::try_from(k).map_err(|_| CertError::BudgetExceeded("degree"))?;
        let kr = Q::from_pair(ki, 1, m.bits())?;
        out.push(m.product(c, &constant(kr))?);
    }
    Ok(trim_bi(out))
}

pub(super) fn bi_eval_a(a: &[P], val: &Q, m: &mut Meter<'_>) -> Result<P> {
    m.coefficients(a.len())?;
    let mut out = Vec::with_capacity(a.len());
    for c in a {
        out.push(m.value_at(c, val)?);
    }
    Ok(crate::poly_q::trim_zeros(out))
}
