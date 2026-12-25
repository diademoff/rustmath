//! Exact multi-surd complex ring `Q[sqrt(p_1), ..., sqrt(p_k)][i]`.
//!
//! Represents real multi-surds as sparse squarefree-radicand maps `sum_d c_d * sqrt(d)`
//! with exact Galois-norm rationalization for division.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::canon::canon;
use crate::num::{NumError, Rat};

pub(super) const MAX_TERMS: usize = 64;
const MAX_GALOIS_STEPS: usize = 6;
const MAX_POWER: i64 = 64;

pub(super) fn num_err(_: NumError) -> Unsupported {
    Unsupported::OutOfScope("complex_multisurd_arithmetic")
}

/// Exact real linear combination `sum_d c_d * sqrt(d)` with squarefree `d >= 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RealMS(BTreeMap<i64, Rat>);

/// Exact complex multi-surd `re + im * i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ComplexMS {
    pub(crate) re: RealMS,
    pub(crate) im: RealMS,
}

impl RealMS {
    pub(super) fn zero() -> Self {
        Self(BTreeMap::new())
    }

    pub(super) fn from_rat(r: Rat) -> Self {
        Self::single(1, r)
    }

    pub(super) fn single(d: i64, c: Rat) -> Self {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(d, c);
        }
        Self(terms)
    }

    pub(super) fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn as_rat(&self) -> Option<Rat> {
        if self.0.is_empty() {
            Some(Rat::zero())
        } else if self.0.len() == 1 {
            self.0.get(&1).cloned()
        } else {
            None
        }
    }

    pub(super) fn add(&self, other: &Self) -> Result<Self, Unsupported> {
        let mut terms = self.0.clone();
        for (&d, c) in &other.0 {
            let next = match terms.get(&d) {
                Some(prev) => prev.checked_add(c).map_err(num_err)?,
                None => c.clone(),
            };
            if next.is_zero() {
                terms.remove(&d);
            } else {
                terms.insert(d, next);
            }
        }
        if terms.len() > MAX_TERMS {
            return Err(Unsupported::OutOfScope("complex_multisurd_budget"));
        }
        Ok(Self(terms))
    }

    pub(super) fn neg(&self) -> Self {
        Self(self.0.iter().map(|(&d, c)| (d, c.neg_val())).collect())
    }

    pub(super) fn sub(&self, other: &Self) -> Result<Self, Unsupported> {
        self.add(&other.neg())
    }

    pub(super) fn mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let mut terms: BTreeMap<i64, Rat> = BTreeMap::new();
        for (&d1, c1) in &self.0 {
            for (&d2, c2) in &other.0 {
                let g = gcd_i64(d1, d2);
                let d_new = (d1 / g)
                    .checked_mul(d2 / g)
                    .ok_or(Unsupported::OutOfScope("complex_multisurd_overflow"))?;
                let prod = c1
                    .checked_mul(c2)
                    .map_err(num_err)?
                    .checked_mul(&Rat::from_i64(g))
                    .map_err(num_err)?;
                let next = match terms.get(&d_new) {
                    Some(prev) => prev.checked_add(&prod).map_err(num_err)?,
                    None => prod,
                };
                if next.is_zero() {
                    terms.remove(&d_new);
                } else {
                    terms.insert(d_new, next);
                }
                if terms.len() > MAX_TERMS {
                    return Err(Unsupported::OutOfScope("complex_multisurd_budget"));
                }
            }
        }
        Ok(Self(terms))
    }

    fn scale_rat(&self, factor: &Rat) -> Result<Self, Unsupported> {
        if factor.is_zero() {
            return Ok(Self::zero());
        }
        let mut terms = BTreeMap::new();
        for (&d, c) in &self.0 {
            let v = c.checked_mul(factor).map_err(num_err)?;
            if !v.is_zero() {
                terms.insert(d, v);
            }
        }
        Ok(Self(terms))
    }

    fn inverse(&self) -> Result<Self, Unsupported> {
        if self.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        let mut num = Self::from_rat(Rat::one());
        let mut den = self.clone();
        for _ in 0..MAX_GALOIS_STEPS {
            if let Some(q) = den.as_rat() {
                if q.is_zero() {
                    return Err(Unsupported::OutOfScope("division_by_zero"));
                }
                let inv = Rat::one().checked_div(&q).map_err(num_err)?;
                return num.scale_rat(&inv);
            }
            let Some(&d) = den.0.keys().find(|&&k| k > 1) else {
                return Err(Unsupported::OutOfScope("complex_multisurd_inverse"));
            };
            let Some(p) = smallest_prime_factor(d) else {
                return Err(Unsupported::OutOfScope("complex_multisurd_inverse"));
            };
            let (mut even, mut odd) = (BTreeMap::new(), BTreeMap::new());
            for (&k, c) in &den.0 {
                if k % p == 0 {
                    odd.insert(k, c.clone());
                } else {
                    even.insert(k, c.clone());
                }
            }
            let conj = Self(even).sub(&Self(odd))?;
            num = num.mul(&conj)?;
            den = den.mul(&conj)?;
        }
        Err(Unsupported::OutOfScope("complex_multisurd_inverse"))
    }

    fn to_expr(&self) -> Expr {
        if self.0.is_empty() {
            return Expr::int(0);
        }
        let mut items = Vec::with_capacity(self.0.len());
        for (&d, c) in &self.0 {
            let coeff = rat_to_expr(c);
            if d == 1 {
                items.push(coeff);
            } else {
                let rad = Expr::func(FuncKind::Sqrt, vec![Expr::int(d)]);
                if *c == Rat::one() {
                    items.push(rad);
                } else if *c == Rat::from_i64(-1) {
                    items.push(Expr::mul(vec![Expr::int(-1), rad]));
                } else {
                    items.push(Expr::mul(vec![coeff, rad]));
                }
            }
        }
        if items.len() == 1 {
            items.remove(0)
        } else {
            Expr::add(items)
        }
    }
}

impl ComplexMS {
    pub(super) fn real(re: RealMS) -> Self {
        Self {
            re,
            im: RealMS::zero(),
        }
    }

    pub(super) fn add(&self, other: &Self) -> Result<Self, Unsupported> {
        Ok(Self {
            re: self.re.add(&other.re)?,
            im: self.im.add(&other.im)?,
        })
    }

    pub(super) fn mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let re = self.re.mul(&other.re)?.sub(&self.im.mul(&other.im)?)?;
        let im = self.re.mul(&other.im)?.add(&self.im.mul(&other.re)?)?;
        Ok(Self { re, im })
    }

    pub(super) fn inverse(&self) -> Result<Self, Unsupported> {
        let norm = self.re.mul(&self.re)?.add(&self.im.mul(&self.im)?)?;
        let inv = norm.inverse()?;
        Ok(Self {
            re: self.re.mul(&inv)?,
            im: self.im.neg().mul(&inv)?,
        })
    }

    pub(super) fn pow_int(&self, exp: i64) -> Result<Self, Unsupported> {
        if exp.unsigned_abs() > MAX_POWER as u64 {
            return Err(Unsupported::OutOfScope("complex_power_budget"));
        }
        let mut res = Self::real(RealMS::from_rat(Rat::one()));
        let mut base = self.clone();
        let mut p = exp.unsigned_abs();
        while p > 0 {
            if p & 1 == 1 {
                res = res.mul(&base)?;
            }
            p >>= 1;
            if p > 0 {
                base = base.mul(&base)?;
            }
        }
        if exp < 0 { res.inverse() } else { Ok(res) }
    }

    pub(crate) fn to_expr(&self) -> Result<Expr, Unsupported> {
        let re_expr = self.re.to_expr();
        if self.im.is_zero() {
            return canon(&re_expr);
        }
        let im_expr = if self.im.as_rat() == Some(Rat::one()) {
            Expr::constant(MathConst::I)
        } else if self.im.as_rat() == Some(Rat::from_i64(-1)) {
            Expr::mul(vec![Expr::int(-1), Expr::constant(MathConst::I)])
        } else {
            Expr::mul(vec![self.im.to_expr(), Expr::constant(MathConst::I)])
        };
        let raw = if self.re.is_zero() {
            im_expr
        } else {
            Expr::add(vec![re_expr, im_expr])
        };
        canon(&raw)
    }
}

pub(super) fn rat_to_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer().clone())
    } else {
        Expr::Rat(r.clone())
    }
}

fn smallest_prime_factor(n: i64) -> Option<i64> {
    if n < 2 {
        return None;
    }
    if n % 2 == 0 {
        return Some(2);
    }
    let mut f = 3i64;
    while f.saturating_mul(f) <= n {
        if n % f == 0 {
            return Some(f);
        }
        f += 2;
    }
    Some(n)
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

pub(crate) use super::complex_multisurd_eval::{
    contains_neg_even_root, eval_expr, rewrite_neg_sqrts,
};
