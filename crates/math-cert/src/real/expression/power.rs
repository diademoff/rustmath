//! Evaluate real powers on the original cell masks. A missing sign is
//! a branch forbidden by an earlier even root. All base zeros are
//! handled separately, including the domains of zero and negative powers.
use super::{CertError, Meter, OrderingCell, Q, Result, Scalar, SignDomain, restrict};
use malachite_base::num::arithmetic::traits::Gcd;

const LIMIT: CertError = CertError::BudgetExceeded("exponent");
pub(super) const MAX_EXPAND_POWER: u32 = 32;
pub(super) const MAX_EXPAND_DEGREE: usize = 64;
const MAX_COMPARE_CONST_POWER: u32 = 64;

pub(super) fn can_expand_power(deg: usize, exp: u32) -> bool {
    exp <= 1
        || deg == 0
        || (exp <= MAX_EXPAND_POWER && deg.saturating_mul(exp as usize) <= MAX_EXPAND_DEGREE)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Form {
    pub(super) num: u32,
    pub(super) den: u32,
    pub(super) below: Option<i8>,
    pub(super) above: Option<i8>,
}

impl Form {
    pub(super) const PLAIN: Self = Self {
        num: 1,
        den: 1,
        below: Some(-1),
        above: Some(1),
    };

    pub(super) fn partial(self) -> bool {
        self.below.is_none() || self.above.is_none()
    }
    pub(super) fn neg(self) -> Self {
        Self {
            below: self.below.map(|s| -s),
            above: self.above.map(|s| -s),
            ..self
        }
    }
    pub(super) fn abs(self) -> Self {
        Self {
            below: self.below.map(i8::abs),
            above: self.above.map(i8::abs),
            ..self
        }
    }
    fn compose(self, p: u32, q: u32) -> Result<Self> {
        let a = self.num.gcd(q);
        let b = self.den.gcd(p);
        let next = |sign: i8| match sign {
            -1 if q.is_multiple_of(2) => None,
            -1 if p % 2 == 1 => Some(-1),
            _ => Some(1),
        };
        Ok(Self {
            num: (self.num / a).checked_mul(p / b).ok_or(LIMIT)?,
            den: (self.den / b).checked_mul(q / a).ok_or(LIMIT)?,
            below: self.below.and_then(next),
            above: self.above.and_then(next),
        })
    }

    fn unit(self) -> Option<i8> {
        if self.den != 1 {
            return None;
        }
        [1_i8, -1].into_iter().find(|&unit| {
            self.above.is_none_or(|x| x == unit)
                && self
                    .below
                    .is_none_or(|x| x == unit * parity(-1, u64::from(self.num)))
        })
    }
    fn exponents(self, r: Self) -> (u64, u64) {
        let a = self.num.gcd(r.num);
        let b = self.den.gcd(r.den);
        (
            u64::from(self.num / a) * u64::from(r.den / b),
            u64::from(r.num / a) * u64::from(self.den / b),
        )
    }
}
fn parity(value: i8, n: u64) -> i8 {
    if n % 2 == 1 { value } else { 1 }
}

impl Scalar {
    pub(super) fn degree(&self) -> usize {
        self.p
            .len()
            .saturating_sub(1)
            .max(self.q.len().saturating_sub(1))
    }

    pub(super) fn is_opaque(&self) -> bool {
        self.form != Form::PLAIN
            && (!self.form.den.is_power_of_two() || !can_expand_power(self.degree(), self.form.num))
    }

    pub(super) fn same_opaque(a: &super::Value, b: &super::Value, valid: &[bool]) -> bool {
        let (super::Value::Scalar(s1), super::Value::Scalar(s2)) = (a, b) else {
            return false;
        };
        s1.is_opaque()
            && s1.form == s2.form
            && s1.p == s2.p
            && s1.q == s2.q
            && valid.len() == s1.valid.len()
            && valid.len() == s2.valid.len()
            && valid
                .iter()
                .zip(s1.valid.iter().zip(&s2.valid))
                .all(|(&req, (&ok1, &ok2))| !req || (ok1 && ok2))
    }

    fn expand_unit(
        mut out: Self,
        form: Form,
        unit: i8,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if out.q.is_empty() || out.valid.iter().all(|v| !*v) {
            return Ok(Self::checked(vec![], vec![Q::one()], out.valid));
        }
        if !can_expand_power(out.degree(), form.num) && out.q.len() > 1 {
            restrict(&mut out.valid, &line.signs(&out.q, m)?);
            let (rp, rq) = super::super::arithmetic::reduce(&out.p, &out.q, m)?;
            out.p = rp;
            out.q = rq;
        }
        let deg = out.degree();
        if !can_expand_power(deg, form.num) {
            out.form = form;
            return Ok(out);
        }
        if deg == 0 && out.p.is_empty() {
            return Ok(Self::checked(vec![], vec![Q::one()], out.valid));
        }
        let unit_const =
            deg == 0 && out.p.len() == 1 && out.q.len() == 1 && out.p[0].abs() == out.q[0].abs();
        let n = if unit_const && form.num > 2 {
            if form.num % 2 == 1 { 1 } else { 2 }
        } else {
            form.num
        };
        let mut num = m.power(&out.p, n)?;
        if unit < 0 {
            num.iter_mut().for_each(|c| *c = c.neg());
        }
        Ok(Self::checked(num, m.power(&out.q, n)?, out.valid))
    }

    pub(super) fn power(
        &self,
        p: i64,
        q: u32,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let mut out = self.duplicate(m)?;
        if q.is_multiple_of(2) {
            for (valid, sign) in out.valid.iter_mut().zip(self.signs(line, m)?) {
                *valid &= sign.is_some_and(|s| s >= 0);
            }
        }
        if p <= 0 {
            restrict(&mut out.valid, &line.signs(&self.p, m)?);
            if p == 0 {
                return Ok(Self::checked(vec![Q::one()], vec![Q::one()], out.valid));
            }
            std::mem::swap(&mut out.p, &mut out.q);
        }
        let form = self
            .form
            .compose(u32::try_from(p.unsigned_abs()).map_err(|_| LIMIT)?, q)?;
        if let Some(unit) = form.unit() {
            return Self::expand_unit(out, form, unit, line, m);
        }
        out.form = form;
        Ok(out)
    }

    fn sign(&self, i: usize, p: i8, q: i8) -> Option<i8> {
        if !self.valid[i] || q == 0 {
            return None;
        }
        match p * q {
            0 => Some(0),
            -1 => self.form.below,
            _ => self.form.above,
        }
    }

    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let p = line.signs(&self.p, m)?;
        let q = line.signs(&self.q, m)?;
        Ok((0..line.len()).map(|i| self.sign(i, p[i], q[i])).collect())
    }

    /// A constant quotient can reduce the opposite power. Keep the
    /// sign of each unreduced factor even for a negative denominator.
    fn level(&self, n: &mut u32, m: &mut Meter<'_>) -> Result<Option<[Q; 2]>> {
        let ([p], [q]) = (self.p.as_slice(), self.q.as_slice()) else {
            return Ok(None);
        };
        let step = if *n % 2 == 1 { *n } else { *n / 2 };
        if step <= 1 {
            return Ok(None);
        }
        let width = usize::try_from(p.width().max(q.width())).map_err(|_| LIMIT)?;
        m.pay(1 + width / 32, width.saturating_mul(2))?;
        let Some(root) = p.checked_div(q, m.bits())?.root_magnitude(step) else {
            return Ok(None);
        };
        *n /= step;
        let signed = |r: Q, s: &Q| if s.sign_i8() < 0 { r.neg() } else { r };
        Ok(Some([signed(root, p), signed(Q::one(), q)]))
    }

    fn checked_compare_exponents(
        &self,
        r: &Self,
        l: &Option<[Q; 2]>,
        h: &Option<[Q; 2]>,
        a: u32,
        b: u32,
    ) -> Result<(u32, u32)> {
        let is_unit = |s: &Self, lvl: &Option<[Q; 2]>| match lvl {
            Some([p, q]) => p.abs() == q.abs(),
            None => s.p.len() == 1 && s.q.len() == 1 && s.p[0].abs() == s.q[0].abs(),
        };
        let shrink = |unit: bool, n: u32| {
            if unit && n > 2 {
                if n % 2 == 1 { 1 } else { 2 }
            } else {
                n
            }
        };
        let a_eff = shrink(is_unit(self, l), a);
        let b_eff = shrink(is_unit(r, h), b);
        let l_deg = if l.is_some() { 0 } else { self.degree() };
        let r_deg = if h.is_some() { 0 } else { r.degree() };
        if !can_expand_power(l_deg, a_eff)
            || !can_expand_power(r_deg, b_eff)
            || (l_deg == 0 && a_eff > MAX_COMPARE_CONST_POWER)
            || (r_deg == 0 && b_eff > MAX_COMPARE_CONST_POWER)
        {
            return Err(CertError::UnsupportedOperator);
        }
        Ok((a_eff, b_eff))
    }

    fn powered(
        &self,
        level: Option<[Q; 2]>,
        n: u32,
        m: &mut Meter<'_>,
    ) -> Result<(super::P, super::P)> {
        if let Some([p, q]) = level {
            Ok((m.power(&[p], n)?, m.power(&[q], n)?))
        } else {
            Ok((m.power(&self.p, n)?, m.power(&self.q, n)?))
        }
    }

    // Use polynomial identities on the unreduced fractions. For equal
    // magnitudes compare exponent orders. For inverse magnitudes the
    // effective exponent is their sum, which is positive.
    fn aligned(&self, r: &Self, a: u64, b: u64, m: &mut Meter<'_>) -> Result<Option<i8>> {
        if a != b {
            let order = if a > b { 1 } else { -1 };
            for (p, q, weight) in [(&r.p, &r.q, order), (&r.q, &r.p, 1)] {
                if self.p.len() + q.len() != self.q.len() + p.len() {
                    continue;
                }
                let l = m.product(&self.p, q)?;
                let h = m.product(&self.q, p)?;
                if l == h || m.combine(&l, &h, false)?.is_empty() {
                    return Ok(Some(weight));
                }
            }
        }
        Ok(None)
    }

    fn unit_comparison(
        &self,
        weight: i8,
        factors: &[(i8, i8, i8)],
        cells: &mut [OrderingCell],
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        let lo = line.signs(&m.combine(&self.p, &self.q, true)?, m)?;
        let hi = line.signs(&m.combine(&self.p, &self.q, false)?, m)?;
        for (i, cell) in cells.iter_mut().enumerate() {
            if factors[i].0 != 0 {
                cell.difference = factors[i].1 * weight * lo[i] * hi[i];
            }
        }
        Ok(())
    }

    /// Compare the signs first. On equal nonzero signs raise the
    /// magnitudes by a common positive exponent, preserving their order.
    /// For signed cross-products U,V and ε = sign(UV), the magnitude
    /// difference has sign sign(U) sign(U - εV).
    pub(super) fn compare_powers(
        &self,
        r: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<OrderingCell>> {
        let (a, b) = self.form.exponents(r.form);
        let p = line.signs(&self.p, m)?;
        let q = line.signs(&self.q, m)?;
        let h = line.signs(&r.p, m)?;
        let k = line.signs(&r.q, m)?;
        let mut out = Vec::with_capacity(line.len());
        let mut factors = vec![(0, 0, 0); line.len()];
        for i in 0..line.len() {
            let x = self.sign(i, p[i], q[i]);
            let y = r.sign(i, h[i], k[i]);
            let difference = match (x, y) {
                (Some(l), Some(v)) if l == v && l != 0 => {
                    let u = parity(p[i], a) * parity(k[i], b);
                    let w = parity(h[i], b) * parity(q[i], a);
                    factors[i] = (u * w, l, u);
                    0
                }
                (Some(l), Some(v)) => (l - v).signum(),
                _ => 0,
            };
            out.push(OrderingCell {
                left: x.is_some(),
                right: y.is_some(),
                difference,
            });
        }
        if factors.iter().any(|&(s, ..)| s != 0) {
            if let Some(weight) = self.aligned(r, a, b, m)? {
                self.unit_comparison(weight, &factors, &mut out, line, m)?;
                return Ok(out);
            }
            let mut a = u32::try_from(a).map_err(|_| LIMIT)?;
            let mut b = u32::try_from(b).map_err(|_| LIMIT)?;
            let l = self.level(&mut b, m)?;
            let h = r.level(&mut a, m)?;
            let (a, b) = self.checked_compare_exponents(r, &l, &h, a, b)?;
            let (lp, lq) = self.powered(l, a, m)?;
            let (rp, rq) = r.powered(h, b, m)?;
            let u = m.product(&lp, &rq)?;
            let v = m.product(&rp, &lq)?;
            for e in [-1, 1] {
                if factors.iter().any(|&(s, ..)| s == e) {
                    let signs = line.signs(&m.combine(&u, &v, e == 1)?, m)?;
                    for ((cell, &(s, l, u)), sign) in out.iter_mut().zip(&factors).zip(signs) {
                        if s == e {
                            cell.difference = l * u * sign;
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}
