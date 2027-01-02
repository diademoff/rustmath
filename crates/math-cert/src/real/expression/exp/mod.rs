//! Independent checked exponential replay `s^{g(x)} * P(r^{f(x)}) / Q(r^{f(x)})`
//! with explicit cancelled denominator guards in `math-cert`.
use super::super::arithmetic::{P, constant};
use super::{CertError, Meter, Op, Q, Result, SignDomain, Value};

pub(super) mod alg;
mod align;
mod combine;
pub(super) mod factored;
pub(super) mod factored_add;
mod family;
pub(super) mod field;
pub(super) mod lin_combo;
mod lin_factor;
pub(super) mod lin_lift;
mod lin_quad;
pub(super) mod poly;
mod shifted_sum;
pub(super) mod surd;
pub(super) mod surd_base;
mod surd_eval;
pub(in crate::real) use field::Candidate;
pub(super) mod varexp;

use super::fraction;
use alg::{
    alg_add_const, alg_binary, alg_defined_mask, alg_scale, copy_alg, intersect_valid,
    is_algebraic, is_exp_operand, strict_const, zero_alg,
};
pub(in crate::real) use factored::Factored;
pub(in crate::real) use lin_combo::LinCombo;
use poly::{
    MAX_ALIGN_SCALE, eval_exp_poly, exact_log_int, normalize_power, primitive_base,
    rat_poly_int_power, rat_pow_checked,
};
pub(in crate::real) use surd::SurdExp;
pub(in crate::real) use varexp::VarExp;

#[derive(Debug)]
pub(in crate::real) struct Exp {
    pub(super) scale_base: Q,
    pub(super) scale_exp: Box<Value>,
    pub(super) ratio_base: Q,
    pub(super) ratio_exp: Box<Value>,
    pub(super) num: P,
    pub(super) den: P,
    pub(super) guards: Vec<P>,
    pub(in crate::real::expression) valid: Vec<bool>,
}

impl Exp {
    pub(in crate::real::expression) fn duplicate(&self, m: &mut Meter<'_>) -> Result<Self> {
        super::Scalar::charge_copy(&self.num, m)?;
        super::Scalar::charge_copy(&self.den, m)?;
        for g in &self.guards {
            super::Scalar::charge_copy(g, m)?;
        }
        m.pay(self.valid.len(), size_of::<Self>() + self.valid.len())?;
        Ok(Self {
            scale_base: self.scale_base.clone(),
            scale_exp: Box::new(copy_alg(&self.scale_exp, m)?),
            ratio_base: self.ratio_base.clone(),
            ratio_exp: Box::new(copy_alg(&self.ratio_exp, m)?),
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            valid: self.valid.clone(),
        })
    }

    /// Normalizes `scale_base` to either `1` or a primitive rational `> 1`,
    /// preserving the domain mask of `scale_exp`.
    pub(super) fn normalize_scale(
        &mut self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<bool> {
        if self.scale_base == Q::one() {
            return Ok(true);
        }
        let Some((prim, k)) = primitive_base(&self.scale_base, m)? else {
            return Ok(false);
        };
        if prim != self.scale_base || k != 1 {
            let kq = Q::from_pair(k, 1, m.bits())?;
            *self.scale_exp = alg_scale(&self.scale_exp, &kq, line, m)?;
            self.scale_base = prim;
        }
        Ok(true)
    }

    pub(super) fn is_monomial(&self) -> bool {
        self.ratio_base == Q::one()
            && self.num.len() <= 1
            && self.den.len() <= 1
            && self.guards.is_empty()
    }

    pub(super) fn invalidate(&mut self) {
        self.valid.fill(false);
    }

    pub(super) fn from_power(
        base: &Value,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if let Value::Exp(e) = base {
            return Ok(Value::Exp(Box::new(e.power_value(exponent, line, m)?)));
        }
        if let Value::SurdExp(s) = base {
            return Ok(Value::SurdExp(Box::new(s.power_value(exponent, line, m)?)));
        }
        if let Value::VarExp(ve) = base {
            return ve.power_value(exponent, line, m);
        }
        if matches!(base, Value::Factored(_) | Value::LinCombo(_)) {
            let (p, 1) = strict_const(exponent, m)?
                .ok_or(CertError::UnsupportedOperator)?
                .exponent()?
            else {
                return Err(CertError::UnsupportedOperator);
            };
            return Ok(Value::Factored(Box::new(
                Factored::from_value(base, line, m)?.int_power(p, m)?,
            )));
        }
        if let Some(v) = super::logarithm::try_const_base_power(base, exponent, line, m)? {
            return Ok(v);
        }
        if !is_algebraic(base) || !is_exp_operand(exponent) {
            return Err(CertError::UnsupportedOperator);
        }
        let Some(q) = strict_const(base, m)? else {
            if let Some(v) = SurdExp::try_from_power(base, exponent, line, m)? {
                return Ok(v);
            }
            return VarExp::from_power(base, exponent, line, m);
        };
        Self::from_const_base(&q, exponent, line, m)
    }

    pub(in crate::real::expression) fn from_const_base(
        q: &Q,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        if q.sign_i8() <= 0 || !is_exp_operand(exponent) {
            return Err(CertError::UnsupportedOperator);
        }
        let exp_def = alg_defined_mask(exponent, line, m)?;
        if *q == Q::one() {
            return Ok(Value::Scalar(super::Scalar::checked(
                vec![Q::one()],
                vec![Q::one()],
                exp_def,
            )));
        }
        let Some((prim, k)) = primitive_base(q, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let kq = Q::from_pair(k, 1, m.bits())?;
        let scaled = alg_scale(exponent, &kq, line, m)?;
        if !is_exp_operand(&scaled) {
            return Err(CertError::UnsupportedOperator);
        }
        // Preserve the exponent's origin across the entire sum. Integer
        // offsets are absorbed only after proving the affine relations.
        Ok(Value::Exp(Box::new(Self {
            scale_base: prim,
            scale_exp: Box::new(scaled),
            ratio_base: Q::one(),
            ratio_exp: Box::new(zero_alg(line)),
            num: vec![Q::one()],
            den: vec![Q::one()],
            guards: Vec::new(),
            valid: exp_def,
        })))
    }

    pub(super) fn normalize(mut self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        if !normalize_power(
            &mut self.num,
            &mut self.den,
            &mut self.guards,
            &mut self.ratio_exp,
            line,
            m,
        )? {
            self.invalidate();
            return Ok(self);
        }
        if self.num.is_empty() {
            self.clear_scale(line, m)?;
        }
        if self.num.len() <= 1
            && self.den.len() <= 1
            && self.guards.is_empty()
            && self.ratio_base != Q::one()
        {
            let r_def = alg_defined_mask(&self.ratio_exp, line, m)?;
            self.valid = intersect_valid(&self.valid, &r_def, m)?;
            self.ratio_base = Q::one();
            *self.ratio_exp = zero_alg(line);
        }
        Ok(self)
    }

    fn clear_scale(&mut self, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<()> {
        self.valid = intersect_valid(&self.valid, &alg_defined_mask(&self.scale_exp, line, m)?, m)?;
        self.scale_base = Q::one();
        *self.scale_exp = zero_alg(line);
        Ok(())
    }

    pub(in crate::real) fn negate(mut self) -> Self {
        self.num.iter_mut().for_each(|c| *c = c.neg());
        self
    }

    pub(super) fn power_value(
        &self,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        if let Some(c) = strict_const(exponent, m)? {
            if c.is_zero() {
                return self.int_power(0, line, m);
            }
            if self.is_monomial() {
                return self.monomial_rat_power(&c, line, m);
            }
            let (p, q) = c.exponent()?;
            if q == 1 {
                return self.int_power(p, line, m);
            }
            return Err(CertError::UnsupportedOperator);
        }
        if self.is_monomial() && is_exp_operand(exponent) {
            return self.monomial_var_power(exponent, line, m);
        }
        Err(CertError::UnsupportedOperator)
    }

    fn monomial_var_power(
        &self,
        exponent: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        let c = self.num.first().cloned().unwrap_or_else(Q::zero);
        if c.sign_i8() <= 0 {
            return Err(CertError::UnsupportedOperator);
        }
        let Some(k) = exact_log_int(&c, &self.scale_base, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        let exp_def = alg_defined_mask(exponent, line, m)?;
        let valid = intersect_valid(&self.valid, &exp_def, m)?;
        let kq = Q::from_pair(k, 1, m.bits())?;
        let shifted = alg_add_const(&self.scale_exp, &kq, line, m)?;
        let prod = alg_binary(Op::Multiply, &shifted, exponent, line, m)?;
        if !is_exp_operand(&prod) {
            return Err(CertError::UnsupportedOperator);
        }
        Ok(Self {
            scale_base: self.scale_base.clone(),
            scale_exp: Box::new(prod),
            ratio_base: Q::one(),
            ratio_exp: Box::new(zero_alg(line)),
            num: vec![Q::one()],
            den: vec![Q::one()],
            guards: Vec::new(),
            valid,
        })
    }

    fn monomial_rat_power(&self, c: &Q, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        let mut out = self.duplicate(m)?;
        let coeff = out.num.first().cloned().unwrap_or_else(Q::zero);
        let (p, q) = c.exponent()?;
        if coeff.is_zero() {
            let s_def = alg_defined_mask(&out.scale_exp, line, m)?;
            out.valid = intersect_valid(&out.valid, &s_def, m)?;
            if p <= 0 {
                out.invalidate();
            } else {
                out.num.clear();
                out.scale_base = Q::one();
                *out.scale_exp = zero_alg(line);
            }
            return Ok(out);
        }
        if coeff.sign_i8() < 0 && q.is_multiple_of(2) {
            out.invalidate();
            return Ok(out);
        }
        if q == 0 || q > MAX_ALIGN_SCALE {
            return Err(CertError::UnsupportedOperator);
        }
        let abs_c = coeff.abs();
        if out.scale_base != Q::one()
            && let Some(k_log) = exact_log_int(&abs_c, &out.scale_base, m)?
        {
            let kq = Q::from_pair(k_log, 1, m.bits())?;
            let shifted = alg_add_const(&out.scale_exp, &kq, line, m)?;
            let next_c = if coeff.sign_i8() < 0 && p % 2 != 0 {
                Q::one().neg()
            } else {
                Q::one()
            };
            out.num = constant(next_c);
            out.scale_exp = Box::new(alg_scale(&shifted, c, line, m)?);
            return Ok(out);
        }
        let w = usize::try_from(coeff.width()).map_err(|_| CertError::BudgetExceeded("bits"))?;
        m.pay(1 + w / 32, w.saturating_mul(2))?;
        let Some(root) = coeff.root_magnitude(q) else {
            return Err(CertError::UnsupportedOperator);
        };
        let Some(mut next_c) = rat_pow_checked(&root, p, m)? else {
            return Err(CertError::UnsupportedOperator);
        };
        if coeff.sign_i8() < 0 && p % 2 != 0 {
            next_c = next_c.neg();
        }
        out.num = constant(next_c);
        out.scale_exp = Box::new(alg_scale(&out.scale_exp, c, line, m)?);
        Ok(out)
    }

    fn int_power(&self, k: i64, line: &dyn SignDomain, m: &mut Meter<'_>) -> Result<Self> {
        let mut out = self.duplicate(m)?;
        if !rat_poly_int_power(&mut out.num, &mut out.den, &mut out.guards, k, m)? {
            out.invalidate();
            return Ok(out);
        }
        if k == 0 {
            out.clear_scale(line, m)?;
        } else if out.scale_base != Q::one() {
            let kq = Q::from_pair(k, 1, m.bits())?;
            out.scale_exp = Box::new(alg_scale(&out.scale_exp, &kq, line, m)?);
        }
        out.normalize(line, m)
    }

    pub(super) fn combine(
        op: Op,
        lhs: &Value,
        rhs: &Value,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Value> {
        combine::combine(op, lhs, rhs, line, m)
    }

    pub(super) fn constant_like(
        c: Q,
        other: &Self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Self> {
        Ok(Self {
            scale_base: Q::one(),
            scale_exp: Box::new(zero_alg(line)),
            ratio_base: other.ratio_base.clone(),
            ratio_exp: Box::new(copy_alg(&other.ratio_exp, m)?),
            num: constant(c),
            den: vec![Q::one()],
            guards: Vec::new(),
            valid: vec![true; line.len()],
        })
    }

    fn checked_signs(
        &self,
        num: Option<&[Q]>,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        let valid = intersect_valid(&self.valid, &alg_defined_mask(&self.scale_exp, line, m)?, m)?;
        let valid = intersect_valid(&valid, &alg_defined_mask(&self.ratio_exp, line, m)?, m)?;
        if self.ratio_base == Q::one()
            && valid.iter().any(|&v| v)
            && (!self.guards.is_empty()
                || self.den.len() != 1
                || self.den[0].is_zero()
                || self.num.len() > 1)
        {
            return Err(CertError::NonCanonicalWitness);
        }
        fraction::signs(valid, &self.guards, &self.den, num, m, |p, m| {
            eval_exp_poly(p, &self.ratio_base, &self.ratio_exp, line, m)
        })
    }
    pub(in crate::real) fn signs(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<i8>>> {
        self.checked_signs(Some(&self.num), line, m)
    }
    pub(in crate::real) fn defined_mask(
        &self,
        line: &dyn SignDomain,
        m: &mut Meter<'_>,
    ) -> Result<Vec<bool>> {
        Ok(self
            .checked_signs(None, line, m)?
            .iter()
            .map(Option::is_some)
            .collect())
    }
}
