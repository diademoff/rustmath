//! Checked exponential expressions `s^{g(x)} * P(r^{f(x)}) / Q(r^{f(x)})`
//! with explicit cancelled denominator guards in `math-algebra`.
use super::{Budget, Cover, Error, Item, Poly, Q, Result};
use math_kernel::op;

pub(super) mod alg;
mod align;
mod combine;
pub(super) mod factored;
pub(super) mod factored_add;
mod family;
pub(super) mod lin_combo;
mod lin_factor;
pub(super) mod lin_lift;
mod lin_quad;
pub(super) mod poly;
mod shifted_sum;
mod shifted_sum_eval;
pub(super) mod surd;
pub(super) mod surd_base;
pub(super) mod surd_extract;
pub(super) mod varexp;

use alg::{
    alg_add_const, alg_binary, alg_domain_cuts, alg_scale, const_alg, copy_alg, is_algebraic,
    is_exp_operand, strict_const, zero_alg,
};
pub(super) use factored::Factored;
pub(super) use lin_combo::LinCombo;
use poly::{
    MAX_ALIGN_SCALE, exact_log_int, gcd_compress, poly_bits_ok, power_cuts, primitive_base,
    push_guard, rat_poly_int_power, rat_pow_checked, strip_zero_roots, unit_monomial,
};
pub(super) use surd::SurdExp;
pub(super) use varexp::VarExp;

#[derive(Debug)]
pub(super) struct Exp {
    pub(super) scale_base: Q,
    pub(super) scale_exp: Box<Item>,
    pub(super) ratio_base: Q,
    pub(super) ratio_exp: Box<Item>,
    pub(super) num: Poly,
    pub(super) den: Poly,
    pub(super) guards: Vec<Poly>,
    pub(super) invalid: bool,
}

impl Exp {
    pub(super) fn duplicate(&self, b: &mut Budget) -> Result<Self> {
        b.reserve(size_of::<Self>())?;
        Ok(Self {
            scale_base: self.scale_base.clone(),
            scale_exp: Box::new(copy_alg(&self.scale_exp, b)?),
            ratio_base: self.ratio_base.clone(),
            ratio_exp: Box::new(copy_alg(&self.ratio_exp, b)?),
            num: self.num.clone(),
            den: self.den.clone(),
            guards: self.guards.clone(),
            invalid: self.invalid,
        })
    }

    pub(super) fn normalize_scale(&mut self, cover: &mut Cover, b: &mut Budget) -> Result<bool> {
        if self.scale_base.is_one() {
            return Ok(true);
        }
        let Some((prim, k)) = primitive_base(&self.scale_base, b)? else {
            return Ok(false);
        };
        if prim != self.scale_base || k != 1 {
            *self.scale_exp = alg_scale(cover, &self.scale_exp, &Q::from(k), b)?;
            self.scale_base = prim;
        }
        Ok(true)
    }

    pub(super) fn is_monomial(&self) -> bool {
        self.ratio_base.is_one()
            && self.num.is_constant()
            && self.den.is_constant()
            && self.guards.is_empty()
    }

    pub(super) fn from_power(
        cover: &mut Cover,
        base: &Item,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if let Item::Exp(e) = base {
            return Ok(Item::Exp(Box::new(e.power_item(cover, exponent, b)?)));
        }
        if let Item::SurdExp(s) = base {
            return Ok(Item::SurdExp(Box::new(s.power_item(cover, exponent, b)?)));
        }
        if let Item::VarExp(ve) = base {
            return ve.power_item(cover, exponent, b);
        }
        if matches!(base, Item::Factored(_) | Item::LinCombo(_)) {
            let k = strict_const(exponent, b)?
                .and_then(|q| q.integer())
                .ok_or(Error::Unsupported("factored power needs integer exponent"))?;
            return Ok(Item::Factored(Box::new(
                Factored::from_item(base, b)?.int_power(k, b)?,
            )));
        }
        if let Some(v) = super::logarithm::try_const_base_power(cover, base, exponent, b)? {
            return Ok(v);
        }
        if !is_algebraic(base) || !is_exp_operand(exponent) {
            return Err(Error::Unsupported(
                "exponential requires algebraic operands",
            ));
        }
        let Some(q) = strict_const(base, b)? else {
            if let Some(v) = SurdExp::try_from_power(cover, base, exponent, b)? {
                return Ok(v);
            }
            return VarExp::from_power(cover, base, exponent, b);
        };
        Self::from_const_base(cover, &q, exponent, b)
    }

    pub(in crate::lower) fn from_const_base(
        cover: &mut Cover,
        q: &Q,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        if !q.sign().is_gt() {
            return Err(Error::Unsupported("non-positive exponential base"));
        }
        if !is_exp_operand(exponent) {
            return Err(Error::Unsupported("exponential nesting depth exceeded"));
        }
        if q.is_one() {
            let one = const_alg(Q::one());
            return cover.require(&one, &[exponent], b);
        }
        let Some((prim, k)) = primitive_base(q, b)? else {
            return Err(Error::Unsupported("exponential base"));
        };
        let scaled = alg_scale(cover, exponent, &Q::from(k), b)?;
        if !is_exp_operand(&scaled) {
            return Err(Error::Unsupported("exponential exponent must be algebraic"));
        }
        // Preserve the exponent's origin across the entire sum. Integer
        // offsets are absorbed only after proving the affine relations.
        Ok(Item::Exp(Box::new(Self {
            scale_base: prim,
            scale_exp: Box::new(scaled),
            ratio_base: Q::one(),
            ratio_exp: Box::new(zero_alg()),
            num: Poly::one(),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: false,
        })))
    }

    pub(super) fn normalize(mut self, cover: &mut Cover, b: &mut Budget) -> Result<Self> {
        if self.invalid || self.den.is_zero() || self.guards.iter().any(Poly::is_zero) {
            self.invalid = true;
            return Ok(self);
        }
        if self.num.is_zero() {
            alg_domain_cuts(cover, &self.scale_exp, b)?;
            if !push_guard(&mut self.guards, &self.den, b)? {
                self.invalid = true;
            }
            self.den = Poly::one();
            self.scale_base = Q::one();
            *self.scale_exp = zero_alg();
            if self.guards.is_empty() {
                alg_domain_cuts(cover, &self.ratio_exp, b)?;
                self.ratio_base = Q::one();
                *self.ratio_exp = zero_alg();
            }
            return Ok(self);
        }
        let common = self.num.gcd(&self.den, b)?;
        if !common.is_constant() && !push_guard(&mut self.guards, &common, b)? {
            self.invalid = true;
            return Ok(self);
        }
        self.num = self.num.exact_div(&common, b)?;
        self.den = self.den.exact_div(&common, b)?;
        self.strip_shared_powers(b)?;
        self.compress_ratio(cover, b)?;
        let lead = self.den.leading().ok_or(Error::DivisionByZero)?.clone();
        let inv = Q::one().div(&lead, b)?;
        self.num = self.num.scale(&inv, b)?;
        self.den = self.den.scale(&inv, b)?;
        if !poly_bits_ok(&self.num) || !poly_bits_ok(&self.den) {
            return Err(Error::Unsupported("exponential degree or bit budget"));
        }
        Ok(self)
    }

    fn strip_shared_powers(&mut self, b: &mut Budget) -> Result<()> {
        let (a, pn) = strip_zero_roots(&self.num);
        let (d, pd) = strip_zero_roots(&self.den);
        let k = a.min(d);
        if k > 0 {
            self.num = if a > k {
                pn.mul(&unit_monomial(a - k), b)?
            } else {
                pn
            };
            self.den = if d > k {
                pd.mul(&unit_monomial(d - k), b)?
            } else {
                pd
            };
        }
        Ok(())
    }

    fn compress_ratio(&mut self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        if self.ratio_base.is_one() {
            return Ok(());
        }
        let (g, n, dp, gs) = gcd_compress(&self.num, &self.den, &self.guards, b)?;
        if g > 1 {
            self.num = n;
            self.den = dp;
            self.guards = gs;
            let scaled = alg_scale(cover, &self.ratio_exp, &Q::from(i64::from(g)), b)?;
            *self.ratio_exp = scaled;
        }
        if self.num.is_constant() && self.den.is_constant() && self.guards.is_empty() {
            alg_domain_cuts(cover, &self.ratio_exp, b)?;
            self.ratio_base = Q::one();
            *self.ratio_exp = zero_alg();
        }
        Ok(())
    }

    pub(super) fn negate(mut self, b: &mut Budget) -> Result<Self> {
        self.num = self.num.neg(b)?;
        Ok(self)
    }

    pub(super) fn power_item(
        &self,
        cover: &mut Cover,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Self> {
        if let Some(c) = strict_const(exponent, b)? {
            if c.is_zero() {
                return self.zero_power(cover, b);
            }
            if self.is_monomial() {
                return self.monomial_rat_power(cover, &c, b);
            }
            if let Some(k) = c.integer() {
                return self.int_power(cover, k, b);
            }
            return Err(Error::Unsupported("fractional power of exponential sum"));
        }
        if self.is_monomial() && is_exp_operand(exponent) {
            return self.monomial_var_power(cover, exponent, b);
        }
        Err(Error::Unsupported("unsupported exponential power"))
    }

    fn zero_power(&self, cover: &mut Cover, b: &mut Budget) -> Result<Self> {
        let mut out = self.duplicate(b)?;
        if out.num.is_zero() || !push_guard(&mut out.guards, &out.num, b)? {
            out.invalid = true;
        }
        if !push_guard(&mut out.guards, &out.den, b)? {
            out.invalid = true;
        }
        alg_domain_cuts(cover, &out.scale_exp, b)?;
        out.num = Poly::one();
        out.den = Poly::one();
        out.scale_base = Q::one();
        *out.scale_exp = zero_alg();
        out.normalize(cover, b)
    }

    fn monomial_var_power(
        &self,
        cover: &mut Cover,
        exponent: &Item,
        b: &mut Budget,
    ) -> Result<Self> {
        let c = self.num.coefficient(0);
        if !c.sign().is_gt() {
            return Err(Error::Unsupported("non-positive exponential base"));
        }
        let Some(m) = exact_log_int(&c, &self.scale_base, b)? else {
            return Err(Error::Unsupported("incommensurate exponential coefficient"));
        };
        let shifted = alg_add_const(cover, &self.scale_exp, &Q::from(m), b)?;
        let prod = alg_binary(cover, op::MUL, &shifted, exponent, b)?;
        if !is_exp_operand(&prod) {
            return Err(Error::Unsupported("exponential nesting depth exceeded"));
        }
        Ok(Self {
            scale_base: self.scale_base.clone(),
            scale_exp: Box::new(prod),
            ratio_base: Q::one(),
            ratio_exp: Box::new(zero_alg()),
            num: Poly::one(),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: self.invalid,
        })
    }

    fn monomial_rat_power(&self, cover: &mut Cover, c: &Q, b: &mut Budget) -> Result<Self> {
        let mut out = self.duplicate(b)?;
        let coeff = out.num.coefficient(0);
        let (p, q) = c
            .exponent()
            .ok_or(Error::Unsupported("exponent out of range"))?;
        if coeff.is_zero() {
            alg_domain_cuts(cover, &out.scale_exp, b)?;
            if p <= 0 {
                out.invalid = true;
            } else {
                out.num = Poly::zero();
                out.scale_base = Q::one();
                *out.scale_exp = zero_alg();
            }
            return Ok(out);
        }
        if coeff.sign().is_lt() && q.is_multiple_of(2) {
            out.invalid = true;
            return Ok(out);
        }
        if q == 0 || q > MAX_ALIGN_SCALE {
            return Err(Error::Unsupported("exponential root index limit"));
        }
        let abs_c = coeff.abs();
        if !out.scale_base.is_one()
            && let Some(k_log) = exact_log_int(&abs_c, &out.scale_base, b)?
        {
            let shifted = alg_add_const(cover, &out.scale_exp, &Q::from(k_log), b)?;
            let next_c = if coeff.sign().is_lt() && p % 2 != 0 {
                Q::one().neg()
            } else {
                Q::one()
            };
            out.num = Poly::constant(next_c);
            out.scale_exp = Box::new(alg_scale(cover, &shifted, c, b)?);
            return Ok(out);
        }
        let Some(root) = coeff.abs().exact_root(u64::from(q), b)? else {
            return Err(Error::Unsupported("irrational root of exponential factor"));
        };
        let Some(mut next_c) = rat_pow_checked(&root, p, b)? else {
            return Err(Error::Unsupported("exponential coefficient bit budget"));
        };
        if coeff.sign().is_lt() && p % 2 != 0 {
            next_c = next_c.neg();
        }
        out.num = Poly::constant(next_c);
        out.scale_exp = Box::new(alg_scale(cover, &out.scale_exp, c, b)?);
        Ok(out)
    }

    fn int_power(&self, cover: &mut Cover, k: i64, b: &mut Budget) -> Result<Self> {
        let mut out = self.duplicate(b)?;
        if !rat_poly_int_power(&mut out.num, &mut out.den, &mut out.guards, k, b)? {
            out.invalid = true;
            return Ok(out);
        }
        if !out.scale_base.is_one() {
            out.scale_exp = Box::new(alg_scale(cover, &out.scale_exp, &Q::from(k), b)?);
        }
        out.normalize(cover, b)
    }

    pub(super) fn combine(
        cover: &mut Cover,
        name: &str,
        lhs: &Item,
        rhs: &Item,
        b: &mut Budget,
    ) -> Result<Item> {
        combine::combine(cover, name, lhs, rhs, b)
    }

    pub(super) fn constant_like(c: Q, other: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            scale_base: Q::one(),
            scale_exp: Box::new(zero_alg()),
            ratio_base: other.ratio_base.clone(),
            ratio_exp: Box::new(copy_alg(&other.ratio_exp, b)?),
            num: Poly::constant(c),
            den: Poly::one(),
            guards: Vec::new(),
            invalid: false,
        })
    }

    pub(super) fn domain_cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        cover.needs_sign_domain = true;
        alg_domain_cuts(cover, &self.scale_exp, b)?;
        alg_domain_cuts(cover, &self.ratio_exp, b)?;
        if self.invalid || self.ratio_base.is_one() {
            return Ok(());
        }
        for p in std::iter::once(&self.den).chain(&self.guards) {
            power_cuts(cover, p, &self.ratio_base, &self.ratio_exp, b)?;
        }
        Ok(())
    }

    pub(super) fn cuts(&self, cover: &mut Cover, b: &mut Budget) -> Result<()> {
        self.domain_cuts(cover, b)?;
        if self.invalid || self.num.is_zero() || self.ratio_base.is_one() {
            return Ok(());
        }
        power_cuts(cover, &self.num, &self.ratio_base, &self.ratio_exp, b)
    }

    pub(super) fn compare(cover: &mut Cover, a: &Item, d: &Item, b: &mut Budget) -> Result<()> {
        if matches!(a, Item::Factored(_)) || matches!(d, Item::Factored(_)) {
            return Factored::compare(cover, a, d, b);
        }
        // Replay checks each source domain before using their difference.
        // Alignment can change the exponent and its required power cuts.
        for value in [a, d] {
            if let Item::Exp(e) = value {
                e.domain_cuts(cover, b)?;
            }
        }
        let diff = Self::combine(cover, op::SUB, a, d, b)?;
        match diff {
            Item::Exp(e) => e.cuts(cover, b),
            Item::Factored(f) => f.cuts(cover, b),
            Item::LinCombo(lc) => lc.cuts(cover, b),
            _ => Err(Error::Unsupported("unexpected exponential compare result")),
        }
    }
}
