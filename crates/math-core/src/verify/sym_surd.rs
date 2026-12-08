//! Symbolic quadratic surds over `Q(params)[s]`, `s^2 = d`.
pub(crate) use super::sym_surd_check::*;
use crate::ast::{Expr, FuncKind, MathConst, RelOp, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
const MAX_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SymQuadSurd {
    a: MultiPoly,
    b: MultiPoly,
    den: MultiPoly,
    d: Option<MultiPoly>,
}
impl SymQuadSurd {
    pub(crate) fn zero() -> Self {
        Self::from_poly(MultiPoly::zero())
    }
    pub(crate) fn one() -> Self {
        Self::from_poly(MultiPoly::one())
    }
    pub(crate) fn from_poly(poly: MultiPoly) -> Self {
        Self {
            a: poly,
            b: MultiPoly::zero(),
            den: MultiPoly::one(),
            d: None,
        }
    }
    fn from_sqrt(radicand: MultiPoly) -> Self {
        Self {
            a: MultiPoly::zero(),
            b: MultiPoly::one(),
            den: MultiPoly::one(),
            d: Some(radicand),
        }
    }
    pub(crate) fn from_expr(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        parse(expr, 0)
    }
    pub(crate) fn checked_add(&self, other: &Self) -> Result<Self, Unsupported> {
        let a = self
            .a
            .checked_mul(&other.den)?
            .checked_add(&other.a.checked_mul(&self.den)?)?;
        let b = self
            .b
            .checked_mul(&other.den)?
            .checked_add(&other.b.checked_mul(&self.den)?)?;
        Self::assemble(
            a,
            b,
            self.den.checked_mul(&other.den)?,
            self.common_d(other)?,
        )
    }
    pub(crate) fn checked_sub(&self, other: &Self) -> Result<Self, Unsupported> {
        self.checked_add(&other.checked_neg()?)
    }
    pub(crate) fn checked_neg(&self) -> Result<Self, Unsupported> {
        Self::assemble(
            self.a.checked_neg()?,
            self.b.checked_neg()?,
            self.den.clone(),
            self.d.clone(),
        )
    }
    pub(crate) fn checked_mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let d = self.common_d(other)?;
        let cross = match &d {
            Some(radicand) => self.b.checked_mul(&other.b)?.checked_mul(radicand)?,
            None => MultiPoly::zero(),
        };
        let a = self.a.checked_mul(&other.a)?.checked_add(&cross)?;
        let b = self
            .a
            .checked_mul(&other.b)?
            .checked_add(&self.b.checked_mul(&other.a)?)?;
        Self::assemble(a, b, self.den.checked_mul(&other.den)?, d)
    }
    pub(crate) fn checked_pow(&self, mut exponent: u32) -> Result<Self, Unsupported> {
        let (mut result, mut square) = (Self::one(), self.clone());
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = result.checked_mul(&square)?;
            }
            exponent >>= 1;
            if exponent > 0 {
                square = square.checked_mul(&square)?;
            }
        }
        Ok(result)
    }
    pub(crate) fn checked_div(&self, other: &Self) -> Result<Self, Unsupported> {
        self.checked_mul(&other.checked_recip()?)
    }
    pub(crate) fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
    pub(crate) fn is_zero_mod(&self, zeros: &[MultiPoly]) -> Result<bool, Unsupported> {
        if self.is_zero() {
            return Ok(true);
        }
        for zero in zeros.iter().filter(|zero| !zero.is_zero()) {
            if divisible(&self.a, zero) && divisible(&self.b, zero) {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn checked_recip(&self) -> Result<Self, Unsupported> {
        if self.b.is_zero() {
            if self.a.is_zero() {
                return Err(Unsupported::OutOfScope("division_by_zero"));
            }
            return Self::assemble(self.den.clone(), MultiPoly::zero(), self.a.clone(), None);
        }
        let radicand = self
            .d
            .clone()
            .ok_or(Unsupported::OutOfScope("missing_symbolic_radicand"))?;
        let norm = self
            .a
            .checked_mul(&self.a)?
            .checked_sub(&self.b.checked_mul(&self.b)?.checked_mul(&radicand)?)?;
        let a = self.den.checked_mul(&self.a)?;
        let b = self.den.checked_mul(&self.b)?.checked_neg()?;
        Self::assemble(a, b, norm, Some(radicand))
    }
    fn assemble(
        a: MultiPoly,
        b: MultiPoly,
        den: MultiPoly,
        d: Option<MultiPoly>,
    ) -> Result<Self, Unsupported> {
        if den.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        Ok(Self {
            a,
            b: b.clone(),
            den,
            d: if b.is_zero() { None } else { d },
        })
    }
    fn common_d(&self, other: &Self) -> Result<Option<MultiPoly>, Unsupported> {
        match (self.active_d(), other.active_d()) {
            (None, right) => Ok(right.cloned()),
            (left, None) => Ok(left.cloned()),
            (Some(left), Some(right)) if left == right => Ok(Some(left.clone())),
            _ => Err(Unsupported::OutOfScope("multiple_symbolic_radicands")),
        }
    }
    fn active_d(&self) -> Option<&MultiPoly> {
        if self.b.is_zero() {
            None
        } else {
            self.d.as_ref()
        }
    }
}

fn parse(expr: &Expr, depth: usize) -> Result<Option<SymQuadSurd>, Unsupported> {
    if depth > MAX_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => Ok(poly(expr).map(SymQuadSurd::from_poly)),
        Expr::Const(MathConst::Pi | MathConst::E) => Ok(poly(expr).map(SymQuadSurd::from_poly)),
        Expr::Add(items) => fold(items, SymQuadSurd::zero(), SymQuadSurd::checked_add, next),
        Expr::Mul(items) => fold(items, SymQuadSurd::one(), SymQuadSurd::checked_mul, next),
        Expr::Pow(base, exponent) => power(base, exponent, next),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            Ok(poly(&args[0]).map(SymQuadSurd::from_sqrt))
        }
        _ => Ok(None),
    }
}
fn fold(
    items: &[Expr],
    mut total: SymQuadSurd,
    combine: fn(&SymQuadSurd, &SymQuadSurd) -> Result<SymQuadSurd, Unsupported>,
    depth: usize,
) -> Result<Option<SymQuadSurd>, Unsupported> {
    for item in items {
        let Some(value) = parse(item, depth)? else {
            return Ok(None);
        };
        total = combine(&total, &value)?;
    }
    Ok(Some(total))
}
fn power(base: &Expr, exponent: &Expr, depth: usize) -> Result<Option<SymQuadSurd>, Unsupported> {
    if let Expr::Rat(value) = exponent
        && value.numer() == Int::one()
        && value.denom() == Int::from_i64(2)
    {
        return Ok(poly(base).map(SymQuadSurd::from_sqrt));
    }
    let Expr::Int(value) = exponent else {
        return Ok(None);
    };
    let Some(power) = value.to_i64().and_then(|n| i32::try_from(n).ok()) else {
        return Ok(None);
    };
    let Some(value) = parse(base, depth)? else {
        return Ok(None);
    };
    let magnitude = power.unsigned_abs();
    if power >= 0 {
        value.checked_pow(magnitude).map(Some)
    } else {
        SymQuadSurd::one()
            .checked_div(&value.checked_pow(magnitude)?)
            .map(Some)
    }
}
fn poly(expr: &Expr) -> Option<MultiPoly> {
    poly_of(expr)
}

/// Maps transcendental constants to anonymous positive atoms before extraction.
fn rewrite_constants(expr: &Expr) -> Expr {
    match expr {
        Expr::Const(MathConst::Pi) => Expr::Symbol(super::eval::const_atom("pi")),
        Expr::Const(MathConst::E) => Expr::Symbol(super::eval::const_atom("exp")),
        Expr::Pow(base, exponent) => {
            Expr::pow(rewrite_constants(base), rewrite_constants(exponent))
        }
        Expr::Add(items) => Expr::add(items.iter().map(rewrite_constants).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(rewrite_constants).collect()),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(rewrite_constants).collect()),
        _ => expr.clone(),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sign {
    Positive,
    NonNegative,
    Zero,
    NonPositive,
    Negative,
    NonZero,
}
pub(crate) fn negate(sign: Sign) -> Sign {
    match sign {
        Sign::Positive => Sign::Negative,
        Sign::NonNegative => Sign::NonPositive,
        Sign::Zero => Sign::Zero,
        Sign::NonPositive => Sign::NonNegative,
        Sign::Negative => Sign::Positive,
        Sign::NonZero => Sign::NonZero,
    }
}
pub(crate) fn holds(op: RelOp, sign: Sign) -> bool {
    match op {
        RelOp::Eq => sign == Sign::Zero,
        RelOp::Neq => matches!(sign, Sign::NonZero | Sign::Positive | Sign::Negative),
        RelOp::Gt => sign == Sign::Positive,
        RelOp::Ge => matches!(sign, Sign::Positive | Sign::NonNegative | Sign::Zero),
        RelOp::Lt => sign == Sign::Negative,
        RelOp::Le => matches!(sign, Sign::Negative | Sign::NonPositive | Sign::Zero),
    }
}

pub(crate) fn divisible(dividend: &MultiPoly, divisor: &MultiPoly) -> bool {
    if divisor.is_zero() {
        return false;
    }
    if dividend.is_zero() || dividend.exact_div_by(divisor).ok().flatten().is_some() {
        return true;
    }
    let Some((lead, lead_coeff)) = lead_term(divisor) else {
        return false;
    };
    let mut remainder = dividend.clone();
    for _ in 0..4096 {
        if remainder.is_zero() {
            return true;
        }
        let Some((monomial, coefficient)) = remainder
            .terms()
            .iter()
            .find(|(monomial, _)| divides(&lead, monomial))
            .map(|(monomial, coefficient)| (monomial.clone(), coefficient.clone()))
        else {
            return false;
        };
        let Some(quotient_mono) = subtract_monomial(&monomial, &lead) else {
            return false;
        };
        let Ok(quotient_coeff) = coefficient.checked_div(&lead_coeff) else {
            return false;
        };
        let Some(quotient) = monomial_term(&quotient_mono, &quotient_coeff) else {
            return false;
        };
        let Ok(product) = quotient.checked_mul(divisor) else {
            return false;
        };
        let Ok(next) = remainder.checked_sub(&product) else {
            return false;
        };
        remainder = next;
    }
    false
}
fn lead_term(poly: &MultiPoly) -> Option<(crate::poly::multivar::Monomial, Rat)> {
    poly.terms()
        .iter()
        .max_by_key(|(monomial, _)| (total_degree(monomial), (*monomial).clone()))
        .map(|(monomial, coefficient)| (monomial.clone(), coefficient.clone()))
}
fn total_degree(monomial: &crate::poly::multivar::Monomial) -> u32 {
    monomial
        .values()
        .fold(0, |total, exponent| total.saturating_add(*exponent))
}
fn divides(
    divisor: &crate::poly::multivar::Monomial,
    target: &crate::poly::multivar::Monomial,
) -> bool {
    divisor.iter().all(|(var, exponent)| {
        target
            .get(var)
            .is_some_and(|available| available >= exponent)
    })
}
fn subtract_monomial(
    target: &crate::poly::multivar::Monomial,
    divisor: &crate::poly::multivar::Monomial,
) -> Option<crate::poly::multivar::Monomial> {
    let mut result = target.clone();
    for (var, exponent) in divisor {
        let remaining = result.get(var)?.checked_sub(*exponent)?;
        if remaining == 0 {
            result.remove(var);
        } else {
            result.insert(var.clone(), remaining);
        }
    }
    Some(result)
}
pub(crate) fn monomial_term(
    monomial: &crate::poly::multivar::Monomial,
    coefficient: &Rat,
) -> Option<MultiPoly> {
    let mut term = MultiPoly::constant(coefficient.clone());
    for (var, exponent) in monomial {
        term = term
            .checked_mul(&MultiPoly::var(var.clone()).checked_pow(*exponent).ok()?)
            .ok()?;
    }
    Some(term)
}

pub(super) fn poly_of(expr: &Expr) -> Option<MultiPoly> {
    MultiPoly::from_expr(&rewrite_constants(expr))
        .ok()
        .flatten()
}
