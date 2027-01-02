//! Exact quadratic polynomial operands for callers that need coefficients
//! and canonical step expressions alongside independent proof replay.
//! Expressions with excluded points or denominators are outside this route.

use crate::{Budget, Error, Expr, Rational, Result, Session, compose, latex};
use math_algebra::Poly;
use math_kernel::op;
use std::sync::Arc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Quadratic {
    pub a: Rational,
    pub b: Rational,
    pub c: Rational,
}

impl Quadratic {
    pub fn constant(value: Rational) -> Self {
        Self {
            a: Rational::zero(),
            b: Rational::zero(),
            c: value,
        }
    }

    pub fn affine(slope: Rational, intercept: Rational) -> Self {
        Self {
            a: Rational::zero(),
            b: slope,
            c: intercept,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero() && self.c.is_zero()
    }

    pub fn is_quadratic(&self) -> bool {
        !self.a.is_zero()
    }

    pub fn neg(&self) -> Self {
        Self {
            a: self.a.neg(),
            b: self.b.neg(),
            c: self.c.neg(),
        }
    }

    pub fn at(&self, x: &Rational, b: &mut Budget) -> Result<Rational> {
        let linear = self.a.mul(x, b)?.add(&self.b, b)?;
        Ok(linear.mul(x, b)?.add(&self.c, b)?)
    }

    pub fn difference(&self, rhs: &Self, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            a: self.a.sub(&rhs.a, b)?,
            b: self.b.sub(&rhs.b, b)?,
            c: self.c.sub(&rhs.c, b)?,
        })
    }

    pub fn scale(&self, factor: &Rational, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            a: self.a.mul(factor, b)?,
            b: self.b.mul(factor, b)?,
            c: self.c.mul(factor, b)?,
        })
    }

    pub fn discriminant(&self, b: &mut Budget) -> Result<Rational> {
        let b2 = self.b.mul(&self.b, b)?;
        let four_ac = Rational::from(4).mul(&self.a, b)?.mul(&self.c, b)?;
        Ok(b2.sub(&four_ac, b)?)
    }

    pub fn vertex_x(&self, b: &mut Budget) -> Result<Option<Rational>> {
        if self.a.is_zero() {
            return Ok(None);
        }
        let two_a = Rational::from(2).mul(&self.a, b)?;
        Ok(Some(self.b.neg().div(&two_a, b)?))
    }

    fn read(x: &Expr, name: &str, b: &mut Budget) -> Result<Option<Self>> {
        let f = match math_algebra::reduce(x, name, b) {
            Ok(f) => f,
            Err(math_algebra::Error::Unsupported(_)) => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        if f.guards().next().is_some()
            || !f.denominator().is_one()
            || f.numerator().degree().is_some_and(|d| d > 2)
        {
            return Ok(None);
        }
        Ok(Some(Self {
            a: f.numerator().coefficient(2),
            b: f.numerator().coefficient(1),
            c: f.numerator().coefficient(0),
        }))
    }
}

/// Exact polynomial decomposition of a quadratic equality. Extraction is a
/// search step; callers must certify derived propositions independently.
#[derive(Clone, Debug)]
pub struct QuadraticEquation {
    pub source: String,
    pub variable: String,
    pub left: Quadratic,
    pub right: Quadratic,
    name: Arc<str>,
}

impl QuadraticEquation {
    fn expression(&self, poly: &Quadratic, b: &mut Budget) -> Result<Expr> {
        let p = Poly::from_coefficients(vec![poly.c.clone(), poly.b.clone(), poly.a.clone()]);
        Ok(p.to_expr(&self.name, b)?)
    }

    fn shifted_linear(&self, shift: &Rational, b: &mut Budget) -> Result<Expr> {
        let p = Poly::from_coefficients(vec![shift.clone(), Rational::one()]);
        Ok(p.to_expr(&self.name, b)?)
    }

    pub fn term(&self, poly: &Quadratic, b: &mut Budget) -> Result<String> {
        Ok(latex(&self.expression(poly, b)?, b)?)
    }

    pub fn equation(&self, left: &Quadratic, right: &Quadratic, b: &mut Budget) -> Result<String> {
        let l = self.expression(left, b)?;
        let r = self.expression(right, b)?;
        Ok(latex(&compose::call(op::EQ, &[&l, &r], b)?, b)?)
    }

    /// Format `(x + shift)^2 = rhs` in canonical LaTeX.
    pub fn completed_square(
        &self,
        shift: &Rational,
        rhs: &Rational,
        b: &mut Budget,
    ) -> Result<String> {
        let base = self.shifted_linear(shift, b)?;
        let two = compose::number("2", b)?;
        let square = compose::call(op::POW, &[&base, &two], b)?;
        let right = rhs.to_expr(b)?;
        Ok(latex(&compose::call(op::EQ, &[&square, &right], b)?, b)?)
    }

    /// Format `x + shift = -s \lor x + shift = s` for positive `radicand`,
    /// where `s` is the simplified principal square root of `radicand`.
    pub fn square_root_branches(
        &self,
        shift: &Rational,
        radicand: &Rational,
        b: &mut Budget,
    ) -> Result<String> {
        if !radicand.sign().is_gt() {
            return Err(Error::Invalid(
                "square root branches need positive radicand",
            ));
        }
        let lhs = self.shifted_linear(shift, b)?;
        let (neg_s, pos_s) = signed_sqrt_exprs(radicand, b)?;
        let low = compose::call(op::EQ, &[&lhs, &neg_s], b)?;
        let high = compose::call(op::EQ, &[&lhs, &pos_s], b)?;
        Ok(latex(&compose::call(op::OR, &[&low, &high], b)?, b)?)
    }

    /// Format isolated roots `center - s`, `center + s` and their disjunction
    /// `x = r1 \lor x = r2` for positive `radicand`.
    pub fn isolated_roots(
        &self,
        center: &Rational,
        radicand: &Rational,
        b: &mut Budget,
    ) -> Result<([String; 2], String)> {
        if !radicand.sign().is_gt() {
            return Err(Error::Invalid("isolated roots need positive radicand"));
        }
        let (low_expr, high_expr) = if let Some(root) = radicand.exact_sqrt(b)? {
            (
                center.sub(&root, b)?.to_expr(b)?,
                center.add(&root, b)?.to_expr(b)?,
            )
        } else if center.is_zero() {
            signed_sqrt_exprs(radicand, b)?
        } else {
            let s = sqrt_expr(radicand, b)?;
            let m = center.to_expr(b)?;
            (
                compose::call(op::SUB, &[&m, &s], b)?,
                compose::call(op::ADD, &[&m, &s], b)?,
            )
        };
        let var = self.shifted_linear(&Rational::zero(), b)?;
        let low_eq = compose::call(op::EQ, &[&var, &low_expr], b)?;
        let high_eq = compose::call(op::EQ, &[&var, &high_expr], b)?;
        let both = compose::call(op::OR, &[&low_eq, &high_eq], b)?;
        Ok((
            [latex(&low_expr, b)?, latex(&high_expr, b)?],
            latex(&both, b)?,
        ))
    }
}

fn sqrt_expr(radicand: &Rational, b: &mut Budget) -> Result<Expr> {
    if let Some(exact) = radicand.exact_sqrt(b)? {
        return Ok(exact.to_expr(b)?);
    }
    let den = Rational::decimal(&radicand.denominator(), b)?;
    if !den.is_one()
        && let Some(d_root) = den.exact_sqrt(b)?
    {
        let num = Rational::decimal(&radicand.numerator(), b)?;
        let top = compose::call(op::SQRT, &[&num.to_expr(b)?], b)?;
        let bot = d_root.to_expr(b)?;
        return compose::call(op::DIV, &[&top, &bot], b);
    }
    compose::call(op::SQRT, &[&radicand.to_expr(b)?], b)
}

fn signed_sqrt_exprs(radicand: &Rational, b: &mut Budget) -> Result<(Expr, Expr)> {
    if let Some(exact) = radicand.exact_sqrt(b)? {
        return Ok((exact.neg().to_expr(b)?, exact.to_expr(b)?));
    }
    let pos = sqrt_expr(radicand, b)?;
    let neg = compose::call(op::NEG, &[&pos], b)?;
    Ok((neg, pos))
}

impl Session {
    /// Recognize a single equality of total polynomials over Q with degree
    /// at most two on each side and degree two on at least one side.
    pub fn quadratic_equation(
        &self,
        source: &str,
        b: &mut Budget,
    ) -> Result<Option<QuadraticEquation>> {
        let original = self.parse(source, b)?;
        let Some((op::EQ, left_expr, right_expr)) = compose::relation(&original)? else {
            return Ok(None);
        };
        let names = original.names(b)?;
        if names.len() != 1 {
            return Ok(None);
        }
        let name = names
            .into_iter()
            .next()
            .ok_or(Error::Invariant("missing free name"))?;
        if self.variable().is_some_and(|x| x != name.as_ref()) {
            return Ok(None);
        }
        let Some(left) = Quadratic::read(&left_expr, &name, b)? else {
            return Ok(None);
        };
        let Some(right) = Quadratic::read(&right_expr, &name, b)? else {
            return Ok(None);
        };
        if !left.is_quadratic() && !right.is_quadratic() {
            return Ok(None);
        }
        Ok(Some(QuadraticEquation {
            source: latex(&original, b)?,
            variable: Self::target_latex(&name, b)?,
            left,
            right,
            name,
        }))
    }
}
