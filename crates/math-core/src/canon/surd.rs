//! Exact arithmetic in the quadratic field `Q(sqrt(d))`.
//!
//! A value is stored as `a + b * sqrt(d)` with `a, b` rational and `d` a
//! square-free positive integer (or `1` when `b == 0`). This is enough to
//! normalize every irrational root of a real quadratic equation exactly.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Unsupported};
use crate::num::{Int, Rat};

use super::MAX_EXPR_DEPTH;
use super::eval::{as_int, as_rat, rat_to_expr, to_unsupported};

/// Convenience alias used by the sorter and verification layers.
pub type Surd = QuadSurd;

/// An element `a + b * sqrt(d)` of `Q(sqrt(d))`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct QuadSurd {
    a: Rat,
    b: Rat,
    d: Int,
}
impl QuadSurd {
    /// Builds a normalized element, extracting square factors of `d`.
    pub fn new(a: Rat, b: Rat, d: Int) -> Result<Self, Unsupported> {
        if b.is_zero() {
            return Ok(Self {
                a,
                b,
                d: Int::one(),
            });
        }
        if d.is_zero() || d.is_negative() {
            return Err(Unsupported::OutOfScope("non_real_power"));
        }
        if d.is_one() {
            let sum = a.checked_add(&b).map_err(to_unsupported)?;
            return Ok(Self {
                a: sum,
                b: Rat::zero(),
                d: Int::one(),
            });
        }
        let (factor, radicand) = d.square_free_part().map_err(to_unsupported)?;
        let scaled = b
            .checked_mul(&Rat::from_int(factor))
            .map_err(to_unsupported)?;
        if radicand.is_one() {
            let sum = a.checked_add(&scaled).map_err(to_unsupported)?;
            Ok(Self {
                a: sum,
                b: Rat::zero(),
                d: Int::one(),
            })
        } else {
            Ok(Self {
                a,
                b: scaled,
                d: radicand,
            })
        }
    }
    /// Wraps a rational as an element of the field.
    #[must_use]
    pub fn from_rat(value: &Rat) -> Self {
        Self {
            a: value.clone(),
            b: Rat::zero(),
            d: Int::one(),
        }
    }
    /// Builds `sqrt(n)`, extracting the largest square factor.
    pub fn from_sqrt_int(n: &Int) -> Result<Self, Unsupported> {
        if n.is_negative() {
            return Err(Unsupported::OutOfScope("non_real_power"));
        }
        let (factor, radicand) = n.square_free_part().map_err(to_unsupported)?;
        Self::new(Rat::zero(), Rat::from_int(factor), radicand)
    }
    /// Builds `sqrt(r)` using `sqrt(p/q) = sqrt(p*q) / q`.
    pub fn from_sqrt_rat(value: &Rat) -> Result<Self, Unsupported> {
        if value.is_negative() {
            return Err(Unsupported::OutOfScope("non_real_power"));
        }
        let product = value
            .numer()
            .checked_mul(&value.denom())
            .map_err(to_unsupported)?;
        let root = Self::from_sqrt_int(&product)?;
        let scale = Rat::new(Int::one(), value.denom()).map_err(to_unsupported)?;
        root.checked_mul(&Self::from_rat(&scale))
    }
    /// Returns the rational part.
    #[must_use]
    pub fn a(&self) -> &Rat {
        &self.a
    }
    /// Returns the radical coefficient.
    #[must_use]
    pub fn b(&self) -> &Rat {
        &self.b
    }
    /// Returns the square-free radicand (`1` for rationals).
    #[must_use]
    pub fn d(&self) -> &Int {
        &self.d
    }
    /// Returns true when the value is exactly zero.
    #[must_use]
    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
    /// Adds two elements with the same radicand.
    pub fn checked_add(&self, other: &Self) -> Result<Self, Unsupported> {
        let d = self.common_d(other)?;
        let a = self.a.checked_add(&other.a).map_err(to_unsupported)?;
        let b = self.b.checked_add(&other.b).map_err(to_unsupported)?;
        Self::new(a, b, d)
    }
    /// Subtracts two elements with the same radicand.
    pub fn checked_sub(&self, other: &Self) -> Result<Self, Unsupported> {
        let d = self.common_d(other)?;
        let a = self.a.checked_sub(&other.a).map_err(to_unsupported)?;
        let b = self.b.checked_sub(&other.b).map_err(to_unsupported)?;
        Self::new(a, b, d)
    }
    /// Multiplies two elements with the same radicand, or two pure surds.
    pub fn checked_mul(&self, other: &Self) -> Result<Self, Unsupported> {
        if self.a.is_zero() && other.a.is_zero() && !self.b.is_zero() && !other.b.is_zero() {
            let coeff = self.b.checked_mul(&other.b).map_err(to_unsupported)?;
            let rad = self.d.checked_mul(&other.d).map_err(to_unsupported)?;
            return Self::new(Rat::zero(), coeff, rad);
        }
        let d = self.common_d(other)?;
        let radicand = Rat::from_int(d.clone());
        let cross = self
            .b
            .checked_mul(&other.b)
            .map_err(to_unsupported)?
            .checked_mul(&radicand)
            .map_err(to_unsupported)?;
        let a = self
            .a
            .checked_mul(&other.a)
            .map_err(to_unsupported)?
            .checked_add(&cross)
            .map_err(to_unsupported)?;
        let left = self.a.checked_mul(&other.b).map_err(to_unsupported)?;
        let right = self.b.checked_mul(&other.a).map_err(to_unsupported)?;
        let b = left.checked_add(&right).map_err(to_unsupported)?;
        Self::new(a, b, d)
    }
    /// Divides by rationalizing the denominator.
    pub fn checked_div(&self, other: &Self) -> Result<Self, Unsupported> {
        if other.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        if other.b.is_zero() {
            let a = self.a.checked_div(&other.a).map_err(to_unsupported)?;
            let b = self.b.checked_div(&other.a).map_err(to_unsupported)?;
            return Self::new(a, b, self.d.clone());
        }
        if self.a.is_zero() && other.a.is_zero() && !self.b.is_zero() {
            let denom = other
                .b
                .checked_mul(&Rat::from_int(other.d.clone()))
                .map_err(to_unsupported)?;
            let coeff = self.b.checked_div(&denom).map_err(to_unsupported)?;
            let rad = self.d.checked_mul(&other.d).map_err(to_unsupported)?;
            return Self::new(Rat::zero(), coeff, rad);
        }
        let d = self.common_d(other)?;
        let radicand = Rat::from_int(d.clone());
        let norm = other
            .a
            .checked_mul(&other.a)
            .map_err(to_unsupported)?
            .checked_sub(
                &other
                    .b
                    .checked_mul(&other.b)
                    .map_err(to_unsupported)?
                    .checked_mul(&radicand)
                    .map_err(to_unsupported)?,
            )
            .map_err(to_unsupported)?;
        if norm.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        let a = self
            .a
            .checked_mul(&other.a)
            .map_err(to_unsupported)?
            .checked_sub(
                &self
                    .b
                    .checked_mul(&other.b)
                    .map_err(to_unsupported)?
                    .checked_mul(&radicand)
                    .map_err(to_unsupported)?,
            )
            .map_err(to_unsupported)?;
        let left = self.b.checked_mul(&other.a).map_err(to_unsupported)?;
        let right = self.a.checked_mul(&other.b).map_err(to_unsupported)?;
        let b = left.checked_sub(&right).map_err(to_unsupported)?;
        Self::new(
            a.checked_div(&norm).map_err(to_unsupported)?,
            b.checked_div(&norm).map_err(to_unsupported)?,
            d,
        )
    }
    /// Raises to a non-negative integer power by repeated squaring.
    pub fn checked_pow(&self, exponent: u32) -> Result<Self, Unsupported> {
        if self.b.is_zero() {
            let exp = i32::try_from(exponent)
                .map_err(|_| Unsupported::OutOfScope("bit_budget_exceeded"))?;
            return Ok(Self::from_rat(
                &self.a.checked_pow(exp).map_err(to_unsupported)?,
            ));
        }
        if exponent > 2048 {
            return Err(Unsupported::OutOfScope("bit_budget_exceeded"));
        }
        let mut result = Self::from_rat(&Rat::one());
        let mut base = self.clone();
        let mut power = exponent;
        while power > 0 {
            if power & 1 == 1 {
                result = result.checked_mul(&base)?;
            }
            power >>= 1;
            if power > 0 {
                base = base.checked_mul(&base)?;
            }
        }
        Ok(result)
    }
    /// Compares two surds exactly in the real order, without floating point.
    ///
    /// # Errors
    ///
    /// Returns [`Unsupported`] when an intermediate exact operation exceeds the
    /// integer bit budget.
    pub fn cmp_real(&self, other: &Self) -> Result<Ordering, Unsupported> {
        super::interval::cmp_quads(self, other)
    }
    /// Returns the exact real sign of this surd.
    ///
    /// # Errors
    ///
    /// Returns [`Unsupported`] when an intermediate exact operation exceeds the
    /// integer bit budget.
    pub fn sign_real(&self) -> Result<Ordering, Unsupported> {
        super::interval::sign_single(&self.a, &self.b, &self.d)
    }
    /// Renders the value as a canonical expression.
    #[must_use]
    pub fn to_expr(&self) -> Expr {
        let rational = rat_to_expr(&self.a);
        if self.b.is_zero() {
            return rational;
        }
        let sqrt = Expr::func(FuncKind::Sqrt, vec![Expr::Int(self.d.clone())]);
        let radical = if self.b.is_one() {
            sqrt
        } else if self.b == Rat::from_i64(-1) {
            Expr::mul(vec![Expr::int(-1), sqrt])
        } else {
            Expr::mul(vec![rat_to_expr(&self.b), sqrt])
        };
        if self.a.is_zero() {
            radical
        } else {
            Expr::add(vec![rational, radical])
        }
    }
    /// Attempts to interpret an expression as an exact quadratic surd.
    ///
    /// Returns `Ok(None)` for expressions that are not exact real numbers in
    /// some `Q(sqrt(d))`, such as symbols, `pi`, or irrational roots.
    pub fn try_from_expr(expr: &Expr) -> Result<Option<Self>, Unsupported> {
        from_expr(expr, 0)
    }
    fn common_d(&self, other: &Self) -> Result<Int, Unsupported> {
        if self.b.is_zero() {
            Ok(other.d.clone())
        } else if other.b.is_zero() || self.d == other.d {
            Ok(self.d.clone())
        } else {
            Err(Unsupported::OutOfScope("incompatible_surds"))
        }
    }
}
fn from_expr(expr: &Expr, depth: usize) -> Result<Option<QuadSurd>, Unsupported> {
    if depth > MAX_EXPR_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(Some(QuadSurd::from_rat(&Rat::from_int(value.clone())))),
        Expr::Rat(value) => Ok(Some(QuadSurd::from_rat(value))),
        Expr::Add(items) => fold_sum(items, next),
        Expr::Mul(items) => fold_product(items, next),
        Expr::Pow(base, exponent) => fold_power(base, exponent, next),
        Expr::Func(kind, args) if kind == &FuncKind::Sqrt && args.len() == 1 => {
            sqrt_expr(&args[0], next)
        }
        _ => Ok(None),
    }
}
fn fold_sum(items: &[Expr], depth: usize) -> Result<Option<QuadSurd>, Unsupported> {
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for item in items {
        let Some(value) = from_expr(item, depth)? else {
            return Ok(None);
        };
        total = match total.checked_add(&value) {
            Ok(sum) => sum,
            Err(Unsupported::OutOfScope("incompatible_surds")) => return Ok(None),
            Err(err) => return Err(err),
        };
    }
    Ok(Some(total))
}
fn fold_product(items: &[Expr], depth: usize) -> Result<Option<QuadSurd>, Unsupported> {
    let mut total = QuadSurd::from_rat(&Rat::one());
    for item in items {
        let Some(value) = from_expr(item, depth)? else {
            return Ok(None);
        };
        total = match total.checked_mul(&value) {
            Ok(prod) => prod,
            Err(Unsupported::OutOfScope("incompatible_surds")) => return Ok(None),
            Err(err) => return Err(err),
        };
    }
    Ok(Some(total))
}
fn fold_power(base: &Expr, exponent: &Expr, depth: usize) -> Result<Option<QuadSurd>, Unsupported> {
    if as_rat(exponent)
        .is_some_and(|value| value.numer().is_one() && value.denom() == Int::from_i64(2))
    {
        return sqrt_expr(base, depth);
    }
    let Some(power) = as_int(exponent) else {
        return Ok(None);
    };
    let Some(value) = from_expr(base, depth)? else {
        return Ok(None);
    };
    let Some(power) = power.to_i64().and_then(|n| i32::try_from(n).ok()) else {
        return Ok(None);
    };
    let result = if power >= 0 {
        value.checked_pow(power.unsigned_abs())?
    } else {
        QuadSurd::from_rat(&Rat::one()).checked_div(&value.checked_pow(power.unsigned_abs())?)?
    };
    Ok(Some(result))
}
fn sqrt_expr(argument: &Expr, depth: usize) -> Result<Option<QuadSurd>, Unsupported> {
    match argument {
        Expr::Int(value) if !value.is_negative() => Ok(Some(QuadSurd::from_sqrt_int(value)?)),
        Expr::Rat(value) if !value.is_negative() => Ok(Some(QuadSurd::from_sqrt_rat(value)?)),
        _ => {
            let Some(value) = from_expr(argument, depth)? else {
                return Ok(None);
            };
            if value.b().is_zero() && !value.a().is_negative() {
                Ok(Some(QuadSurd::from_sqrt_rat(value.a())?))
            } else {
                Ok(None)
            }
        }
    }
}
