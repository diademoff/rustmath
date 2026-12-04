//! Independent exact evaluator for `verify`.
//!
//! Expressions are expanded into polynomials with rational functions as keys
//! (a `BTreeMap` from monomials to [`QuadSurd`] coefficients) and with a
//! possibly negative exponent per variable. This is deliberately separate from
//! `canon`: verification never trusts canonicalization or rule metadata.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

/// One monomial: a sorted variable-to-exponent map.
pub(crate) type Monomial = BTreeMap<SymbolId, i32>;

/// A polynomial/rational expression with exact quadratic-surd coefficients.
pub(crate) type Polynomial = BTreeMap<Monomial, QuadSurd>;

const MAX_EVAL_DEPTH: usize = 256;

pub(crate) fn zero_surd() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

pub(crate) fn one_surd() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

/// Expands an expression, returning `None` for non-algebraic subterms.
pub(crate) fn polynomial(expr: &Expr) -> Result<Option<Polynomial>, Unsupported> {
    build(expr, 0)
}

/// Returns the exact polynomial residual `left - right`.
pub(crate) fn difference(left: &Expr, right: &Expr) -> Result<Option<Polynomial>, Unsupported> {
    let Some(lhs) = polynomial(left)? else {
        return Ok(None);
    };
    let Some(rhs) = polynomial(right)? else {
        return Ok(None);
    };
    Ok(Some(sub_poly(&lhs, &rhs)?))
}

/// Returns the residual `L - R` of an equation, or `None` for non-equations.
pub(crate) fn equation_residual(problem: &Expr) -> Result<Option<Polynomial>, Unsupported> {
    match problem {
        Expr::Rel(RelOp::Eq, left, right) => difference(left, right),
        _ => Ok(None),
    }
}

/// True when the two expressions are algebraically equal.
pub(crate) fn eval_diff_is_zero(left: &Expr, right: &Expr) -> bool {
    matches!(difference(left, right), Ok(Some(poly)) if poly.is_empty())
}

/// Structural or algebraic equality, treating equations by their residual.
pub(crate) fn equivalent(left: &Expr, right: &Expr) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => {
            matches!(
                (difference(l1, r1), difference(l2, r2)),
                (Ok(Some(a)), Ok(Some(b))) if sub_poly(&a, &b).is_ok_and(|diff| diff.is_empty())
            )
        }
        _ => eval_diff_is_zero(left, right),
    }
}

/// Evaluates an expression to a constant in `Q(sqrt(d))`, if possible.
pub(crate) fn constant_value(expr: &Expr) -> Option<QuadSurd> {
    let poly = polynomial(expr).ok().flatten()?;
    constant_of(&poly)
}

/// Evaluates the original equation at `point` substituted for `var`.
pub(crate) fn residual_at(problem: &Expr, var: &SymbolId, point: &Expr) -> Option<QuadSurd> {
    let poly = equation_residual(problem).ok().flatten()?;
    let value = QuadSurd::try_from_expr(point).ok().flatten()?;
    eval_at(&poly, var, &value)
}

/// Evaluates an arbitrary expression at `point` substituted for `var`.
pub(crate) fn eval_expr_at(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    let poly = polynomial(expr).ok().flatten()?;
    eval_at(&poly, var, point)
}

fn build(expr: &Expr, depth: usize) -> Result<Option<Polynomial>, Unsupported> {
    if depth > MAX_EVAL_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(Some(constant_poly(QuadSurd::from_rat(&Rat::from_int(
            value.clone(),
        ))))),
        Expr::Rat(value) => Ok(Some(constant_poly(QuadSurd::from_rat(value)))),
        Expr::Symbol(name) => Ok(Some(symbol_poly(name))),
        Expr::Add(items) => fold_sum(items, next),
        Expr::Mul(items) => fold_product(items, next),
        Expr::Pow(base, exponent) => fold_power(base, exponent, next),
        Expr::Func(FuncKind::Sqrt, args) => sqrt_poly(expr, args),
        Expr::Const(_)
        | Expr::Func(_, _)
        | Expr::Rel(_, _, _)
        | Expr::System(_)
        | Expr::Opaque(_) => Ok(None),
    }
}

fn fold_sum(items: &[Expr], depth: usize) -> Result<Option<Polynomial>, Unsupported> {
    let mut total = Polynomial::new();
    for item in items {
        let Some(poly) = build(item, depth)? else {
            return Ok(None);
        };
        total = add_poly(&total, &poly)?;
    }
    Ok(Some(total))
}

fn fold_product(items: &[Expr], depth: usize) -> Result<Option<Polynomial>, Unsupported> {
    let mut total = constant_poly(one_surd());
    for item in items {
        let Some(poly) = build(item, depth)? else {
            return Ok(None);
        };
        total = mul_poly(&total, &poly)?;
    }
    Ok(Some(total))
}

fn fold_power(
    base: &Expr,
    exponent: &Expr,
    depth: usize,
) -> Result<Option<Polynomial>, Unsupported> {
    let Some(power) = as_int(exponent) else {
        return Ok(None);
    };
    let Some(power) = power.to_i64().and_then(|n| i32::try_from(n).ok()) else {
        return Ok(None);
    };
    let Some(poly) = build(base, depth)? else {
        return Ok(None);
    };
    if power == 0 {
        return Ok(if poly.is_empty() {
            None
        } else {
            Some(constant_poly(one_surd()))
        });
    }
    if power < 0 {
        let Some(inverse) = reciprocal_poly(&poly)? else {
            return Ok(None);
        };
        return Ok(Some(pow_poly(&inverse, power.unsigned_abs())?));
    }
    Ok(Some(pow_poly(&poly, power.unsigned_abs())?))
}

fn sqrt_poly(expr: &Expr, args: &[Expr]) -> Result<Option<Polynomial>, Unsupported> {
    if args.len() != 1 || !args[0].free_symbols().is_empty() {
        return Ok(None);
    }
    let Some(value) = QuadSurd::try_from_expr(expr)? else {
        return Ok(None);
    };
    Ok(Some(constant_poly(value)))
}

fn constant_poly(value: QuadSurd) -> Polynomial {
    let mut poly = Polynomial::new();
    if !value.is_zero() {
        poly.insert(Monomial::new(), value);
    }
    poly
}

fn symbol_poly(name: &SymbolId) -> Polynomial {
    let mut monomial = Monomial::new();
    monomial.insert(name.clone(), 1);
    let mut poly = Polynomial::new();
    poly.insert(monomial, one_surd());
    poly
}

pub(crate) fn constant_of(poly: &Polynomial) -> Option<QuadSurd> {
    let mut total = zero_surd();
    for (monomial, coefficient) in poly {
        if !monomial.is_empty() {
            return None;
        }
        total = total.checked_add(coefficient).ok()?;
    }
    Some(total)
}

fn add_poly(left: &Polynomial, right: &Polynomial) -> Result<Polynomial, Unsupported> {
    let mut out = left.clone();
    for (monomial, coefficient) in right {
        match out.get(monomial) {
            Some(existing) => {
                let sum = existing.checked_add(coefficient)?;
                if sum.is_zero() {
                    out.remove(monomial);
                } else {
                    out.insert(monomial.clone(), sum);
                }
            }
            None => {
                out.insert(monomial.clone(), coefficient.clone());
            }
        }
    }
    Ok(out)
}

fn sub_poly(left: &Polynomial, right: &Polynomial) -> Result<Polynomial, Unsupported> {
    let negated = right
        .iter()
        .map(|(monomial, coefficient)| {
            coefficient
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
                .map(|value| (monomial.clone(), value))
        })
        .collect::<Result<Polynomial, Unsupported>>()?;
    add_poly(left, &negated)
}

fn mul_poly(left: &Polynomial, right: &Polynomial) -> Result<Polynomial, Unsupported> {
    let mut out = Polynomial::new();
    for (left_monomial, left_coefficient) in left {
        for (right_monomial, right_coefficient) in right {
            let Some(monomial) = mul_monomial(left_monomial, right_monomial) else {
                return Err(Unsupported::OutOfScope("verify_exponent_overflow"));
            };
            let coefficient = left_coefficient.checked_mul(right_coefficient)?;
            let term = constant_poly_with(monomial, coefficient);
            out = add_poly(&out, &term)?;
        }
    }
    Ok(out)
}

fn constant_poly_with(monomial: Monomial, coefficient: QuadSurd) -> Polynomial {
    let mut poly = Polynomial::new();
    if !coefficient.is_zero() {
        poly.insert(monomial, coefficient);
    }
    poly
}

fn mul_monomial(left: &Monomial, right: &Monomial) -> Option<Monomial> {
    let mut out = left.clone();
    for (symbol, exponent) in right {
        let combined = out
            .get(symbol)
            .copied()
            .unwrap_or(0)
            .checked_add(*exponent)?;
        if combined == 0 {
            out.remove(symbol);
        } else {
            out.insert(symbol.clone(), combined);
        }
    }
    Some(out)
}

fn reciprocal_poly(poly: &Polynomial) -> Result<Option<Polynomial>, Unsupported> {
    let mut terms = poly.iter();
    let Some((monomial, coefficient)) = terms.next() else {
        return Ok(None);
    };
    if terms.next().is_some() {
        return Ok(None);
    }
    let inverse = one_surd().checked_div(coefficient)?;
    let mut inverted = Monomial::new();
    for (symbol, exponent) in monomial {
        let Some(negated) = exponent.checked_neg() else {
            return Ok(None);
        };
        inverted.insert(symbol.clone(), negated);
    }
    Ok(Some(constant_poly_with(inverted, inverse)))
}

fn pow_poly(base: &Polynomial, mut exponent: u32) -> Result<Polynomial, Unsupported> {
    let mut result = constant_poly(one_surd());
    let mut square = base.clone();
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = mul_poly(&result, &square)?;
        }
        exponent >>= 1;
        if exponent > 0 {
            square = mul_poly(&square, &square)?;
        }
    }
    Ok(result)
}

fn eval_at(poly: &Polynomial, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    let mut total = zero_surd();
    for (monomial, coefficient) in poly {
        let mut term = coefficient.clone();
        for (symbol, exponent) in monomial {
            if symbol != var {
                return None;
            }
            let power = surd_pow(point, *exponent)?;
            term = term.checked_mul(&power).ok()?;
        }
        total = total.checked_add(&term).ok()?;
    }
    Some(total)
}

fn surd_pow(value: &QuadSurd, exponent: i32) -> Option<QuadSurd> {
    let powered = value.checked_pow(exponent.unsigned_abs()).ok()?;
    if exponent >= 0 {
        Some(powered)
    } else {
        one_surd().checked_div(&powered).ok()
    }
}

fn as_int(expr: &Expr) -> Option<&Int> {
    match expr {
        Expr::Int(value) => Some(value),
        _ => None,
    }
}
