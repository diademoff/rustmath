//! Independent exact evaluator for `verify`.
//!
//! Expressions become polynomials with `QuadSurd` coefficients; this is
//! deliberately separate from `canon` and trusts no rule metadata.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval;
use super::rational_eval;

/// One monomial: a sorted variable-to-exponent map.
pub(crate) type Monomial = BTreeMap<SymbolId, i32>;

/// A polynomial/rational expression with exact quadratic-surd coefficients.
pub(crate) type Polynomial = BTreeMap<Monomial, QuadSurd>;

const MAX_EVAL_DEPTH: usize = 256;
const MAX_POLY_TERMS: usize = 256;
const MAX_BINOMIAL_POW: u32 = 32;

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

/// True when `expr` uses an operator whose real-domain rewrite rules are unsound on `C`.
pub(crate) fn contains_real_only_op(expr: &Expr) -> bool {
    match expr {
        Expr::Func(
            FuncKind::Abs
            | FuncKind::Sqrt
            | FuncKind::Root
            | FuncKind::Sign
            | FuncKind::Ln
            | FuncKind::Log10
            | FuncKind::Log,
            _,
        ) => true,
        Expr::Pow(base, exp) => {
            !matches!(exp.as_ref(), Expr::Int(_))
                || contains_real_only_op(base)
                || contains_real_only_op(exp)
        }
        _ => expr.any_child(contains_real_only_op),
    }
}

/// Base-set-aware algebraic equality check; never applies real-only reductions on `C`.
pub(crate) fn eval_diff_is_zero_in(
    left: &Expr,
    right: &Expr,
    base_set: crate::ast::BaseSet,
) -> bool {
    if base_set != crate::ast::BaseSet::Complex {
        return eval_diff_is_zero(left, right)
            || super::calc_deriv_equiv::equivalent_in_domain(
                left,
                right,
                &crate::ast::Domain::real(),
            );
    }
    if left == right {
        return !super::complex_poly_equiv::has_undefined_complex_atom(left, 0);
    }
    if let (Expr::Rel(op1, l1, r1), Expr::Rel(op2, l2, r2)) = (left, right) {
        return op1 == op2
            && eval_diff_is_zero_in(l1, l2, base_set)
            && eval_diff_is_zero_in(r1, r2, base_set);
    }
    if contains_real_only_op(left) || contains_real_only_op(right) {
        return false;
    }
    match difference(left, right) {
        Ok(Some(poly)) if poly.is_empty() => true,
        Ok(None) => {
            rational_eval::rational_diff_is_zero(left, right)
                || super::complex_poly_equiv::complex_poly_trig_zero(left, right)
        }
        _ => super::complex_poly_equiv::complex_poly_trig_zero(left, right),
    }
}

/// True when the two expressions are algebraically equal, including after
/// clearing rational denominators.
pub(crate) fn eval_diff_is_zero(left: &Expr, right: &Expr) -> bool {
    if left.free_symbols().is_empty()
        && right.free_symbols().is_empty()
        && let (Some(a), Some(b)) = (
            exact_eval::constant_expr_value(left),
            exact_eval::constant_expr_value(right),
        )
    {
        return a == b;
    }
    if let (Some(a), Some(b)) = (
        exact_eval::power_normal_form(left),
        exact_eval::power_normal_form(right),
    ) && a == b
    {
        return true;
    }
    if let (Some(left), Some(right)) = (
        super::log_normal::linear(left),
        super::log_normal::linear(right),
    ) && left == right
    {
        return true;
    }
    let left = exact_eval::reduction(left).unwrap_or_else(|| left.clone());
    let right = exact_eval::reduction(right).unwrap_or_else(|| right.clone());
    if left == right || super::multisurd::structurally_congruent(&left, &right, 0) {
        return true;
    }
    match difference(&left, &right) {
        Ok(Some(poly)) if poly.is_empty() => true,
        Ok(Some(_)) => {
            (contains_log_call(&left) || contains_log_call(&right))
                && rational_eval::rational_diff_is_zero(&left, &right)
        }
        Ok(None) => {
            rational_eval::rational_diff_is_zero(&left, &right)
                || super::sym_exp_verify::equivalent(&left, &right)
        }
        Err(_) => false,
    }
}

fn contains_log_call(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _)
    ) || expr.any_child(contains_log_call)
}

/// Structural or algebraic equality, treating equations by their residual.
pub(crate) fn equivalent(left: &Expr, right: &Expr) -> bool {
    if left == right {
        return true;
    }
    match (left, right) {
        (Expr::Rel(RelOp::Eq, l1, r1), Expr::Rel(RelOp::Eq, l2, r2)) => eval_diff_is_zero(
            &super::solution::difference_expr(l1, r1),
            &super::solution::difference_expr(l2, r2),
        ),
        _ => eval_diff_is_zero(left, right),
    }
}

/// Evaluates an expression to a constant in `Q(sqrt(d))`, if possible.
pub(crate) fn constant_value(expr: &Expr) -> Option<QuadSurd> {
    if !expr.free_symbols().is_empty() && !super::trig_equiv_norm::poly_within_term_budget(expr, 32)
    {
        return None;
    }
    let poly = polynomial(expr).ok().flatten()?;
    constant_of(&poly)
}

/// Evaluates the original equation at `point` substituted for `var`.
pub(crate) fn residual_at(problem: &Expr, var: &SymbolId, point: &Expr) -> Option<QuadSurd> {
    super::exact_eval::residual_at(problem, var, point)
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
        Expr::Func(_, _) => reduced(expr, next),
        Expr::Const(MathConst::Pi) => Ok(Some(symbol_poly(&const_atom("pi")))),
        Expr::Const(MathConst::E) => Ok(Some(symbol_poly(&const_atom("exp")))),
        Expr::Const(_) | Expr::Rel(_, _, _) | Expr::System(_) | Expr::Opaque(_) => Ok(None),
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            Ok(None)
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => Ok(None),
    }
}

fn reduced(expr: &Expr, depth: usize) -> Result<Option<Polynomial>, Unsupported> {
    match exact_eval::reduction(expr) {
        Some(simplified) if &simplified != expr => build(&simplified, depth),
        _ => Ok(None),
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
    if let Some(simplified) = exact_eval::power_reduction(base, exponent)
        && simplified != *base
    {
        return build(&simplified, depth);
    }
    let Some(power) = as_int(exponent) else {
        if base.free_symbols().is_empty()
            && exponent.free_symbols().is_empty()
            && let Some(value) =
                exact_eval::constant_expr_value(&Expr::pow(base.clone(), exponent.clone()))
        {
            return Ok(Some(constant_poly(value)));
        }
        return Ok(None);
    };
    let Some(power) = power.to_i64().and_then(|n| i32::try_from(n).ok()) else {
        return Ok(None);
    };
    if let Expr::Mul(factors) = base
        && (1..=64).contains(&power)
    {
        let mut total = constant_poly(one_surd());
        for factor in factors {
            let powered = Expr::pow(factor.clone(), exponent.clone());
            let Some(poly) = build(&powered, depth)? else {
                return Ok(None);
            };
            total = mul_poly(&total, &poly)?;
        }
        return Ok(Some(total));
    }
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
    let value = match QuadSurd::try_from_expr(expr)? {
        Some(value) => value,
        None => match exact_eval::constant_expr_value(expr) {
            Some(value) => value,
            None => return Ok(None),
        },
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

/// Anonymous positive atom standing for a transcendental constant in `verify`.
pub(crate) fn const_atom(name: &str) -> SymbolId {
    SymbolId::new(format!("\u{1}{name}"))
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

pub(crate) fn add_poly(left: &Polynomial, right: &Polynomial) -> Result<Polynomial, Unsupported> {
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

pub(crate) fn sub_poly(left: &Polynomial, right: &Polynomial) -> Result<Polynomial, Unsupported> {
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

pub(crate) fn mul_poly(left: &Polynomial, right: &Polynomial) -> Result<Polynomial, Unsupported> {
    if left.len().saturating_mul(right.len()) > MAX_POLY_TERMS * 4 {
        return Err(Unsupported::OutOfScope("verify_poly_budget"));
    }
    let mut out = Polynomial::new();
    for (left_monomial, left_coefficient) in left {
        for (right_monomial, right_coefficient) in right {
            let Some(monomial) = mul_monomial(left_monomial, right_monomial) else {
                return Err(Unsupported::OutOfScope("verify_exponent_overflow"));
            };
            let coefficient = left_coefficient.checked_mul(right_coefficient)?;
            if coefficient.is_zero() {
                continue;
            }
            match out.get(&monomial) {
                Some(existing) => {
                    let sum = existing.checked_add(&coefficient)?;
                    if sum.is_zero() {
                        out.remove(&monomial);
                    } else {
                        out.insert(monomial, sum);
                    }
                }
                None => {
                    out.insert(monomial, coefficient);
                }
            }
            if out.len() > MAX_POLY_TERMS {
                return Err(Unsupported::OutOfScope("verify_poly_budget"));
            }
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

pub(crate) fn pow_poly(base: &Polynomial, mut exponent: u32) -> Result<Polynomial, Unsupported> {
    if base.len() > 1 && exponent > MAX_BINOMIAL_POW {
        return Err(Unsupported::OutOfScope("verify_poly_budget"));
    }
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

fn as_int(expr: &Expr) -> Option<&Int> {
    match expr {
        Expr::Int(value) => Some(value),
        _ => None,
    }
}
