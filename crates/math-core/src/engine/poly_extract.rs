//! Exact polynomial and rational extraction shared by the expression plans.

use std::collections::BTreeMap;

use crate::ast::{Constraint, Expr, SymbolId, Unsupported};
use crate::canon::canon_expand;
use crate::num::{NumError, Rat};
use crate::poly::factor::{factor_unipoly, factorization_to_expr};
use crate::poly::rational::{extract_rational, rational_to_expr};
use crate::poly::unipoly::UniPoly;

/// Expands an equation residual into a degree-to-rational-coefficient map.
///
/// # Errors
///
/// Propagates canonicalization and numeric failures.
pub(crate) fn polynomial_coefficients(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let Some(residual) = equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = canon_expand(&residual)?;
    polynomial_map(&expanded, var, 0)
}

/// Expands an expression into a degree-to-rational-coefficient map.
///
/// # Errors
///
/// Propagates canonicalization and numeric failures.
pub(crate) fn expression_coefficients(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let expanded = canon_expand(expr)?;
    polynomial_map(&expanded, var, 0)
}

pub(crate) fn equation_residual(problem: &Expr) -> Option<Expr> {
    match problem {
        Expr::Rel(crate::ast::RelOp::Eq, left, right) => Some(Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ])),
        _ => None,
    }
}

fn polynomial_map(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    if depth > MAX_POLY_DEPTH {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(Some(constant_map(Rat::from_int(value.clone())))),
        Expr::Rat(value) => Ok(Some(constant_map(value.clone()))),
        Expr::Symbol(name) if name == var => {
            let mut map = BTreeMap::new();
            map.insert(1, Rat::one());
            Ok(Some(map))
        }
        Expr::Symbol(_)
        | Expr::Const(_)
        | Expr::Func(_, _)
        | Expr::Rel(_, _, _)
        | Expr::System(_)
        | Expr::Opaque(_)
        | Expr::Deriv { .. }
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. } => Ok(None),
        Expr::Add(items) => fold_sum(items, var, next),
        Expr::Mul(items) => fold_product(items, var, next),
        Expr::Pow(base, exponent) => fold_power(base, exponent, var, next),
    }
}

fn fold_sum(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let mut total = BTreeMap::new();
    for item in items {
        let Some(map) = polynomial_map(item, var, depth)? else {
            return Ok(None);
        };
        add_into(&mut total, &map)?;
    }
    clean(&mut total);
    Ok(Some(total))
}

fn fold_product(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let mut total = constant_map(Rat::one());
    for item in items {
        let Some(map) = polynomial_map(item, var, depth)? else {
            return Ok(None);
        };
        let Some(product) = multiply_maps(&total, &map)? else {
            return Ok(None);
        };
        total = product;
    }
    clean(&mut total);
    Ok(Some(total))
}

fn fold_power(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let Expr::Int(power) = exponent else {
        return Ok(None);
    };
    let Some(power) = power.to_i64().and_then(|value| u32::try_from(value).ok()) else {
        return Ok(None);
    };
    if power > MAX_POLY_DEGREE {
        return Ok(None);
    }
    let Some(base) = polynomial_map(base, var, depth)? else {
        return Ok(None);
    };
    let mut total = constant_map(Rat::one());
    for _ in 0..power {
        let Some(product) = multiply_maps(&total, &base)? else {
            return Ok(None);
        };
        total = product;
    }
    clean(&mut total);
    Ok(Some(total))
}

fn constant_map(value: Rat) -> BTreeMap<u32, Rat> {
    let mut map = BTreeMap::new();
    if !value.is_zero() {
        map.insert(0, value);
    }
    map
}

fn add_into(
    target: &mut BTreeMap<u32, Rat>,
    source: &BTreeMap<u32, Rat>,
) -> Result<(), Unsupported> {
    for (degree, value) in source {
        let entry = target.entry(*degree).or_insert_with(Rat::zero);
        *entry = entry.checked_add(value).map_err(num_error)?;
    }
    Ok(())
}

fn multiply_maps(
    left: &BTreeMap<u32, Rat>,
    right: &BTreeMap<u32, Rat>,
) -> Result<Option<BTreeMap<u32, Rat>>, Unsupported> {
    let mut product = BTreeMap::new();
    for (left_degree, left_value) in left {
        for (right_degree, right_value) in right {
            let degree = left_degree
                .checked_add(*right_degree)
                .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
            if degree > MAX_POLY_DEGREE {
                return Ok(None);
            }
            let value = left_value.checked_mul(right_value).map_err(num_error)?;
            let entry = product.entry(degree).or_insert_with(Rat::zero);
            *entry = entry.checked_add(&value).map_err(num_error)?;
        }
    }
    clean(&mut product);
    Ok(Some(product))
}

fn clean(map: &mut BTreeMap<u32, Rat>) {
    map.retain(|_, value| !value.is_zero());
}

pub(crate) fn degree_of(coefficients: &BTreeMap<u32, Rat>) -> u8 {
    coefficients
        .iter()
        .filter(|(_, value)| !value.is_zero())
        .map(|(degree, _)| *degree)
        .max()
        .and_then(|degree| u8::try_from(degree).ok())
        .unwrap_or(0)
}

/// Returns one coefficient, or zero when the degree is absent.
pub(crate) fn coefficient(coefficients: &BTreeMap<u32, Rat>, degree: u32) -> Rat {
    coefficients.get(&degree).cloned().unwrap_or_else(Rat::zero)
}

/// Renders an exact rational as an expression.
pub(crate) fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

/// Maps a numeric budget failure onto the public error type.
pub(crate) fn num_error(_error: NumError) -> Unsupported {
    Unsupported::OutOfScope("integer_bit_budget_exceeded")
}

/// True when `factor_unipoly` splits the polynomial non-trivially.
pub(crate) fn has_nontrivial_factorization(
    expr: &Expr,
    var: &SymbolId,
) -> Result<bool, Unsupported> {
    let expanded = canon_expand(expr)?;
    let Some(poly) = UniPoly::from_expr(&expanded, var)? else {
        return Ok(false);
    };
    let factorization = factor_unipoly(&poly)?;
    Ok(factorization.factors.len() >= 2
        || factorization
            .factors
            .iter()
            .any(|factor| factor.multiplicity >= 2))
}

/// Renders the exact factorization of an expanded polynomial expression.
pub(crate) fn factored_expression(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let expanded = canon_expand(expr)?;
    let Some(poly) = UniPoly::from_expr(&expanded, var)? else {
        return Ok(None);
    };
    let factorization = factor_unipoly(&poly)?;
    let nontrivial = factorization.factors.len() >= 2
        || factorization
            .factors
            .iter()
            .any(|factor| factor.multiplicity >= 2);
    if !nontrivial {
        return Ok(None);
    }
    Ok(Some(factorization_to_expr(&factorization, var)))
}

/// One rational rewrite together with the guards it requires.
pub(crate) struct RationalRewrite {
    pub(crate) after: Expr,
    pub(crate) guards: Vec<Constraint>,
}

/// Combines a rational expression and reports every non-vanishing guard.
pub(crate) fn rational_rewrite(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<RationalRewrite>, Unsupported> {
    let Some(form) = extract_rational(expr, var)? else {
        return Ok(None);
    };
    let mut guards = form
        .guards
        .iter()
        .cloned()
        .map(Constraint::non_zero)
        .collect::<Vec<_>>();
    let denom = form.denom.to_expr(var);
    if form.denom != UniPoly::one() {
        let constraint = Constraint::non_zero(denom);
        if !guards.contains(&constraint) {
            guards.push(constraint);
        }
    }
    Ok(Some(RationalRewrite {
        after: rational_to_expr(&form, var),
        guards,
    }))
}

/// Hard polynomial degree budget for coefficient extraction.
const MAX_POLY_DEGREE: u32 = 8;
/// Maximum structural recursion depth for coefficient extraction.
const MAX_POLY_DEPTH: usize = 8;
