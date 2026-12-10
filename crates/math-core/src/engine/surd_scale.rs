//! Common constant quadratic-surd factor clearing for equations and linear systems.
//!
//! Recognizes univariate polynomials `s * P(x)` and linear system rows
//! `s * (a_1 x_1 + ... + a_n x_n - b)` where `s` is a nonzero constant in
//! `Q(sqrt(d))` and every scaled coefficient is exact rational.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::poly_extract;

const MAX_DEPTH: usize = 64;
const MAX_DEGREE: u32 = 8;

/// Univariate rational coefficients paired with an optional nonzero surd scale factor.
pub(crate) type ScaledCoeffs = (BTreeMap<u32, Rat>, Option<Expr>);
/// Dense linear-system row paired with an optional nonzero surd scale factor.
pub(crate) type ScaledRow = (Vec<Rat>, Option<Expr>);

/// Extracts rational coefficients and an optional nonzero constant surd factor
/// `s` such that `expr == s * P(x)` or `s * expr == P(x)` for a univariate `P`.
pub(crate) fn scaled_univariate_coeffs(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<ScaledCoeffs>, Unsupported> {
    if let Some(map) = poly_extract::expression_coefficients(expr, var)? {
        return Ok(Some((map, None)));
    }
    if expr.free_symbols().iter().any(|sym| sym != var) {
        return Ok(None);
    }
    let expanded = canon_expand(expr)?;
    let Some(surd_map) = surd_poly_map(&expanded, var, 0)? else {
        return Ok(None);
    };
    factor_surd_map(&surd_map)
}

/// Extracts rational coefficients and an optional nonzero constant surd scale
/// factor from an equation residual `L - R = 0`.
pub(crate) fn scaled_equation_coeffs(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<ScaledCoeffs>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    scaled_univariate_coeffs(&residual, var)
}

/// Extracts a dense linear row `[a_0, ..., a_{n-1} | b]` and optional nonzero
/// constant surd scale factor for a linear equation `s * (sum a_i x_i - b) = 0`.
pub(crate) fn scaled_linear_row(
    equation: &Expr,
    vars: &[SymbolId],
) -> Result<Option<ScaledRow>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(equation) else {
        return Ok(None);
    };
    if residual
        .free_symbols()
        .iter()
        .any(|sym| !vars.contains(sym))
    {
        return Ok(None);
    }
    let expanded = canon_expand(&residual)?;
    let mut terms = Vec::new();
    flatten_add(&expanded, &mut terms);
    let mut row = vec![QuadSurd::from_rat(&Rat::zero()); vars.len() + 1];
    for term in terms {
        let Some((slot, coeff)) = linear_term_surd(term, vars)? else {
            return Ok(None);
        };
        let Ok(next) = row[slot].checked_add(&coeff) else {
            return Ok(None);
        };
        row[slot] = next;
    }
    let Some((mut rats, factor)) = scale_surd_slice(&row)? else {
        return Ok(None);
    };
    let last = vars.len();
    rats[last] = rats[last].neg_val();
    Ok(Some((rats, factor)))
}

fn factor_surd_map(map: &BTreeMap<u32, QuadSurd>) -> Result<Option<ScaledCoeffs>, Unsupported> {
    if map.is_empty() {
        return Ok(Some((BTreeMap::new(), None)));
    }
    let keys: Vec<u32> = map.keys().copied().collect();
    let values: Vec<QuadSurd> = map.values().cloned().collect();
    let Some((rats, factor)) = scale_surd_slice(&values)? else {
        return Ok(None);
    };
    let mut out = BTreeMap::new();
    for (deg, val) in keys.into_iter().zip(rats) {
        if !val.is_zero() {
            out.insert(deg, val);
        }
    }
    Ok(Some((out, factor)))
}

fn scale_surd_slice(values: &[QuadSurd]) -> Result<Option<ScaledRow>, Unsupported> {
    let Some(sample) = values.iter().find(|val| !val.b().is_zero()) else {
        let rats = values.iter().map(|val| val.a().clone()).collect();
        return Ok(Some((rats, None)));
    };
    if sample.a().is_zero() {
        return scale_pure_surd(values, sample);
    }
    let mut rats = Vec::with_capacity(values.len());
    for val in values {
        let Ok(ratio) = val.checked_div(sample) else {
            return Ok(None);
        };
        if !ratio.b().is_zero() {
            return Ok(None);
        }
        rats.push(ratio.a().clone());
    }
    Ok(Some((rats, Some(canon(&sample.to_expr())?))))
}

fn scale_pure_surd(
    values: &[QuadSurd],
    sample: &QuadSurd,
) -> Result<Option<ScaledRow>, Unsupported> {
    let d = sample.d().clone();
    let Ok(sqrt_d) = QuadSurd::new(Rat::zero(), Rat::one(), d.clone()) else {
        return Ok(None);
    };
    let mut mul_rats = Vec::with_capacity(values.len());
    let mut div_rats = Vec::with_capacity(values.len());
    let mut prefer_mul = false;
    for val in values {
        if val.is_zero() {
            mul_rats.push(Rat::zero());
            div_rats.push(Rat::zero());
            continue;
        }
        let (Ok(prod), Ok(quot)) = (val.checked_mul(&sqrt_d), val.checked_div(&sqrt_d)) else {
            return Ok(None);
        };
        if !prod.b().is_zero() || !quot.b().is_zero() {
            return Ok(None);
        }
        if prod.a().denom() < quot.a().denom() {
            prefer_mul = true;
        }
        mul_rats.push(prod.a().clone());
        div_rats.push(quot.a().clone());
    }
    let factor = Expr::func(crate::ast::FuncKind::Sqrt, vec![Expr::Int(d)]);
    let chosen = if prefer_mul { mul_rats } else { div_rats };
    Ok(Some((chosen, Some(factor))))
}

fn surd_poly_map(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, QuadSurd>>, Unsupported> {
    if depth > MAX_DEPTH {
        return Ok(None);
    }
    if !expr.free_symbols().contains(var) {
        let Some(val) = QuadSurd::try_from_expr(&canon(expr)?)? else {
            return Ok(None);
        };
        let mut map = BTreeMap::new();
        if !val.is_zero() {
            map.insert(0, val);
        }
        return Ok(Some(map));
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if name == var => {
            let mut map = BTreeMap::new();
            map.insert(1, QuadSurd::from_rat(&Rat::one()));
            Ok(Some(map))
        }
        Expr::Add(items) => fold_sum(items, var, next),
        Expr::Mul(items) => fold_product(items, var, next),
        Expr::Pow(base, exponent) => fold_power(base, exponent, var, next),
        _ => Ok(None),
    }
}

fn fold_sum(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, QuadSurd>>, Unsupported> {
    let mut total: BTreeMap<u32, QuadSurd> = BTreeMap::new();
    for item in items {
        let Some(map) = surd_poly_map(item, var, depth)? else {
            return Ok(None);
        };
        for (deg, val) in map {
            let entry = total
                .entry(deg)
                .or_insert_with(|| QuadSurd::from_rat(&Rat::zero()));
            let Ok(sum) = entry.checked_add(&val) else {
                return Ok(None);
            };
            *entry = sum;
        }
    }
    total.retain(|_, val| !val.is_zero());
    Ok(Some(total))
}

fn fold_product(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, QuadSurd>>, Unsupported> {
    let mut total = BTreeMap::new();
    total.insert(0, QuadSurd::from_rat(&Rat::one()));
    for item in items {
        let Some(map) = surd_poly_map(item, var, depth)? else {
            return Ok(None);
        };
        let Some(product) = multiply_maps(&total, &map)? else {
            return Ok(None);
        };
        total = product;
    }
    Ok(Some(total))
}

fn fold_power(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<BTreeMap<u32, QuadSurd>>, Unsupported> {
    let Expr::Int(power) = exponent else {
        return Ok(None);
    };
    let Some(power) = power.to_i64().and_then(|v| u32::try_from(v).ok()) else {
        return Ok(None);
    };
    if power > MAX_DEGREE {
        return Ok(None);
    }
    let Some(base_map) = surd_poly_map(base, var, depth)? else {
        return Ok(None);
    };
    let mut total = BTreeMap::new();
    total.insert(0, QuadSurd::from_rat(&Rat::one()));
    for _ in 0..power {
        let Some(product) = multiply_maps(&total, &base_map)? else {
            return Ok(None);
        };
        total = product;
    }
    Ok(Some(total))
}

fn multiply_maps(
    left: &BTreeMap<u32, QuadSurd>,
    right: &BTreeMap<u32, QuadSurd>,
) -> Result<Option<BTreeMap<u32, QuadSurd>>, Unsupported> {
    let mut product: BTreeMap<u32, QuadSurd> = BTreeMap::new();
    for (ld, lv) in left {
        for (rd, rv) in right {
            let deg = ld
                .checked_add(*rd)
                .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
            if deg > MAX_DEGREE {
                return Ok(None);
            }
            let Ok(term) = lv.checked_mul(rv) else {
                return Ok(None);
            };
            let entry = product
                .entry(deg)
                .or_insert_with(|| QuadSurd::from_rat(&Rat::zero()));
            let Ok(sum) = entry.checked_add(&term) else {
                return Ok(None);
            };
            *entry = sum;
        }
    }
    product.retain(|_, val| !val.is_zero());
    Ok(Some(product))
}

fn linear_term_surd(
    term: &Expr,
    vars: &[SymbolId],
) -> Result<Option<(usize, QuadSurd)>, Unsupported> {
    if term.free_symbols().is_empty() {
        let Some(val) = QuadSurd::try_from_expr(&canon(term)?)? else {
            return Ok(None);
        };
        return Ok(Some((vars.len(), val)));
    }
    let mut factors = Vec::new();
    flatten_mul(term, &mut factors);
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    let mut selected = None;
    for factor in factors {
        if let Expr::Symbol(name) = factor
            && let Some(index) = vars.iter().position(|candidate| candidate == name)
        {
            if selected.replace(index).is_some() {
                return Ok(None);
            }
            continue;
        }
        if !factor.free_symbols().is_empty() {
            return Ok(None);
        }
        let Some(val) = QuadSurd::try_from_expr(&canon(factor)?)? else {
            return Ok(None);
        };
        let Ok(next) = coeff.checked_mul(&val) else {
            return Ok(None);
        };
        coeff = next;
    }
    Ok(selected.map(|slot| (slot, coeff)))
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out);
            }
        }
        other => out.push(other),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul(item, out);
            }
        }
        other => out.push(other),
    }
}
