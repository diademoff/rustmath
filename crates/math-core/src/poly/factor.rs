//! Exact univariate factorization over `Q` with budgeted rational-root search
//! and exact biquadratic/cube-pattern splittings.
use super::unipoly::UniPoly;
use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::eval::{rat_to_expr, to_unsupported};
use crate::num::{Int, Rat};
use std::collections::BTreeSet;
/// Maximum number of rational-root candidates examined before giving up.
pub const MAX_RRT_CANDIDATES: usize = 1_024;
/// Absolute coefficient ceiling for the rational-root search.
pub const MAX_FACTOR_COEFF_ABS: i64 = 1_000_000_000;
/// One monic factor and its multiplicity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Factor {
    /// Monic factor of degree at least one.
    pub poly: UniPoly,
    pub multiplicity: u32,
}
/// Complete factorization `content * prod(factor^multiplicity)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Factorization {
    /// Leading coefficient stripped from the input.
    pub content: Rat,
    /// Deterministically sorted monic factors.
    pub factors: Vec<Factor>,
}
/// Yun's square-free decomposition over `Q`.
pub fn square_free_decomposition(p: &UniPoly) -> Result<Vec<Factor>, Unsupported> {
    if p.is_zero() {
        return Ok(Vec::new());
    }
    let monic = p.monic()?;
    if monic.degree().is_none_or(|degree| degree == 0) {
        return Ok(Vec::new());
    }
    let derivative = monic.derivative()?;
    let common = monic.checked_gcd(&derivative)?;
    let mut b = monic.checked_div_rem(&common)?.0;
    let mut d = derivative
        .checked_div_rem(&common)?
        .0
        .checked_sub(&b.derivative()?)?;
    let mut factors = Vec::new();
    let mut multiplicity: u32 = 1;
    while b.degree().is_some_and(|degree| degree > 0) {
        let factor = b.checked_gcd(&d)?;
        let next_b = b.checked_div_rem(&factor)?.0;
        let next_d = d
            .checked_div_rem(&factor)?
            .0
            .checked_sub(&next_b.derivative()?)?;
        if factor.degree().is_some_and(|degree| degree > 0) {
            factors.push(Factor {
                poly: factor.monic()?,
                multiplicity,
            });
        }
        b = next_b;
        d = next_d;
        multiplicity = multiplicity.saturating_add(1);
    }
    Ok(sort_and_coalesce(factors))
}
/// Returns all rational roots with their exact multiplicities.
pub fn rational_roots(p: &UniPoly) -> Result<Vec<(Rat, u32)>, Unsupported> {
    rational_roots_and_quotient(p).map(|(roots, _)| roots)
}
/// Factors a polynomial into a content and sorted monic factors.
pub fn factor_unipoly(p: &UniPoly) -> Result<Factorization, Unsupported> {
    let content = p.coeffs().last().cloned().unwrap_or_else(Rat::zero);
    if content.is_zero() {
        return Ok(Factorization {
            content: Rat::zero(),
            factors: Vec::new(),
        });
    }
    let monic = p.monic()?;
    let mut factors = Vec::new();
    for component in square_free_decomposition(&monic)? {
        for factor in factor_square_free_component(&component.poly)? {
            let multiplicity = factor
                .multiplicity
                .checked_mul(component.multiplicity)
                .ok_or(Unsupported::OutOfScope("factor_budget_exceeded"))?;
            factors.push(Factor {
                poly: factor.poly,
                multiplicity,
            });
        }
    }
    Ok(Factorization {
        content,
        factors: sort_and_coalesce(factors),
    })
}
/// Renders a factorization as a product expression in `var`.
pub fn factorization_to_expr(f: &Factorization, var: &SymbolId) -> Expr {
    if f.content.is_zero() {
        return Expr::int(0);
    }
    let mut factors = Vec::new();
    if !f.content.is_one() {
        factors.push(rat_to_expr(&f.content));
    }
    for factor in &f.factors {
        let base = factor.poly.to_expr(var);
        factors.push(if factor.multiplicity == 1 {
            base
        } else {
            Expr::pow(base, Expr::int(i64::from(factor.multiplicity)))
        });
    }
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(1)),
        _ => Expr::mul(factors),
    }
}
fn factor_square_free_component(p: &UniPoly) -> Result<Vec<Factor>, Unsupported> {
    let (roots, remaining) = rational_roots_and_quotient(p)?;
    let mut factors = Vec::with_capacity(roots.len().saturating_add(1));
    for (root, multiplicity) in roots {
        factors.push(Factor {
            poly: linear_factor(&root)?,
            multiplicity,
        });
    }
    factors.extend(split_special(remaining)?);
    Ok(factors)
}
fn rational_roots_and_quotient(p: &UniPoly) -> Result<(Vec<(Rat, u32)>, UniPoly), Unsupported> {
    let mut roots = Vec::new();
    let mut remaining = extract_zero_root(p, &mut roots)?;
    if remaining.degree().is_none_or(|degree| degree == 0) {
        return Ok((roots, remaining));
    }
    for candidate in root_candidates(&remaining)? {
        let mut multiplicity = 0u32;
        while remaining.eval_rat(&candidate)?.is_zero() {
            let (quotient, remainder) = remaining.checked_div_rem(&linear_factor(&candidate)?)?;
            if !remainder.is_zero() {
                return Err(Unsupported::OutOfScope("factor_internal_error"));
            }
            remaining = quotient;
            multiplicity = multiplicity.saturating_add(1);
            if remaining.degree().is_none_or(|degree| degree == 0) {
                break;
            }
        }
        if multiplicity > 0 {
            roots.push((candidate, multiplicity));
        }
        if remaining.degree().is_none_or(|degree| degree == 0) {
            break;
        }
    }
    Ok((roots, remaining))
}
fn extract_zero_root(p: &UniPoly, roots: &mut Vec<(Rat, u32)>) -> Result<UniPoly, Unsupported> {
    let mut remaining = p.clone();
    let mut zeros = 0u32;
    while remaining.degree().is_some_and(|degree| degree > 0) && remaining.coeff(0).is_zero() {
        let shifted = remaining.coeffs().get(1..).unwrap_or(&[]).to_vec();
        remaining = UniPoly::from_coeffs(shifted)?;
        zeros = zeros.saturating_add(1);
    }
    if zeros > 0 {
        roots.push((Rat::zero(), zeros));
    }
    Ok(remaining)
}
fn root_candidates(p: &UniPoly) -> Result<Vec<Rat>, Unsupported> {
    let (_, ints) = p.primitive_int_coeffs()?;
    let (Some(constant), Some(leading)) = (ints.first(), ints.last()) else {
        return Ok(Vec::new());
    };
    let limit = Int::from_i64(MAX_FACTOR_COEFF_ABS);
    let constant_abs = constant.abs();
    let leading_abs = leading.abs();
    if constant_abs > limit || leading_abs > limit {
        return Err(Unsupported::OutOfScope("factor_budget_exceeded"));
    }
    let (Some(constant), Some(leading)) = (constant_abs.to_i64(), leading_abs.to_i64()) else {
        return Err(Unsupported::OutOfScope("factor_budget_exceeded"));
    };
    let numerators = positive_divisors(constant);
    let denominators = positive_divisors(leading);
    let mut seen = BTreeSet::new();
    for numerator in numerators {
        for &denominator in &denominators {
            for sign in [1i64, -1i64] {
                let candidate = Rat::new(
                    Int::from_i64(sign.saturating_mul(numerator)),
                    Int::from_i64(denominator),
                )
                .map_err(to_unsupported)?;
                if seen.insert(candidate) && seen.len() > MAX_RRT_CANDIDATES {
                    return Err(Unsupported::OutOfScope("factor_budget_exceeded"));
                }
            }
        }
    }
    Ok(seen.into_iter().collect())
}
fn positive_divisors(n: i64) -> Vec<i64> {
    let mut divisors = Vec::new();
    if n <= 0 {
        return divisors;
    }
    let mut divisor = 1i64;
    while divisor.saturating_mul(divisor) <= n {
        if n % divisor == 0 {
            divisors.push(divisor);
            let paired = n / divisor;
            if paired != divisor {
                divisors.push(paired);
            }
        }
        divisor += 1;
    }
    divisors.sort_unstable();
    divisors
}
fn linear_factor(root: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![root.neg_val(), Rat::one()])
}
fn split_special(p: UniPoly) -> Result<Vec<Factor>, Unsupported> {
    if p.degree().is_none_or(|degree| degree == 0) {
        return Ok(Vec::new());
    }
    if p.degree() == Some(4)
        && p.coeff(3).is_zero()
        && p.coeff(1).is_zero()
        && let Some(parts) = split_biquadratic(&p)?
    {
        return split_parts(parts);
    }
    if p.degree() == Some(6)
        && is_sextic_pattern(&p)
        && let Some(parts) = split_sextic(&p)?
    {
        return split_parts(parts);
    }
    Ok(vec![Factor {
        poly: p,
        multiplicity: 1,
    }])
}
fn split_parts(parts: Vec<UniPoly>) -> Result<Vec<Factor>, Unsupported> {
    let mut factors = Vec::new();
    for part in parts {
        factors.extend(split_special(part)?);
    }
    Ok(factors)
}
fn split_biquadratic(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let in_u = UniPoly::from_coeffs(vec![p.coeff(0), p.coeff(2), Rat::one()])?;
    let roots = rational_roots(&in_u)?;
    if !roots.is_empty() {
        return Ok(Some(divide_roots(p, &roots, quadratic_factor)?));
    }
    let Some(s) = exact_sqrt(&p.coeff(0))? else {
        return Ok(None);
    };
    let t_squared = Rat::from_i64(2)
        .checked_mul(&s)
        .map_err(to_unsupported)?
        .checked_sub(&p.coeff(2))
        .map_err(to_unsupported)?;
    let Some(t) = exact_sqrt(&t_squared)? else {
        return Ok(None);
    };
    let left = UniPoly::from_coeffs(vec![s.clone(), t.neg_val(), Rat::one()])?;
    let right = UniPoly::from_coeffs(vec![s, t, Rat::one()])?;
    Ok(Some(vec![left, right]))
}
fn split_sextic(p: &UniPoly) -> Result<Option<Vec<UniPoly>>, Unsupported> {
    let constant = p.coeff(0);
    let cube = p.coeff(3);
    let in_u = UniPoly::from_coeffs(vec![constant.clone(), cube.clone(), Rat::one()])?;
    let roots = rational_roots(&in_u)?;
    if !roots.is_empty() {
        return Ok(Some(divide_roots(p, &roots, cubic_factor)?));
    }
    if !cube.is_zero() {
        return Ok(None);
    }
    let in_square = UniPoly::from_coeffs(vec![constant, Rat::zero(), Rat::zero(), Rat::one()])?;
    let roots = rational_roots(&in_square)?;
    if roots.is_empty() {
        return Ok(None);
    }
    Ok(Some(divide_roots(p, &roots, quadratic_factor)?))
}
fn divide_roots(
    p: &UniPoly,
    roots: &[(Rat, u32)],
    make: impl Fn(&Rat) -> Result<UniPoly, Unsupported>,
) -> Result<Vec<UniPoly>, Unsupported> {
    let mut remaining = p.clone();
    let mut parts = Vec::new();
    for (root, multiplicity) in roots {
        let factor = make(root)?;
        for _ in 0..*multiplicity {
            let (quotient, remainder) = remaining.checked_div_rem(&factor)?;
            if !remainder.is_zero() {
                return Err(Unsupported::OutOfScope("factor_internal_error"));
            }
            parts.push(factor.clone());
            remaining = quotient;
        }
    }
    if remaining.degree().is_some_and(|degree| degree > 0) {
        parts.push(remaining);
    }
    Ok(parts)
}
fn is_sextic_pattern(p: &UniPoly) -> bool {
    p.coeff(5).is_zero() && p.coeff(4).is_zero() && p.coeff(2).is_zero() && p.coeff(1).is_zero()
}
fn quadratic_factor(root: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![root.neg_val(), Rat::zero(), Rat::one()])
}
fn cubic_factor(root: &Rat) -> Result<UniPoly, Unsupported> {
    UniPoly::from_coeffs(vec![root.neg_val(), Rat::zero(), Rat::zero(), Rat::one()])
}
fn exact_sqrt(value: &Rat) -> Result<Option<Rat>, Unsupported> {
    if value.is_negative() {
        return Ok(None);
    }
    value.checked_exact_sqrt().map_err(to_unsupported)
}
fn sort_and_coalesce(mut factors: Vec<Factor>) -> Vec<Factor> {
    factors.sort_by(|left, right| {
        left.poly
            .degree()
            .cmp(&right.poly.degree())
            .then_with(|| left.poly.coeffs().cmp(right.poly.coeffs()))
    });
    let mut merged: Vec<Factor> = Vec::new();
    for factor in factors {
        match merged.last_mut() {
            Some(last) if last.poly == factor.poly => {
                last.multiplicity = last.multiplicity.saturating_add(factor.multiplicity);
            }
            _ => merged.push(factor),
        }
    }
    merged
}
