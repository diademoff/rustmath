//! Rational-expression combination and cancellation over `Q(var)`.
//!
//! Expressions are folded into a single numerator/denominator pair, every
//! explicit denominator is remembered as a non-vanishing guard, and the
//! resulting fraction is reduced to a monic denominator.

use crate::ast::{Expr, MAX_EXPR_NODES, SymbolId, Unsupported};
use crate::canon::eval::{as_int, to_unsupported};
use crate::num::Rat;

use super::unipoly::UniPoly;

/// A reduced rational expression with the domain guards it collected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RationalForm {
    /// Numerator polynomial.
    pub numer: UniPoly,
    /// Monic non-zero denominator polynomial.
    pub denom: UniPoly,
    /// Non-constant original denominators that must stay non-zero.
    pub guards: Vec<Expr>,
}

struct Collected {
    numer: UniPoly,
    denom: UniPoly,
    guards: Vec<Expr>,
}

/// Combines and cancels a univariate rational expression in `var`.
pub fn extract_rational(expr: &Expr, var: &SymbolId) -> Result<Option<RationalForm>, Unsupported> {
    if expr.node_count() > MAX_EXPR_NODES {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    let Some(collected) = collect(expr, var)? else {
        return Ok(None);
    };
    if collected.denom.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    let gcd = collected.numer.checked_gcd(&collected.denom)?;
    let (mut numer, mut denom) = if gcd.degree().is_some_and(|degree| degree > 0) {
        (
            collected.numer.checked_div_rem(&gcd)?.0,
            collected.denom.checked_div_rem(&gcd)?.0,
        )
    } else {
        (collected.numer, collected.denom)
    };
    let Some(leading) = denom.leading_coeff() else {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    };
    let leading = leading.clone();
    if !leading.is_one() {
        let inverse = leading.checked_recip().map_err(to_unsupported)?;
        numer = numer.checked_scale(&inverse)?;
        denom = denom.checked_scale(&inverse)?;
    }
    Ok(Some(RationalForm {
        numer,
        denom,
        guards: collected.guards,
    }))
}

/// Renders a rational form as `numer` or `numer * denom^(-1)`.
pub fn rational_to_expr(form: &RationalForm, var: &SymbolId) -> Expr {
    let numer = form.numer.to_expr(var);
    if form.denom == UniPoly::one() {
        numer
    } else {
        Expr::mul(vec![
            numer,
            Expr::pow(form.denom.to_expr(var), Expr::int(-1)),
        ])
    }
}

fn collect(expr: &Expr, var: &SymbolId) -> Result<Option<Collected>, Unsupported> {
    match expr {
        Expr::Int(value) => constant(Rat::from_int(value.clone())),
        Expr::Rat(value) => constant(value.clone()),
        Expr::Symbol(name) if name == var => Ok(Some(Collected {
            numer: UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()])?,
            denom: UniPoly::one(),
            guards: Vec::new(),
        })),
        Expr::Add(items) => collect_add(items, var),
        Expr::Mul(items) => collect_mul(items, var),
        Expr::Pow(base, exponent) => collect_pow(base, exponent, var),
        _ => Ok(None),
    }
}

fn constant(value: Rat) -> Result<Option<Collected>, Unsupported> {
    Ok(Some(Collected {
        numer: UniPoly::constant(value),
        denom: UniPoly::one(),
        guards: Vec::new(),
    }))
}

fn collect_add(items: &[Expr], var: &SymbolId) -> Result<Option<Collected>, Unsupported> {
    let mut accumulated = Collected {
        numer: UniPoly::zero(),
        denom: UniPoly::one(),
        guards: Vec::new(),
    };
    for item in items {
        let Some(term) = collect(item, var)? else {
            return Ok(None);
        };
        let left = accumulated
            .numer
            .checked_mul(&term.denom)?
            .checked_add(&term.numer.checked_mul(&accumulated.denom)?)?;
        let denom = accumulated.denom.checked_mul(&term.denom)?;
        let mut guards = accumulated.guards;
        merge_guards(&mut guards, term.guards);
        accumulated = Collected {
            numer: left,
            denom,
            guards,
        };
    }
    Ok(Some(accumulated))
}

fn collect_mul(items: &[Expr], var: &SymbolId) -> Result<Option<Collected>, Unsupported> {
    let mut accumulated = Collected {
        numer: UniPoly::one(),
        denom: UniPoly::one(),
        guards: Vec::new(),
    };
    for item in items {
        let Some(term) = collect(item, var)? else {
            return Ok(None);
        };
        let numer = accumulated.numer.checked_mul(&term.numer)?;
        let denom = accumulated.denom.checked_mul(&term.denom)?;
        let mut guards = accumulated.guards;
        merge_guards(&mut guards, term.guards);
        accumulated = Collected {
            numer,
            denom,
            guards,
        };
    }
    Ok(Some(accumulated))
}

fn collect_pow(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
) -> Result<Option<Collected>, Unsupported> {
    let Some(power) = as_int(exponent).and_then(|value| value.to_i64()) else {
        return Ok(None);
    };
    let Some(mut value) = collect(base, var)? else {
        return Ok(None);
    };
    if power == 0 {
        if value.numer.is_zero() {
            return Err(Unsupported::OutOfScope("indeterminate_zero_pow_zero"));
        }
        value.numer = UniPoly::one();
        value.denom = UniPoly::one();
        return Ok(Some(value));
    }
    if power > 0 {
        let exponent = u32::try_from(power)
            .map_err(|_| Unsupported::OutOfScope("polynomial_degree_exceeded"))?;
        value.numer = pow_poly(&value.numer, exponent)?;
        value.denom = pow_poly(&value.denom, exponent)?;
        return Ok(Some(value));
    }
    if value.numer.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    let exponent = u32::try_from(power.unsigned_abs())
        .map_err(|_| Unsupported::OutOfScope("polynomial_degree_exceeded"))?;
    let numer = pow_poly(&value.denom, exponent)?;
    let denom = pow_poly(&value.numer, exponent)?;
    if value.numer.degree().is_some_and(|degree| degree > 0) {
        let guard = value.numer.to_expr(var);
        if !value.guards.contains(&guard) {
            value.guards.push(guard);
        }
    }
    Ok(Some(Collected {
        numer,
        denom,
        guards: value.guards,
    }))
}

fn pow_poly(p: &UniPoly, exponent: u32) -> Result<UniPoly, Unsupported> {
    if exponent == 0 {
        return Ok(UniPoly::one());
    }
    if p.is_zero() {
        return Ok(UniPoly::zero());
    }
    if p.degree() == Some(0) {
        let base = p.coeff(0);
        let exp_i32 = i32::try_from(exponent)
            .map_err(|_| Unsupported::OutOfScope("integer_bit_budget_exceeded"))?;
        let val = base
            .checked_pow(exp_i32)
            .map_err(|_| Unsupported::OutOfScope("integer_bit_budget_exceeded"))?;
        return Ok(UniPoly::constant(val));
    }
    let deg = p.degree().unwrap_or(0);
    if deg.saturating_mul(exponent as usize) > crate::poly::MAX_POLY_DEGREE {
        return Err(Unsupported::OutOfScope("polynomial_degree_exceeded"));
    }
    let mut result = UniPoly::one();
    let mut base = p.clone();
    let mut exp = exponent;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result.checked_mul(&base)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.checked_mul(&base)?;
        }
    }
    Ok(result)
}

fn merge_guards(target: &mut Vec<Expr>, source: Vec<Expr>) {
    for guard in source {
        if !target.contains(&guard) {
            target.push(guard);
        }
    }
}
