//! Rational-expression combination and cancellation over `Q(var)`.
//!
//! Expressions are folded into a single numerator/denominator pair, every
//! explicit denominator is remembered as a non-vanishing guard, and the
//! resulting fraction is reduced to a monic denominator.

use crate::ast::{Expr, FuncKind, MAX_EXPR_NODES, SymbolId, Unsupported};
use crate::canon::eval::to_unsupported;
use crate::num::Rat;

use super::multivar::MultiPoly;
use super::unipoly::UniPoly;

/// Extracts a multivariate rational expression `expr` as `(numerator, denominator)`
/// over `Q[x_1, ..., x_n]`, returning `Ok(None)` for non-rational nodes.
pub fn extract_multivar_rational(
    expr: &Expr,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    if expr.node_count() > MAX_EXPR_NODES {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    let Some((n, d)) = collect_multi(expr, 0)? else {
        return Ok(None);
    };
    if d.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    Ok(Some((n, d)))
}

fn collect_multi(expr: &Expr, depth: usize) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    if depth > 48 {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Ok(Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        ))),
        Expr::Rat(v) => Ok(Some((MultiPoly::constant(v.clone()), MultiPoly::one()))),
        Expr::Symbol(s) => Ok(Some((MultiPoly::var(s.clone()), MultiPoly::one()))),
        Expr::Add(xs) => {
            let mut num = MultiPoly::zero();
            let mut den = MultiPoly::one();
            for x in xs {
                let Some((n, d)) = collect_multi(x, next)? else {
                    return Ok(None);
                };
                if den == d {
                    num = num.checked_add(&n)?;
                } else {
                    num = num.checked_mul(&d)?.checked_add(&n.checked_mul(&den)?)?;
                    den = den.checked_mul(&d)?;
                }
            }
            Ok(Some((num, den)))
        }
        Expr::Mul(xs) => {
            let mut num = MultiPoly::one();
            let mut den = MultiPoly::one();
            for x in xs {
                let Some((n, d)) = collect_multi(x, next)? else {
                    return Ok(None);
                };
                num = num.checked_mul(&n)?;
                den = den.checked_mul(&d)?;
            }
            Ok(Some((num, den)))
        }
        Expr::Pow(b, e) => collect_multi_pow(b, e, next),
        _ => Ok(None),
    }
}

fn collect_multi_pow(
    b: &Expr,
    e: &Expr,
    next: usize,
) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let Some((bn, bd)) = collect_multi(b, next)? else {
        return Ok(None);
    };
    let Some(k) = crate::canon::eval::as_rat(e)
        .filter(Rat::is_integer)
        .and_then(|r| r.numer().to_i64())
        .filter(|k| k.unsigned_abs() <= 16)
    else {
        return Ok(None);
    };
    let p = u32::try_from(k.unsigned_abs()).unwrap_or(0);
    if k >= 0 {
        Ok(Some((bn.checked_pow(p)?, bd.checked_pow(p)?)))
    } else if bn.is_zero() {
        Err(Unsupported::OutOfScope("division_by_zero"))
    } else {
        Ok(Some((bd.checked_pow(p)?, bn.checked_pow(p)?)))
    }
}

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

/// Combines a univariate rational expression over its polynomial LCD without
/// cancelling common factors between numerator and denominator.
pub fn lcd_cleared_numerator(expr: &Expr, var: &SymbolId) -> Result<Option<UniPoly>, Unsupported> {
    if expr.node_count() > MAX_EXPR_NODES {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    let Some(collected) = collect_lcd(expr, var)? else {
        return Ok(None);
    };
    if collected.denom.is_zero() {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    let Some(leading) = collected.denom.leading_coeff() else {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    };
    let numer = if leading.is_one() {
        collected.numer
    } else {
        let inverse = leading.checked_recip().map_err(to_unsupported)?;
        collected.numer.checked_scale(&inverse)?
    };
    Ok(Some(numer))
}

fn collect_lcd(expr: &Expr, var: &SymbolId) -> Result<Option<Collected>, Unsupported> {
    let Expr::Add(items) = expr else {
        return collect(expr, var);
    };
    let mut acc = Collected {
        numer: UniPoly::zero(),
        denom: UniPoly::one(),
        guards: Vec::new(),
    };
    for item in items {
        let Some(term) = collect_lcd(item, var)? else {
            return Ok(None);
        };
        let gcd = acc.denom.checked_gcd(&term.denom)?;
        let term_scale = term.denom.checked_div_rem(&gcd)?.0;
        let acc_scale = acc.denom.checked_div_rem(&gcd)?.0;
        let left = acc.numer.checked_mul(&term_scale)?;
        let right = term.numer.checked_mul(&acc_scale)?;
        acc.numer = left.checked_add(&right)?;
        acc.denom = acc.denom.checked_mul(&term_scale)?;
    }
    Ok(Some(acc))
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
        // Sign charts read the original operands before the mixed-number step.
        Expr::Func(FuncKind::Mixed, args) => {
            let [Expr::Int(w), Expr::Int(n), Expr::Int(d)] = args.as_slice() else {
                return Ok(None);
            };
            if w.is_negative() || n.is_negative() || !d.is_positive() {
                return Ok(None);
            }
            let part = Rat::new(n.clone(), d.clone()).map_err(to_unsupported)?;
            constant(
                Rat::from_int(w.clone())
                    .checked_add(&part)
                    .map_err(to_unsupported)?,
            )
        }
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

fn signed_int_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        Expr::Mul(items) => match items.as_slice() {
            [Expr::Int(a), Expr::Int(b)] => a.to_i64()?.checked_mul(b.to_i64()?),
            _ => None,
        },
        _ => None,
    }
}

fn collect_pow(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
) -> Result<Option<Collected>, Unsupported> {
    let Some(power) = signed_int_i64(exponent) else {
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
