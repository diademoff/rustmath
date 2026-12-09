//! Limit extraction, substitution and the `1^inf` exponential form.

use crate::ast::{Expr, LimitDir, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::{taylor, taylor_series};

/// One parsed limit problem.
#[derive(Clone, Debug)]
pub(crate) struct LimitData {
    pub(crate) body: Expr,
    pub(crate) var: SymbolId,
    pub(crate) point: Expr,
    pub(crate) dir: LimitDir,
}

/// Exact outcome of one limit strategy.
#[derive(Clone, Debug)]
pub(crate) enum LimitValue {
    /// Finite exact value.
    Finite(Expr),
    /// Diverges to positive infinity.
    PosInfinity,
    /// Diverges to negative infinity.
    NegInfinity,
    /// The two-sided values disagree.
    DoesNotExist,
}

/// Extracts the limit body, variable, point and direction.
pub(crate) fn extract(current: &Expr, target: Option<&SymbolId>) -> Option<LimitData> {
    let Expr::Limit {
        body,
        var,
        point,
        dir,
    } = current
    else {
        return None;
    };
    let var = var.clone().or_else(|| target.cloned())?;
    Some(LimitData {
        body: body.as_ref().clone(),
        var,
        point: point.as_ref().clone(),
        dir: *dir,
    })
}

/// Rewrites `expr` as `value`.
pub(crate) fn substitute(expr: &Expr, var: &SymbolId, value: &Expr) -> Expr {
    match expr {
        Expr::Symbol(name) if name == var => value.clone(),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, var, value),
            substitute(exponent, var, value),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, var, value))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, var, value))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| substitute(arg, var, value)).collect(),
        ),
        Expr::Rel(op, left, right) => Expr::rel(
            *op,
            substitute(left, var, value),
            substitute(right, var, value),
        ),
        _ => expr.clone(),
    }
}

/// Collapses nested integer powers so limit bodies expose one flat exponent.
pub(crate) fn flatten_powers(expr: &Expr) -> Expr {
    let rebuilt = match expr {
        Expr::Pow(base, exponent) => Expr::pow(flatten_powers(base), flatten_powers(exponent)),
        Expr::Mul(items) => Expr::mul(items.iter().map(flatten_powers).collect()),
        Expr::Add(items) => Expr::add(items.iter().map(flatten_powers).collect()),
        Expr::Func(kind, args) => Expr::func(*kind, args.iter().map(flatten_powers).collect()),
        _ => return expr.clone(),
    };
    let Expr::Pow(base, exponent) = &rebuilt else {
        return rebuilt;
    };
    let Expr::Pow(inner_base, inner_power) = base.as_ref() else {
        return rebuilt;
    };
    let Some(outer) = as_rat(exponent) else {
        return rebuilt;
    };
    if !outer.is_integer() {
        return rebuilt;
    }
    if let Some(inner) = as_rat(inner_power) {
        if !inner.is_integer() {
            return rebuilt;
        }
        let Some(combined) = outer.checked_mul(&inner).ok() else {
            return rebuilt;
        };
        return Expr::pow(inner_base.as_ref().clone(), rat_expr(&combined));
    }
    if matches!(inner_base.as_ref(), Expr::Const(MathConst::E)) {
        let combined = Expr::mul(vec![rat_expr(&outer), inner_power.as_ref().clone()]);
        return Expr::pow(inner_base.as_ref().clone(), combined);
    }
    rebuilt
}

/// Returns the exact rational value of a variable-free expression.
pub(crate) fn constant_value(expr: &Expr) -> Option<Rat> {
    taylor::constant_value(expr)
}

/// Evaluates `expr` at a rational point, or returns `None` when undefined.
pub(crate) fn value_at(expr: &Expr, var: &SymbolId, x0: &Rat) -> Option<Rat> {
    let substituted = substitute(expr, var, &rat_expr(x0));
    let value = canon(&substituted).ok()?;
    as_rat(&value)
}

/// Builds an exact expression from a rational.
pub(crate) fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

pub(crate) fn power_infinity(body: &Expr, var: &SymbolId, positive: bool) -> Option<LimitValue> {
    let (consts, base, exponent) = split_scaled_power(body, var)?;
    let _ = positive;
    let existing = body.free_symbols();
    let mut u = SymbolId::new("__limit_u");
    let mut suffix = 1usize;
    while existing.contains(&u) {
        u = SymbolId::new(format!("__limit_u_{suffix}"));
        suffix += 1;
    }
    let inverse = Expr::pow(Expr::Symbol(u.clone()), Expr::int(-1));
    let slope = if let Some(rational_slope) = rational_base_slope(base, var) {
        rational_slope
    } else {
        let base_inv = canon(&substitute(base, var, &inverse)).ok()?;
        let base_series = taylor::series_of(&base_inv, &u, &Rat::zero(), 1)?;
        if !base_series.coeff(0).is_one() {
            return None;
        }
        base_series.coeff(1)
    };
    let exponent = canon(&substitute(exponent, var, &inverse)).ok()?;
    let growth = slope
        .checked_mul(&taylor_series::laurent_minus_one(&exponent, &u)?)
        .ok()?;
    let pow_val = canon(&Expr::pow(Expr::constant(MathConst::E), rat_expr(&growth))).ok()?;
    let value = if consts.is_empty() {
        pow_val
    } else {
        let mut factors = consts;
        factors.push(pow_val);
        canon(&Expr::mul(factors)).ok()?
    };
    Some(LimitValue::Finite(value))
}

fn rational_base_slope(base: &Expr, var: &SymbolId) -> Option<Rat> {
    let form = crate::poly::rational::extract_rational(base, var).ok()??;
    let deg_n = form.numer.degree()?;
    let deg_d = form.denom.degree()?;
    if deg_n != deg_d {
        return None;
    }
    let lead_n = form.numer.coeff(deg_n);
    let lead_d = form.denom.coeff(deg_d);
    if lead_n != lead_d || lead_n.is_zero() {
        return None;
    }
    if deg_n == 0 {
        return Some(Rat::zero());
    }
    form.numer
        .coeff(deg_n - 1)
        .checked_sub(&form.denom.coeff(deg_d - 1))
        .ok()?
        .checked_div(&lead_n)
        .ok()
}

fn split_scaled_power<'a>(
    body: &'a Expr,
    var: &SymbolId,
) -> Option<(Vec<Expr>, &'a Expr, &'a Expr)> {
    match body {
        Expr::Pow(base, exponent) => Some((Vec::new(), base, exponent)),
        Expr::Mul(items) => {
            let mut consts = Vec::new();
            let mut pow_item: Option<(&'a Expr, &'a Expr)> = None;
            for item in items {
                if !item.free_symbols().contains(var) {
                    consts.push(item.clone());
                } else if pow_item.is_none()
                    && let Expr::Pow(base, exponent) = item
                {
                    pow_item = Some((base, exponent));
                } else {
                    return None;
                }
            }
            let (base, exponent) = pow_item?;
            Some((consts, base, exponent))
        }
        _ => None,
    }
}
