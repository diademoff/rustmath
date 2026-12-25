//! Limit extraction, substitution and the `1^inf` exponential form.

use crate::ast::{Answer, Expr, FuncKind, LimitDir, MathConst, SymbolId};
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

pub(super) fn is_even_int(v: &crate::num::Int) -> bool {
    v.checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|r| r.is_zero())
}

pub(super) fn linear_zero_slope(expr: &Expr, var: &SymbolId, x0: &Rat) -> Option<Rat> {
    let poly = crate::poly::UniPoly::from_expr(expr, var).ok()??;
    if poly.degree() != Some(1) {
        return None;
    }
    let a = poly.coeff(1);
    let b = poly.coeff(0);
    let at_x0 = a.checked_mul(x0).ok()?.checked_add(&b).ok()?;
    (at_x0.is_zero() && !a.is_zero()).then_some(a)
}

/// Exact local sign of a polynomial `p(center + h)` as `h -> 0` from `dir`.
pub(super) fn poly_side_negative(
    argument: &Expr,
    var: &SymbolId,
    center: &Rat,
    dir: LimitDir,
) -> Option<bool> {
    let poly = crate::poly::UniPoly::from_expr(argument, var).ok()??;
    let deg = poly.degree().unwrap_or(0);
    let mut deriv = poly;
    for order in 0..=deg {
        let value = deriv.eval_rat(center).ok()?;
        if !value.is_zero() {
            let neg = value.is_negative();
            return Some(match dir {
                LimitDir::Right => neg,
                LimitDir::Left => {
                    if order % 2 == 0 {
                        neg
                    } else {
                        !neg
                    }
                }
                LimitDir::Both => neg || order % 2 == 1,
            });
        }
        deriv = deriv.derivative().ok()?;
    }
    Some(false)
}

pub(crate) fn has_var_abs(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Func(FuncKind::Abs, args)
            if args.iter().any(|arg| arg.free_symbols().contains(var)) =>
        {
            true
        }
        other => other.any_child(|child| has_var_abs(child, var)),
    }
}

/// Builds abs-free limit data for only the requested side(s) at a finite point.
pub(crate) fn abs_limit_branches(data: &LimitData) -> Option<Vec<LimitData>> {
    if !has_var_abs(&data.body, &data.var) {
        return None;
    }
    let center = super::limits::point_rat(&data.point)?;
    let branch = |dir: LimitDir| -> Option<LimitData> {
        let body = resolve_abs(&data.body, &data.var, &center, dir, 0)?;
        Some(LimitData {
            body,
            var: data.var.clone(),
            point: data.point.clone(),
            dir,
        })
    };
    match data.dir {
        LimitDir::Right => Some(vec![branch(LimitDir::Right)?]),
        LimitDir::Left => Some(vec![branch(LimitDir::Left)?]),
        LimitDir::Both => Some(vec![branch(LimitDir::Right)?, branch(LimitDir::Left)?]),
    }
}

fn resolve_abs(
    expr: &Expr,
    var: &SymbolId,
    center: &Rat,
    dir: LimitDir,
    depth: usize,
) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    Some(match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = resolve_abs(&args[0], var, center, dir, next)?;
            match local_abs_sign(&inner, var, center, dir)? {
                core::cmp::Ordering::Less => Expr::mul(vec![Expr::int(-1), inner]),
                core::cmp::Ordering::Greater | core::cmp::Ordering::Equal => inner,
            }
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| resolve_abs(item, var, center, dir, next))
                .collect::<Option<Vec<_>>>()?,
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| resolve_abs(item, var, center, dir, next))
                .collect::<Option<Vec<_>>>()?,
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            resolve_abs(base, var, center, dir, next)?,
            resolve_abs(exponent, var, center, dir, next)?,
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| resolve_abs(arg, var, center, dir, next))
                .collect::<Option<Vec<_>>>()?,
        ),
        other => other.clone(),
    })
}

/// Exact fail-closed local sign of `expr` as `var -> center` from `dir` (Right or Left).
fn local_abs_sign(
    expr: &Expr,
    var: &SymbolId,
    center: &Rat,
    dir: LimitDir,
) -> Option<core::cmp::Ordering> {
    use core::cmp::Ordering;
    if contains_sign_func(expr) {
        return None;
    }
    let left = dir == LimitDir::Left;
    if let Ok(Some(poly)) = crate::poly::UniPoly::from_expr(expr, var) {
        let deg = poly.degree().unwrap_or(0);
        let mut deriv = poly;
        for order in 0..=deg {
            let value = deriv.eval_rat(center).ok()?;
            if !value.is_zero() {
                let sign = if value.is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
                return Some(if left && order % 2 == 1 {
                    sign.reverse()
                } else {
                    sign
                });
            }
            deriv = deriv.derivative().ok()?;
        }
        return Some(Ordering::Equal);
    }
    let point = rat_expr(center);
    let mut current = expr.clone();
    for order in 0..=6usize {
        let sign = super::functions_extrema::sign_at(&current, var, &point)?;
        if sign != Ordering::Equal {
            return Some(if left && order % 2 == 1 {
                sign.reverse()
            } else {
                sign
            });
        }
        current = super::deriv_rules::differentiate(&current, var).ok()?.0;
    }
    None
}

fn contains_sign_func(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sign, _)) || expr.any_child(contains_sign_func)
}

/// Evaluates an abs-containing limit by resolving each requested side exactly.
pub(crate) fn solve_abs_limit(
    current: &Expr,
    data: &LimitData,
    eval: fn(&str, &LimitData) -> Result<Option<LimitValue>, crate::ast::Unsupported>,
) -> Result<Option<super::kernels::KernelOutcome>, crate::ast::Unsupported> {
    let Some(branches) = abs_limit_branches(data) else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(branches.len());
    for branch in &branches {
        let mut found = None;
        for name in [
            "limit_direct",
            "limit_algebraic",
            "limit_lhopital",
            "limit_taylor",
        ] {
            if let Some(value) = eval(name, branch)? {
                found = Some(value);
                break;
            }
        }
        let Some(value) = found else {
            return Ok(None);
        };
        values.push(value);
    }
    let Some(value) = combine_abs_sides(&values) else {
        return Ok(None);
    };
    let mut outcome = super::m3_limit_steps::build("limit_direct", current, data, value)?;
    outcome.step.detail = None;
    Ok(Some(outcome))
}

/// Combines one or two side values into the overall limit value.
pub(crate) fn combine_abs_sides(values: &[LimitValue]) -> Option<LimitValue> {
    match values {
        [single] => Some(single.clone()),
        [first, second] => Some(match (first, second) {
            (LimitValue::Finite(left), LimitValue::Finite(right)) if matches!((canon(left), canon(right)), (Ok(l), Ok(r)) if l == r) => {
                LimitValue::Finite(left.clone())
            }
            (LimitValue::PosInfinity, LimitValue::PosInfinity) => LimitValue::PosInfinity,
            (LimitValue::NegInfinity, LimitValue::NegInfinity) => LimitValue::NegInfinity,
            _ => LimitValue::DoesNotExist,
        }),
        _ => None,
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

/// Canonicalizes a possibly unnormalized literal limit point.
pub(super) fn point_rat(point: &Expr) -> Option<Rat> {
    as_rat(point).or_else(|| canon(point).ok().and_then(|point| as_rat(&point)))
}

/// Maps an exact limit value to the terminal step expression and answer.
pub(super) fn value_parts(value: LimitValue, current: &Expr) -> (Expr, Answer) {
    match value {
        LimitValue::Finite(v) => (v.clone(), Answer::Expr(v)),
        LimitValue::PosInfinity => (
            Expr::infinity(),
            Answer::Diverges {
                kind: crate::ast::DivergenceKind::PosInfinity,
            },
        ),
        LimitValue::NegInfinity => (
            Expr::neg_infinity(),
            Answer::Diverges {
                kind: crate::ast::DivergenceKind::NegInfinity,
            },
        ),
        LimitValue::DoesNotExist => (
            current.clone(),
            Answer::Diverges {
                kind: crate::ast::DivergenceKind::DoesNotExist,
            },
        ),
    }
}
