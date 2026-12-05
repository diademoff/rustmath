//! LIATE integration by parts and cyclic exponential-trig pairs.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MAX_EXPR_NODES, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{NumError, Rat};
use crate::poly::unipoly::UniPoly;

use super::deriv_rules;
use super::integrate::{MAX_INTEGRATION_DEPTH, linear_slope};
use super::integrate_trig;

/// Hard cap on recursive by-parts nesting (tighter than `MAX_INTEGRATION_DEPTH` to bound tree blowup).
const MAX_PARTS_DEPTH: usize = 4;

/// Integrates by parts, cyclic pairs, or elementary trigonometric powers.
pub(crate) fn integrate(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    if depth >= MAX_INTEGRATION_DEPTH || expr.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    let expr = &merge_powers(expr)?;
    if let Some((constants, core)) = split_constants(expr, var)
        && core != *expr
    {
        let Some(inner) = integrate(&core, var, depth + 1)? else {
            return Ok(None);
        };
        let mut factors = constants;
        factors.push(inner);
        return Ok(Some(canon(&Expr::mul(factors))?));
    }
    if let Some(value) = integrate_trig::integrate(expr, var)? {
        return Ok(Some(value));
    }
    if let Some(value) = cyclic(expr, var)? {
        return Ok(Some(value));
    }
    by_parts(expr, var, depth)
}

fn split_constants(expr: &Expr, var: &SymbolId) -> Option<(Vec<Expr>, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut constants = Vec::new();
    let mut variable = Vec::new();
    for item in items {
        if item.free_symbols().contains(var) {
            variable.push(item.clone());
        } else {
            constants.push(item.clone());
        }
    }
    if constants.is_empty() || variable.is_empty() {
        return None;
    }
    let core = if variable.len() == 1 {
        variable.remove(0)
    } else {
        Expr::mul(variable)
    };
    Some((constants, core))
}

fn by_parts(expr: &Expr, var: &SymbolId, depth: usize) -> Result<Option<Expr>, Unsupported> {
    if depth >= MAX_PARTS_DEPTH {
        return Ok(None);
    }
    let factors = factors(expr);
    let (chosen, rest) = select(&factors, var);
    let Some(chosen) = chosen else {
        return Ok(None);
    };
    let dv = if rest.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(rest)
    };
    let Some(v) = super::integrate::basic(&dv, var, depth + 1)? else {
        return Ok(None);
    };
    let (du, _) = deriv_rules::differentiate(&chosen, var)?;
    let product = merge_powers(&Expr::mul(vec![v.clone(), du]))?;
    if product.node_count() > MAX_EXPR_NODES {
        return Ok(None);
    }
    let Some(tail) = super::integrate::basic(&product, var, depth + 1)? else {
        return Ok(None);
    };
    let result = Expr::add(vec![
        Expr::mul(vec![chosen, v]),
        Expr::mul(vec![Expr::int(-1), tail]),
    ]);
    Ok(Some(canon(&result)?))
}

fn select(factors: &[Expr], var: &SymbolId) -> (Option<Expr>, Vec<Expr>) {
    if factors.len() == 1 {
        return if rank(&factors[0], var) <= 1 {
            (Some(factors[0].clone()), Vec::new())
        } else {
            (None, Vec::new())
        };
    }
    let mut best = None;
    for (index, factor) in factors.iter().enumerate() {
        let value = rank(factor, var);
        if best.is_none_or(|(_, best_rank)| value < best_rank) {
            best = Some((index, value));
        }
    }
    let Some((index, value)) = best else {
        return (None, Vec::new());
    };
    if value > 4 {
        return (None, Vec::new());
    }
    let mut rest = factors.to_vec();
    let chosen = rest.remove(index);
    (Some(chosen), rest)
}

fn rank(expr: &Expr, var: &SymbolId) -> u8 {
    if contains_any(expr, &[FuncKind::Ln, FuncKind::Log10, FuncKind::Log]) {
        return 0;
    }
    if contains_any(
        expr,
        &[
            FuncKind::Asin,
            FuncKind::Acos,
            FuncKind::Atan,
            FuncKind::Acot,
            FuncKind::Asec,
            FuncKind::Acsc,
        ],
    ) {
        return 1;
    }
    if UniPoly::from_expr(expr, var)
        .ok()
        .flatten()
        .is_some_and(|poly| poly.degree().is_some_and(|degree| degree > 0))
    {
        return 2;
    }
    if contains_any(
        expr,
        &[
            FuncKind::Sin,
            FuncKind::Cos,
            FuncKind::Tan,
            FuncKind::Cot,
            FuncKind::Sec,
            FuncKind::Csc,
            FuncKind::Sinh,
            FuncKind::Cosh,
            FuncKind::Tanh,
        ],
    ) {
        return 3;
    }
    if is_exponential(expr, var) {
        return 4;
    }
    5
}

fn contains_any(expr: &Expr, kinds: &[FuncKind]) -> bool {
    match expr {
        Expr::Func(kind, args) => {
            kinds.contains(kind) || args.iter().any(|arg| contains_any(arg, kinds))
        }
        Expr::Pow(base, exponent) => contains_any(base, kinds) || contains_any(exponent, kinds),
        Expr::Mul(items) | Expr::Add(items) => items.iter().any(|item| contains_any(item, kinds)),
        _ => false,
    }
}

fn is_exponential(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(base, exponent) => {
            (*base.as_ref() == Expr::Const(MathConst::E) || !base.free_symbols().contains(var))
                && exponent.free_symbols().contains(var)
        }
        _ => false,
    }
}

fn cyclic(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let Some((kind, a, b, mut constant)) = cyclic_parts(items, var) else {
        return Ok(None);
    };
    constant.push(cyclic_value(kind, &a, &b, var)?);
    Ok(Some(canon(&Expr::mul(constant))?))
}

fn cyclic_parts(items: &[Expr], var: &SymbolId) -> Option<(FuncKind, Rat, Rat, Vec<Expr>)> {
    let mut exponential = None;
    let mut trigonometric = None;
    let mut constant = Vec::new();
    for item in items {
        match item {
            Expr::Pow(base, exponent)
                if *base.as_ref() == Expr::Const(MathConst::E)
                    && linear_slope(exponent, var).is_some() =>
            {
                if exponential.is_some() {
                    return None;
                }
                exponential = Some(exponent.as_ref().clone());
            }
            Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
                if trigonometric.is_some() {
                    return None;
                }
                trigonometric = Some((*kind, args[0].clone()));
            }
            other if !other.free_symbols().contains(var) => constant.push(other.clone()),
            _ => return None,
        }
    }
    let (exponential, (kind, argument)) = (exponential?, trigonometric?);
    let (a, offset) = linear_slope(&exponential, var)?;
    let (b, intercept) = linear_slope(&argument, var)?;
    if b.is_zero() || !intercept.is_zero() || !offset.is_zero() {
        return None;
    }
    Some((kind, a, b, constant))
}

fn cyclic_value(kind: FuncKind, a: &Rat, b: &Rat, var: &SymbolId) -> Result<Expr, Unsupported> {
    let square = a
        .checked_mul(a)
        .and_then(|left| b.checked_mul(b).map(|right| (left, right)))
        .and_then(|(left, right)| left.checked_add(&right))
        .map_err(num)?;
    let inverse = square.checked_recip().map_err(num)?;
    let x = Expr::Symbol(var.clone());
    let exp = Expr::pow(
        Expr::Const(MathConst::E),
        Expr::mul(vec![rat_to_expr(a), x.clone()]),
    );
    let sine = Expr::func(
        FuncKind::Sin,
        vec![Expr::mul(vec![rat_to_expr(b), x.clone()])],
    );
    let cosine = Expr::func(FuncKind::Cos, vec![Expr::mul(vec![rat_to_expr(b), x])]);
    let numerator = match kind {
        FuncKind::Sin => Expr::add(vec![
            Expr::mul(vec![rat_to_expr(a), sine]),
            Expr::mul(vec![Expr::int(-1), rat_to_expr(b), cosine]),
        ]),
        _ => Expr::add(vec![
            Expr::mul(vec![rat_to_expr(a), cosine]),
            Expr::mul(vec![rat_to_expr(b), sine]),
        ]),
    };
    Ok(Expr::mul(vec![exp, rat_to_expr(&inverse), numerator]))
}

/// Merges integer powers of identical bases so `x^2 * x^(-1)` becomes `x`.
pub(crate) fn merge_powers(expr: &Expr) -> Result<Expr, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(expr.clone());
    };
    let mut coefficient = Rat::one();
    let mut powers: BTreeMap<Expr, i64> = BTreeMap::new();
    let mut others = Vec::new();
    for item in items {
        match item {
            Expr::Int(value) => {
                coefficient = coefficient
                    .checked_mul(&Rat::from_int(value.clone()))
                    .map_err(num)?;
            }
            Expr::Rat(value) => {
                coefficient = coefficient.checked_mul(value).map_err(num)?;
            }
            Expr::Pow(base, exponent) => match exponent.as_ref() {
                Expr::Int(value) => {
                    let delta = value
                        .to_i64()
                        .ok_or(Unsupported::OutOfScope("expression_budget_exceeded"))?;
                    let slot = powers.entry(base.as_ref().clone()).or_insert(0);
                    *slot = slot
                        .checked_add(delta)
                        .ok_or(Unsupported::OutOfScope("expression_budget_exceeded"))?;
                }
                _ => others.push(item.clone()),
            },
            Expr::Symbol(_) | Expr::Func(_, _) | Expr::Const(_) => {
                let slot = powers.entry(item.clone()).or_insert(0);
                *slot = slot
                    .checked_add(1)
                    .ok_or(Unsupported::OutOfScope("expression_budget_exceeded"))?;
            }
            _ => others.push(item.clone()),
        }
    }
    let mut output = others;
    for (base, power) in powers {
        match power {
            0 => {}
            1 => output.push(base),
            _ => output.push(Expr::pow(base, Expr::int(power))),
        }
    }
    if !coefficient.is_one() || output.is_empty() {
        output.push(rat_to_expr(&coefficient));
    }
    Ok(if output.len() == 1 {
        output.remove(0)
    } else {
        Expr::mul(output)
    })
}

fn factors(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Mul(items) => items.clone(),
        other => vec![other.clone()],
    }
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
