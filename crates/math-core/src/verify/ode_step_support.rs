//! Shared algebra for the independent compositional ODE step checker.

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};

use super::m4_support::is_zero;
use super::{diff, trig_equiv};

/// Splits a problem or step into its leading equation and trailing conditions.
pub(super) fn split_equations(expr: &Expr) -> Option<(Expr, Vec<Expr>)> {
    match expr {
        Expr::Rel(RelOp::Eq, _, _) => Some((expr.clone(), Vec::new())),
        Expr::System(items) => {
            let (first, rest) = items.split_first()?;
            matches!(first, Expr::Rel(RelOp::Eq, _, _)).then(|| (first.clone(), rest.to_vec()))
        }
        _ => None,
    }
}
/// Residual `left - right` of an equation.
pub(super) fn residual(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Rel(RelOp::Eq, l, r) => Some(add(vec![l.as_ref().clone(), neg(r.as_ref().clone())])),
        _ => None,
    }
}
pub(super) fn zero() -> Expr {
    Expr::int(0)
}
fn one() -> Expr {
    Expr::int(1)
}
pub(super) fn neg(expr: Expr) -> Expr {
    Expr::Mul(vec![Expr::int(-1), expr])
}
pub(super) fn add(items: Vec<Expr>) -> Expr {
    Expr::Add(items.into_iter().filter(|item| !is_zero(item)).collect())
}
pub(super) fn mul(items: Vec<Expr>) -> Expr {
    if items.iter().any(is_zero) {
        Expr::int(0)
    } else {
        Expr::Mul(items)
    }
}
pub(super) fn pow(base: Expr, exponent: Expr) -> Expr {
    Expr::Pow(Box::new(base), Box::new(exponent))
}

/// True for arbitrary ODE integration constant symbols (`C`, `C1`, `C_1`, ...).
pub(super) fn is_constant_symbol(name: &SymbolId) -> bool {
    let Some(rest) = name.as_str().strip_prefix('C') else {
        return false;
    };
    !rest.ends_with('_') && rest.chars().all(|ch| ch.is_ascii_digit() || ch == '_')
}

/// True when `expr` contains a formal derivative or prime call.
pub(super) fn contains_deriv(expr: &Expr) -> bool {
    match expr {
        Expr::Deriv { .. } => true,
        Expr::FuncCall { order, .. } if *order > 0 => true,
        other => other.any_child(contains_deriv),
    }
}

/// Expands non-bare first-order formal derivatives like `d/dx(mu*y)` before lowering.
pub(super) fn expand_formal_derivs(
    expr: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Option<Expr> {
    match expr {
        Expr::Deriv {
            body,
            var,
            order: 1,
        } if !is_dependent_body(body, dependent)
            && var.as_ref().is_none_or(|v| v == independent) =>
        {
            total_diff(body, dependent, independent)
        }
        Expr::Add(items) => Some(add(items
            .iter()
            .map(|item| expand_formal_derivs(item, dependent, independent))
            .collect::<Option<Vec<_>>>()?)),
        Expr::Mul(items) => Some(mul(items
            .iter()
            .map(|item| expand_formal_derivs(item, dependent, independent))
            .collect::<Option<Vec<_>>>()?)),
        Expr::Pow(base, exponent) => Some(pow(
            expand_formal_derivs(base, dependent, independent)?,
            expand_formal_derivs(exponent, dependent, independent)?,
        )),
        Expr::Func(kind, args) => Some(Expr::Func(
            *kind,
            args.iter()
                .map(|arg| expand_formal_derivs(arg, dependent, independent))
                .collect::<Option<Vec<_>>>()?,
        )),
        other => Some(other.clone()),
    }
}
fn deriv_of(body: Expr, var: &SymbolId, order: u8) -> Expr {
    Expr::Deriv {
        body: Box::new(body),
        var: Some(var.clone()),
        order,
    }
}

/// Strict total derivative along `y(x)`: chain rule before any lowering.
pub(super) fn total_diff(
    expr: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Option<Expr> {
    diff_depth(expr, dependent, independent, 0)
}

fn diff_depth(expr: &Expr, dep: &SymbolId, ind: &SymbolId, depth: usize) -> Option<Expr> {
    if depth > 256 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => Some(zero()),
        Expr::Const(_) => None,
        Expr::Symbol(name) => Some(diff_symbol(name, dep, ind)),
        Expr::Add(items) => diff_sum(items, dep, ind, next),
        Expr::Mul(items) => diff_product(items, dep, ind, next),
        Expr::Pow(base, exponent) => diff_power(base, exponent, dep, ind, next),
        Expr::Func(kind, args) => diff_function(*kind, args, dep, ind, next),
        Expr::Deriv { body, var, order } => {
            diff_derivative(body, var.as_ref(), *order, dep, ind, next)
        }
        Expr::FuncCall { name, order, args } if name == dep && args.is_empty() => Some(deriv_of(
            Expr::Symbol(dep.clone()),
            ind,
            order.checked_add(1)?,
        )),
        Expr::Integral {
            body,
            var,
            bounds: None,
        } => diff_integral(body, var.as_ref(), dep, ind),
        Expr::Rel(_, _, _)
        | Expr::System(_)
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. }
        | Expr::Opaque(_) => None,
    }
}

fn diff_symbol(name: &SymbolId, dep: &SymbolId, ind: &SymbolId) -> Expr {
    if name == ind {
        one()
    } else if name == dep {
        deriv_of(Expr::Symbol(dep.clone()), ind, 1)
    } else {
        zero()
    }
}

fn diff_sum(items: &[Expr], dep: &SymbolId, ind: &SymbolId, depth: usize) -> Option<Expr> {
    Some(add(items
        .iter()
        .map(|item| diff_depth(item, dep, ind, depth))
        .collect::<Option<Vec<_>>>()?))
}

fn diff_product(items: &[Expr], dep: &SymbolId, ind: &SymbolId, depth: usize) -> Option<Expr> {
    let mut terms = Vec::new();
    for (index, item) in items.iter().enumerate() {
        let derivative = diff_depth(item, dep, ind, depth)?;
        if is_zero(&derivative) {
            continue;
        }
        let mut factors = vec![derivative];
        for (other, factor) in items.iter().enumerate() {
            if other != index {
                factors.push(factor.clone());
            }
        }
        terms.push(mul(factors));
    }
    Some(add(terms))
}

fn diff_power(
    base: &Expr,
    exponent: &Expr,
    dep: &SymbolId,
    ind: &SymbolId,
    depth: usize,
) -> Option<Expr> {
    let in_exponent =
        exponent.free_symbols().contains(dep) || exponent.free_symbols().contains(ind);
    if !in_exponent {
        let base_derivative = diff_depth(base, dep, ind, depth)?;
        return Some(mul(vec![
            exponent.clone(),
            pow(base.clone(), add(vec![exponent.clone(), Expr::int(-1)])),
            base_derivative,
        ]));
    }
    let exponent_derivative = diff_depth(exponent, dep, ind, depth)?;
    if matches!(base, Expr::Const(MathConst::E)) {
        return Some(mul(vec![
            pow(base.clone(), exponent.clone()),
            exponent_derivative,
        ]));
    }
    let base_derivative = diff_depth(base, dep, ind, depth)?;
    Some(mul(vec![
        pow(base.clone(), exponent.clone()),
        add(vec![
            mul(vec![exponent_derivative, Expr::ln(base.clone())]),
            mul(vec![
                exponent.clone(),
                base_derivative,
                pow(base.clone(), Expr::int(-1)),
            ]),
        ]),
    ]))
}

fn diff_function(
    kind: FuncKind,
    args: &[Expr],
    dep: &SymbolId,
    ind: &SymbolId,
    depth: usize,
) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    let fresh = SymbolId::new("#u");
    let outer =
        diff::differentiate(&Expr::func(kind, vec![Expr::Symbol(fresh.clone())]), &fresh).ok()?;
    let outer = super::domain_check::substitute_expr(&outer, &fresh, argument);
    Some(mul(vec![outer, diff_depth(argument, dep, ind, depth)?]))
}

fn diff_derivative(
    body: &Expr,
    var: Option<&SymbolId>,
    order: u8,
    dep: &SymbolId,
    ind: &SymbolId,
    depth: usize,
) -> Option<Expr> {
    if var.is_some_and(|value| value != ind) {
        return None;
    }
    if order == 0 {
        return diff_depth(body, dep, ind, depth);
    }
    if body.free_symbols().contains(dep) || body.free_symbols().contains(ind) {
        Some(deriv_of(body.clone(), ind, order.checked_add(1)?))
    } else {
        Some(zero())
    }
}

fn diff_integral(
    body: &Expr,
    var: Option<&SymbolId>,
    dep: &SymbolId,
    ind: &SymbolId,
) -> Option<Expr> {
    match var {
        Some(value) if value == ind => Some(body.clone()),
        Some(value) if value == dep => Some(mul(vec![
            body.clone(),
            deriv_of(Expr::Symbol(dep.clone()), ind, 1),
        ])),
        None if body.free_symbols().contains(dep) => Some(mul(vec![
            body.clone(),
            deriv_of(Expr::Symbol(dep.clone()), ind, 1),
        ])),
        None if body.free_symbols().contains(ind) => Some(body.clone()),
        None => Some(zero()),
        Some(_) => None,
    }
}

/// Replaces derivative markers by independent polynomial atoms.
pub(super) fn lower(expr: &Expr, dependent: &SymbolId) -> Expr {
    match expr {
        Expr::Deriv { body, order, .. } if is_dependent_body(body, dependent) => marker(*order),
        Expr::Deriv { body, order, var } => Expr::Deriv {
            body: Box::new(lower(body, dependent)),
            var: var.clone(),
            order: *order,
        },
        Expr::FuncCall { name, order, args } if name == dependent && args.is_empty() => {
            marker(*order)
        }
        Expr::Pow(base, exponent) => pow(lower(base, dependent), lower(exponent, dependent)),
        Expr::Mul(items) => Expr::Mul(items.iter().map(|item| lower(item, dependent)).collect()),
        Expr::Add(items) => Expr::Add(items.iter().map(|item| lower(item, dependent)).collect()),
        Expr::Func(kind, args) => Expr::Func(
            *kind,
            args.iter().map(|arg| lower(arg, dependent)).collect(),
        ),
        Expr::Rel(op, left, right) => Expr::Rel(
            *op,
            Box::new(lower(left, dependent)),
            Box::new(lower(right, dependent)),
        ),
        Expr::Integral { body, var, bounds } => Expr::Integral {
            body: Box::new(lower(body, dependent)),
            var: var.clone(),
            bounds: bounds.as_ref().map(|(lower_bound, upper)| {
                (
                    Box::new(lower(lower_bound, dependent)),
                    Box::new(lower(upper, dependent)),
                )
            }),
        },
        other => other.clone(),
    }
}

fn marker(order: u8) -> Expr {
    if order == 0 {
        Expr::Symbol(SymbolId::new("#y"))
    } else {
        Expr::Symbol(SymbolId::new(format!("#d{order}")))
    }
}

fn is_dependent_body(body: &Expr, dependent: &SymbolId) -> bool {
    match body {
        Expr::Symbol(name) => name == dependent,
        Expr::FuncCall { name, args, .. } => name == dependent && args.is_empty(),
        _ => false,
    }
}

fn has_fractional_power(expr: &Expr) -> bool {
    match expr {
        Expr::Func(crate::ast::FuncKind::Sqrt, args) if args.len() == 1 => {
            matches!(args[0], Expr::Symbol(_))
        }
        Expr::Pow(_, exp) => {
            super::m4_support::rat_value(exp).is_some_and(|r| !r.is_integer())
                || expr.any_child(has_fractional_power)
        }
        other => other.any_child(has_fractional_power),
    }
}

/// Combines `u^(p/q) * u^k -> u^(p/q + k)` for integer `k` when a fractional power is already present.
pub(super) fn merge_fractional_powers(expr: &Expr) -> Expr {
    if !has_fractional_power(expr) {
        return expr.clone();
    }
    merge_fractional_inner(expr)
}

fn merge_fractional_inner(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(items) => Expr::add(items.iter().map(merge_fractional_inner).collect()),
        Expr::Pow(base, exp) => {
            let base = merge_fractional_inner(base);
            let exp = merge_fractional_inner(exp);
            if let Expr::Mul(factors) = &base
                && super::m4_support::int_value(&exp).is_some()
            {
                let parts = factors
                    .iter()
                    .map(|f| Expr::pow(f.clone(), exp.clone()))
                    .collect::<Vec<_>>();
                return merge_mul_fractional(&parts);
            }
            Expr::pow(base, exp)
        }
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(merge_fractional_inner).collect())
        }
        Expr::Mul(items) => merge_mul_fractional(items),
        other => other.clone(),
    }
}

fn merge_mul_fractional(items: &[Expr]) -> Expr {
    let mut flat = Vec::with_capacity(items.len());
    for item in items {
        match merge_fractional_inner(item) {
            Expr::Mul(inner) => flat.extend(inner),
            other => flat.push(other),
        }
    }
    if let Some(add_idx) = flat.iter().position(|f| matches!(f, Expr::Add(_))) {
        let Expr::Add(terms) = flat.remove(add_idx) else {
            return Expr::mul(flat);
        };
        let distributed = terms
            .into_iter()
            .map(|term| {
                let mut factors = flat.clone();
                factors.push(term);
                merge_mul_fractional(&factors)
            })
            .collect();
        return Expr::add(distributed);
    }
    let has_frac_sym = flat
        .iter()
        .any(|f| power_base_exp(f).is_some_and(|(_, _, is_frac)| is_frac));
    if !has_frac_sym {
        return Expr::mul(flat);
    }
    combine_fractional_factors(flat)
}

fn combine_fractional_factors(flat: Vec<Expr>) -> Expr {
    let mut exps: std::collections::BTreeMap<Expr, crate::num::Rat> =
        std::collections::BTreeMap::new();
    let mut rest = Vec::new();
    for factor in flat {
        if let Some((base, exp, _)) = power_base_exp(&factor) {
            let entry = exps.entry(base).or_insert_with(crate::num::Rat::zero);
            if let Ok(sum) = entry.checked_add(&exp) {
                *entry = sum;
            } else {
                rest.push(factor);
            }
        } else {
            rest.push(factor);
        }
    }
    for (base, exp) in exps {
        if exp.is_zero() {
            continue;
        }
        if exp.is_one() {
            rest.push(base);
        } else {
            let exp_node = if exp.is_integer() {
                Expr::Int(exp.numer())
            } else {
                Expr::Rat(exp)
            };
            rest.push(Expr::pow(base, exp_node));
        }
    }
    match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    }
}

fn power_base_exp(expr: &Expr) -> Option<(Expr, crate::num::Rat, bool)> {
    let half =
        crate::num::Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(2)).ok()?;
    match expr {
        Expr::Symbol(_) => Some((expr.clone(), crate::num::Rat::one(), false)),
        Expr::Func(crate::ast::FuncKind::Sqrt, args)
            if args.len() == 1 && matches!(args[0], Expr::Symbol(_)) =>
        {
            Some((args[0].clone(), half, true))
        }
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Symbol(_)) => {
            let r = super::m4_support::rat_value(exp)?;
            Some((base.as_ref().clone(), r.clone(), !r.is_integer()))
        }
        Expr::Pow(base, exp) => {
            if let Expr::Func(crate::ast::FuncKind::Sqrt, args) = base.as_ref()
                && args.len() == 1
                && matches!(args[0], Expr::Symbol(_))
            {
                let r = super::m4_support::rat_value(exp)?.checked_mul(&half).ok()?;
                return Some((args[0].clone(), r.clone(), !r.is_integer()));
            }
            None
        }
        _ => None,
    }
}

/// Algebraic equivalence after derivative lowering.
pub(super) fn equivalent(a: &Expr, b: &Expr, dependent: &SymbolId) -> bool {
    let lhs = merge_fractional_powers(&lower(a, dependent));
    let rhs = merge_fractional_powers(&lower(b, dependent));
    trig_equiv::equivalent(&lhs, &rhs)
}
