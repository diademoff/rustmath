//! Symbolic differentiation rules for the engine.
//!
//! Separate from `verify::diff`: the verifier recomputes every derivative with
//! its own independent implementation.

use super::deriv_outer::{log_outer, root_outer};
use crate::ast::{
    Constraint, Expr, FuncKind, MAX_EXPR_DEPTH, MAX_EXPR_NODES, MathConst, SymbolId, Unsupported,
};
use crate::num::Rat;

/// Live construction budget to prevent exponential allocation in `product_rule`.
const DIFF_BUILD_BUDGET: usize = MAX_EXPR_NODES * 4;

/// Differentiates `expr` once and returns the derivative plus the domain
/// guards needed by every outer rule it applied.
pub(crate) fn differentiate(
    expr: &Expr,
    var: &SymbolId,
) -> Result<(Expr, Vec<Constraint>), Unsupported> {
    if expr.node_count() > MAX_EXPR_NODES {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    let mut guards = Vec::new();
    let mut budget = DIFF_BUILD_BUDGET;
    let derivative = diff(expr, var, 0, &mut guards, &mut budget)?;
    Ok((derivative, guards))
}

fn spend(budget: &mut usize, cost: usize) -> Result<(), Unsupported> {
    if *budget < cost {
        return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
    }
    *budget -= cost;
    Ok(())
}

fn diff(
    expr: &Expr,
    var: &SymbolId,
    depth: usize,
    guards: &mut Vec<Constraint>,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    if depth > MAX_EXPR_DEPTH {
        return Err(Unsupported::OutOfScope("diff_depth_budget"));
    }
    spend(budget, 1)?;
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => Ok(zero()),
        Expr::Const(MathConst::I | MathConst::Infinity) => {
            Err(Unsupported::OutOfScope("non_finite_constant"))
        }
        Expr::Symbol(name) => Ok(if name == var { one() } else { zero() }),
        Expr::Add(items) => {
            let terms = items
                .iter()
                .map(|item| diff(item, var, next, guards, budget))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(add(terms))
        }
        Expr::Mul(items) => product_rule(items, var, next, guards, budget),
        Expr::Pow(base, exponent) => power_rule(base, exponent, var, next, guards, budget),
        Expr::Func(kind, args) => function_rule(*kind, args, var, next, guards, budget),
        Expr::Opaque(_)
        | Expr::Rel(_, _, _)
        | Expr::System(_)
        | Expr::Deriv { .. }
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. } => Err(Unsupported::OutOfScope("differentiation_not_supported")),
    }
}

fn product_rule(
    items: &[Expr],
    var: &SymbolId,
    depth: usize,
    guards: &mut Vec<Constraint>,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    let mut terms = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let derivative = diff(item, var, depth, guards, budget)?;
        if is_zero(&derivative) {
            continue;
        }
        spend(budget, items.len())?;
        let mut factors = vec![derivative];
        factors.extend(
            items
                .iter()
                .enumerate()
                .filter(|(other, _)| *other != index)
                .map(|(_, factor)| factor.clone()),
        );
        terms.push(mul(factors));
    }
    Ok(add(terms))
}

fn power_rule(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
    depth: usize,
    guards: &mut Vec<Constraint>,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    let base_depends = base.free_symbols().contains(var);
    let exponent_depends = exponent.free_symbols().contains(var);
    if is_negative(exponent) {
        guards.push(Constraint::non_zero(base.clone()));
    }
    if !exponent_depends {
        if is_zero(exponent) {
            return Ok(zero());
        }
        let derivative = diff(base, var, depth, guards, budget)?;
        if is_one(exponent) {
            return Ok(derivative);
        }
        spend(budget, 6)?;
        return Ok(mul(vec![
            exponent.clone(),
            pow(base.clone(), sub(exponent.clone(), one())),
            derivative,
        ]));
    }
    if !super::deriv::provably_positive(base) {
        guards.push(Constraint::positive(base.clone()));
    }
    let power = Expr::pow(base.clone(), exponent.clone());
    let exponent_derivative = diff(exponent, var, depth, guards, budget)?;
    if !base_depends {
        spend(budget, 4)?;
        if matches!(base, Expr::Const(MathConst::E)) {
            return Ok(mul(vec![power, exponent_derivative]));
        }
        return Ok(mul(vec![
            power,
            Expr::ln(base.clone()),
            exponent_derivative,
        ]));
    }
    let base_derivative = diff(base, var, depth, guards, budget)?;
    spend(budget, 8)?;
    let logarithmic = add(vec![
        mul(vec![exponent_derivative, Expr::ln(base.clone())]),
        div(mul(vec![exponent.clone(), base_derivative]), base.clone()),
    ]);
    Ok(mul(vec![power, logarithmic]))
}

fn function_rule(
    kind: FuncKind,
    args: &[Expr],
    var: &SymbolId,
    depth: usize,
    guards: &mut Vec<Constraint>,
    budget: &mut usize,
) -> Result<Expr, Unsupported> {
    if kind == FuncKind::Mixed {
        let sum =
            Expr::mixed_to_sum(args).ok_or(Unsupported::OutOfScope("function_argument_missing"))?;
        return diff(&sum, var, depth, guards, budget);
    }
    if kind == FuncKind::Log
        && args
            .get(1)
            .is_some_and(|base| base.free_symbols().contains(var))
    {
        return Err(Unsupported::OutOfScope("log_variable_base"));
    }
    if kind == FuncKind::Root
        && args
            .first()
            .is_some_and(|degree| degree.free_symbols().contains(var))
    {
        return Err(Unsupported::OutOfScope("root_variable_degree"));
    }
    if kind == FuncKind::Ln
        && let [Expr::Func(FuncKind::Abs, inner)] = args
        && let [inner_arg] = inner.as_slice()
    {
        let du = diff(inner_arg, var, depth, guards, budget)?;
        spend(budget, 4)?;
        guards.push(Constraint::non_zero(inner_arg.clone()));
        return Ok(div(du, inner_arg.clone()));
    }
    let argument = match kind {
        FuncKind::Root => args.get(1),
        _ => args.first(),
    }
    .ok_or(Unsupported::OutOfScope("function_argument_missing"))?;
    let derivative = diff(argument, var, depth, guards, budget)?;
    spend(budget, 6)?;
    super::deriv::push_function_guards(kind, args, guards);
    let outer = outer_rule(kind, args)?;
    super::deriv::structural_guards(&outer, guards);
    Ok(mul(vec![outer, derivative]))
}

pub(crate) fn outer_rule(kind: FuncKind, args: &[Expr]) -> Result<Expr, Unsupported> {
    let u = args
        .first()
        .ok_or(Unsupported::OutOfScope("function_argument_missing"))?
        .clone();
    let value = match kind {
        FuncKind::Sqrt => div(one(), mul(vec![Expr::int(2), sqrt(u)])),
        FuncKind::Root => root_outer(args)?,
        FuncKind::Abs => Expr::func(FuncKind::Sign, vec![u]),
        FuncKind::Ln => div(one(), u),
        FuncKind::Log10 => div(one(), mul(vec![u, Expr::ln(Expr::int(10))])),
        FuncKind::Log => log_outer(args)?,
        FuncKind::Sin => cos(u),
        FuncKind::Cos => neg(sin(u)),
        FuncKind::Tan => pow(cos(u), Expr::int(-2)),
        FuncKind::Cot => neg(pow(sin(u), Expr::int(-2))),
        FuncKind::Sec => mul(vec![sec(u.clone()), tan(u)]),
        FuncKind::Csc => neg(mul(vec![csc(u.clone()), cot(u)])),
        FuncKind::Asin => div(one(), sqrt(one_minus_square(&u))),
        FuncKind::Acos => neg(div(one(), sqrt(one_minus_square(&u)))),
        FuncKind::Atan => div(one(), add(vec![one(), square(&u)])),
        FuncKind::Acot => neg(div(one(), add(vec![one(), square(&u)]))),
        FuncKind::Asec => div(
            one(),
            mul(vec![abs(u.clone()), sqrt(sub(square(&u), one()))]),
        ),
        FuncKind::Acsc => neg(div(
            one(),
            mul(vec![abs(u.clone()), sqrt(sub(square(&u), one()))]),
        )),
        FuncKind::Sinh => cosh(u),
        FuncKind::Cosh => sinh(u),
        FuncKind::Tanh => pow(cosh(u), Expr::int(-2)),
        FuncKind::Coth => neg(pow(sinh(u), Expr::int(-2))),
        FuncKind::Sech => neg(mul(vec![sech(u.clone()), tanh(u)])),
        FuncKind::Csch => neg(mul(vec![csch(u.clone()), coth(u)])),
        FuncKind::Asinh => div(one(), sqrt(add(vec![square(&u), one()]))),
        FuncKind::Acosh => div(one(), sqrt(sub(square(&u), one()))),
        FuncKind::Atanh | FuncKind::Acoth => div(one(), one_minus_square(&u)),
        FuncKind::Asech => neg(div(one(), mul(vec![u.clone(), sqrt(one_minus_square(&u))]))),
        FuncKind::Acsch => neg(div(
            one(),
            mul(vec![abs(u.clone()), sqrt(add(vec![square(&u), one()]))]),
        )),
        FuncKind::Sign => zero(),
        _ => return Err(Unsupported::OutOfScope("differentiation_not_supported")),
    };
    Ok(value)
}

fn is_negative(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_negative())
        || matches!(expr, Expr::Rat(v) if v.is_negative())
}

fn zero() -> Expr {
    Expr::int(0)
}
pub(super) fn one() -> Expr {
    Expr::int(1)
}
fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_zero()) || matches!(expr, Expr::Rat(v) if v.is_zero())
}
fn is_one(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(v) if v.is_one()) || matches!(expr, Expr::Rat(v) if v.is_one())
}
fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        _ => None,
    }
}
pub(super) fn rat_expr(value: Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value)
    }
}
fn add(items: Vec<Expr>) -> Expr {
    let mut kept: Vec<Expr> = items.into_iter().filter(|item| !is_zero(item)).collect();
    match kept.len() {
        0 => zero(),
        1 => kept.remove(0),
        _ => Expr::add(kept),
    }
}
pub(super) fn mul(items: Vec<Expr>) -> Expr {
    if items.iter().any(is_zero) {
        return zero();
    }
    let mut kept: Vec<Expr> = items.into_iter().filter(|item| !is_one(item)).collect();
    match kept.len() {
        0 => one(),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    }
}
pub(super) fn pow(base: Expr, exponent: Expr) -> Expr {
    if is_zero(&exponent) {
        return one();
    }
    if is_one(&exponent) {
        return base;
    }
    Expr::pow(base, exponent)
}
fn neg(expr: Expr) -> Expr {
    mul(vec![Expr::int(-1), expr])
}
pub(super) fn sub(left: Expr, right: Expr) -> Expr {
    if let (Some(a), Some(b)) = (as_rat(&left), as_rat(&right))
        && let Ok(diff) = a.checked_sub(&b)
    {
        return rat_expr(diff);
    }
    add(vec![left, neg(right)])
}
pub(super) fn div(numerator: Expr, denominator: Expr) -> Expr {
    mul(vec![numerator, pow(denominator, Expr::int(-1))])
}
fn square(expr: &Expr) -> Expr {
    pow(expr.clone(), Expr::int(2))
}
fn one_minus_square(expr: &Expr) -> Expr {
    sub(one(), square(expr))
}

macro_rules! unary {
    ($($name:ident => $kind:ident),* $(,)?) => {
        $(fn $name(expr: Expr) -> Expr {
            Expr::func(FuncKind::$kind, vec![expr])
        })*
    };
}

unary!(
    sqrt => Sqrt, abs => Abs, sin => Sin, cos => Cos, tan => Tan, cot => Cot,
    sec => Sec, csc => Csc, sinh => Sinh, cosh => Cosh, tanh => Tanh,
    coth => Coth, sech => Sech, csch => Csch,
);
