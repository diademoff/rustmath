//! Exact point evaluation and inverse reductions for `verify`.

use std::collections::BTreeMap;

use super::eval;
use super::rational_eval;
use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

const MAX_EVAL_DEPTH: usize = 128;

pub(crate) type Values = BTreeMap<SymbolId, QuadSurd>;
pub(crate) fn as_int(expr: &Expr) -> Option<&Int> {
    match expr {
        Expr::Int(value) => Some(value),
        _ => None,
    }
}

pub(crate) fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}

fn minus_one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(-1))
}
pub(crate) fn reduction(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exponent) => power_reduction(base, exponent),
        Expr::Func(kind, args) => match kind {
            FuncKind::Ln => ln_reduction(args),
            FuncKind::Log10 => log10_reduction(args),
            FuncKind::Log => log_reduction(args),
            FuncKind::Abs => abs_reduction(args),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if base == &Expr::Const(MathConst::E)
        && let Expr::Func(FuncKind::Ln, args) = exponent
        && let [argument] = args.as_slice()
    {
        return Some(argument.clone());
    }
    if matches!(base, Expr::Int(value) if *value == Int::from_u64(10))
        && let Expr::Func(FuncKind::Log10, args) = exponent
        && let [argument] = args.as_slice()
    {
        return Some(argument.clone());
    }
    if let Expr::Func(FuncKind::Log, args) = exponent
        && let [argument, log_base] = args.as_slice()
        && log_base == base
    {
        return Some(argument.clone());
    }
    if matches!(base, Expr::Const(MathConst::E)) && as_int(exponent).is_some_and(Int::is_zero) {
        return Some(Expr::int(1));
    }
    let power = as_int(exponent).and_then(Int::to_i64)?;
    if power == 1 {
        return Some(base.clone());
    }
    if power == 0 && base == &Expr::Const(MathConst::E) {
        return Some(Expr::int(1));
    }
    match base {
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let degree = as_int(&args[0]).and_then(Int::to_i64)?;
            (degree == power).then(|| args[1].clone())
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if power == 2 {
                return Some(args[0].clone());
            }
            (power > 0 && power % 2 == 0).then(|| Expr::pow(args[0].clone(), Expr::int(power / 2)))
        }
        _ => None,
    }
}

fn simplify_arg(argument: &Expr) -> Option<Expr> {
    let value = QuadSurd::try_from_expr(argument).ok().flatten()?;
    if !value.b().is_zero() {
        return None;
    }
    let simplified = value.to_expr();
    (simplified != *argument).then_some(simplified)
}
fn is_positive_arg(argument: &Expr) -> bool {
    matches!(argument, Expr::Const(MathConst::E))
        || constant_expr_value(argument).and_then(|value| value.sign_real().ok())
            == Some(core::cmp::Ordering::Greater)
}
pub(crate) fn is_provably_positive_const(expr: &Expr) -> bool {
    if is_positive_arg(expr) {
        return true;
    }
    match expr {
        Expr::Pow(base, exponent) => {
            valid_exp_base(base)
                && exponent.free_symbols().is_empty()
                && constant_expr_value(exponent).is_some()
        }
        _ => false,
    }
}
fn constant_atom(expr: &Expr) -> Option<Expr> {
    expr.free_symbols()
        .is_empty()
        .then(|| Expr::sym(&format!("{expr}")))
}

fn ten() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(10))
}

fn ln_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::ln(simplified));
    }
    if argument == &Expr::Const(MathConst::E) {
        return Some(Expr::int(1));
    }
    if let Expr::Pow(base, exponent) = argument
        && base.as_ref() == &Expr::Const(MathConst::E)
    {
        return Some(exponent.as_ref().clone());
    }
    if matches!(argument, Expr::Int(value) if value.is_one()) {
        return Some(Expr::int(0));
    }
    is_positive_arg(argument)
        .then(|| constant_atom(&Expr::ln(argument.clone())))
        .flatten()
}
fn log10_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::log10(simplified));
    }
    if let Expr::Pow(base, exponent) = argument
        && matches!(base.as_ref(), Expr::Int(value) if *value == Int::from_u64(10))
    {
        return Some(exponent.as_ref().clone());
    }
    if matches!(argument, Expr::Int(value) if value.is_one()) {
        return Some(Expr::int(0));
    }
    if let Some(value) = constant_expr_value(argument)
        && let Some(log) = log_value(&value, &ten())
    {
        return Some(log.to_expr());
    }
    is_positive_arg(argument)
        .then(|| constant_atom(&Expr::log10(argument.clone())))
        .flatten()
}

fn log_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument, base] = args else {
        return None;
    };
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::log(simplified, base.clone()));
    }
    if let Some(simplified) = simplify_arg(base) {
        return Some(Expr::log(argument.clone(), simplified));
    }
    if !valid_exp_base(base) {
        return None;
    }
    if let Expr::Pow(power_base, exponent) = argument
        && power_base.as_ref() == base
    {
        return Some(exponent.as_ref().clone());
    }
    if let (Some(argument_value), Some(base_value)) =
        (constant_expr_value(argument), constant_expr_value(base))
        && let Some(log) = log_value(&argument_value, &base_value)
    {
        return Some(log.to_expr());
    }
    is_positive_arg(argument)
        .then(|| constant_atom(&Expr::log(argument.clone(), base.clone())))
        .flatten()
}

fn abs_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Expr::Pow(_, exponent) = argument
        && let Some(power) = as_int(exponent)
        && power.is_positive()
        && power.to_i64().is_some_and(|value| value % 2 == 0)
    {
        return Some(argument.clone());
    }
    let value = QuadSurd::try_from_expr(argument).ok().flatten()?;
    let sign = value.sign_real().ok()?;
    if sign == core::cmp::Ordering::Less {
        Some(value.checked_mul(&minus_one()).ok()?.to_expr())
    } else {
        Some(value.to_expr())
    }
}
pub(crate) fn eval_with(expr: &Expr, values: &Values) -> Option<QuadSurd> {
    eval_depth(expr, values, 0)
}

pub(crate) fn constant_positive_non_one(expr: &Expr) -> bool {
    constant_expr_value(expr).is_some_and(|value| {
        value.sign_real().ok() == Some(core::cmp::Ordering::Greater) && value != eval::one_surd()
    })
}

pub(crate) fn valid_exp_base(base: &Expr) -> bool {
    matches!(base, Expr::Const(MathConst::E)) || constant_positive_non_one(base)
}
pub(crate) fn eval_at_point(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    let mut values = Values::new();
    values.insert(var.clone(), point.clone());
    eval_with(expr, &values)
}

pub(crate) fn constant_expr_value(expr: &Expr) -> Option<QuadSurd> {
    eval_with(expr, &Values::new())
}

pub(crate) fn residual_at(problem: &Expr, var: &SymbolId, point: &Expr) -> Option<QuadSurd> {
    let value = QuadSurd::try_from_expr(point).ok().flatten()?;
    eval_at_point(problem, var, &value)
}
fn eval_depth(expr: &Expr, values: &Values, depth: usize) -> Option<QuadSurd> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    if let Some(simplified) = reduction(expr)
        && &simplified != expr
    {
        return eval_depth(&simplified, values, depth + 1);
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Some(QuadSurd::from_rat(&Rat::from_int(value.clone()))),
        Expr::Rat(value) => Some(QuadSurd::from_rat(value)),
        Expr::Symbol(name) => values.get(name).cloned(),
        Expr::Add(items) => fold_sum(items, values, next),
        Expr::Mul(items) => fold_product(items, values, next),
        Expr::Pow(base, exponent) => eval_power(base, exponent, values, next),
        Expr::Func(kind, args) => eval_function(kind, args, values, next),
        Expr::Rel(RelOp::Eq, left, right) => {
            let left = eval_depth(left, values, next)?;
            let right = eval_depth(right, values, next)?;
            left.checked_sub(&right).ok()
        }
        Expr::Const(_) | Expr::Rel(_, _, _) | Expr::System(_) | Expr::Opaque(_) => None,
    }
}

fn fold_sum(items: &[Expr], values: &Values, depth: usize) -> Option<QuadSurd> {
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for item in items {
        total = total.checked_add(&eval_depth(item, values, depth)?).ok()?;
    }
    Some(total)
}

fn fold_product(items: &[Expr], values: &Values, depth: usize) -> Option<QuadSurd> {
    let mut total = QuadSurd::from_rat(&Rat::one());
    for item in items {
        total = total.checked_mul(&eval_depth(item, values, depth)?).ok()?;
    }
    Some(total)
}
fn eval_power(base: &Expr, exponent: &Expr, values: &Values, depth: usize) -> Option<QuadSurd> {
    let value = eval_depth(base, values, depth)?;
    let power = match as_rat(exponent) {
        Some(power) => power,
        None => rational_value(&eval_depth(exponent, values, depth)?)?,
    };
    if power.is_integer() {
        return integer_power(&value, i32::try_from(power.numer().to_i64()?).ok()?);
    }
    if power.denom() != Int::from_i64(2) {
        return None;
    }
    let root = rational_eval::sqrt_value(&value)?;
    let numerator = power.numer().to_i64()?;
    integer_power(&root, i32::try_from(numerator).ok()?)
}
fn integer_power(value: &QuadSurd, power: i32) -> Option<QuadSurd> {
    let magnitude = power.unsigned_abs();
    let powered = value.checked_pow(magnitude).ok()?;
    if power >= 0 {
        Some(powered)
    } else {
        QuadSurd::from_rat(&Rat::one()).checked_div(&powered).ok()
    }
}
fn eval_function(
    kind: &FuncKind,
    args: &[Expr],
    values: &Values,
    depth: usize,
) -> Option<QuadSurd> {
    match kind {
        FuncKind::Abs => abs_value(&eval_depth(args.first()?, values, depth)?),
        FuncKind::Sqrt => rational_eval::sqrt_value(&eval_depth(args.first()?, values, depth)?),
        FuncKind::Root if args.len() == 2 => {
            let degree = as_int(&args[0]).and_then(Int::to_i64)?;
            let degree = u32::try_from(degree).ok()?;
            let radicand = eval_depth(&args[1], values, depth)?;
            rational_eval::nth_root_value(&radicand, degree)
        }
        FuncKind::Ln => ln_value(&eval_depth(args.first()?, values, depth)?),
        FuncKind::Log10 => exact_log(
            &eval_depth(args.first()?, values, depth)?,
            &QuadSurd::from_rat(&Rat::from_i64(10)),
        ),
        FuncKind::Log if args.len() == 2 => {
            let argument = eval_depth(&args[0], values, depth)?;
            let base = eval_depth(&args[1], values, depth)?;
            log_value(&argument, &base)
        }
        _ => None,
    }
}
fn abs_value(value: &QuadSurd) -> Option<QuadSurd> {
    match value.sign_real().ok()? {
        core::cmp::Ordering::Less => value.checked_mul(&minus_one()).ok(),
        _ => Some(value.clone()),
    }
}
fn ln_value(value: &QuadSurd) -> Option<QuadSurd> {
    (value == &QuadSurd::from_rat(&Rat::one())).then(|| QuadSurd::from_rat(&Rat::zero()))
}
pub(crate) fn log_value(argument: &QuadSurd, base: &QuadSurd) -> Option<QuadSurd> {
    let base_ok =
        base.sign_real().ok() == Some(core::cmp::Ordering::Greater) && base != &eval::one_surd();
    let argument_ok = argument.sign_real().ok() == Some(core::cmp::Ordering::Greater);
    if !base_ok || !argument_ok {
        return None;
    }
    if argument == &QuadSurd::from_rat(&Rat::one()) {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    }
    if argument == base {
        return Some(QuadSurd::from_rat(&Rat::one()));
    }
    exact_log(argument, base)
}
fn exact_log(argument: &QuadSurd, base: &QuadSurd) -> Option<QuadSurd> {
    let argument = rational_value(argument)?;
    let base = rational_value(base)?;
    if !base.is_positive() || base.is_one() || !argument.is_positive() {
        return None;
    }
    let mut power = Rat::one();
    for exponent in 0..=64i64 {
        if power == argument {
            return Some(QuadSurd::from_rat(&Rat::from_i64(exponent)));
        }
        power = power.checked_mul(&base).ok()?;
    }
    let mut power = Rat::one();
    for exponent in 1..=64i64 {
        power = power.checked_div(&base).ok()?;
        if power == argument {
            return Some(QuadSurd::from_rat(&Rat::from_i64(-exponent)));
        }
    }
    None
}
fn rational_value(value: &QuadSurd) -> Option<Rat> {
    value.b().is_zero().then(|| value.a().clone())
}
