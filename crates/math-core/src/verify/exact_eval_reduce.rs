//! Exact inverse reductions for logarithms, exponentials and absolute values.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval::{as_int, constant_expr_value, log_value, valid_exp_base};

pub(crate) fn minus_one() -> QuadSurd {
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
