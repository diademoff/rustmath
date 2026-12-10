//! Exact inverse reductions for logarithms, exponentials and absolute values.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval::{as_int, constant_expr_value, log_value, valid_exp_base};

const MAX_AFFINE_DEPTH: usize = 64;
const MAX_AFFINE_TERMS: usize = 64;

pub(crate) fn minus_one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(-1))
}
pub(crate) fn reduction(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exponent) => power_reduction(base, exponent),
        Expr::Add(items) => super::exact_eval_power::log_sum_reduction(items),
        Expr::Func(kind, args) => match kind {
            FuncKind::Ln => ln_reduction(args),
            FuncKind::Log10 => log10_reduction(args),
            FuncKind::Log => log_reduction(args),
            FuncKind::Abs => abs_reduction(args),
            FuncKind::Root => super::exact_eval_root::root_reduction(args),
            FuncKind::Mixed => Expr::mixed_to_sum(args),
            FuncKind::Percent => percent_reduction(args),
            FuncKind::Gcd => gcd_reduction(args),
            FuncKind::Lcm => lcm_reduction(args),
            FuncKind::Mod => mod_reduction(args),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if let Some(one) = super::exact_eval_power::unit_base_power_reduction(base, exponent) {
        return Some(one);
    }
    if let Some(reduced) = super::exact_eval_root::power_root_or_zero_reduction(base, exponent) {
        return Some(reduced);
    }
    if let Some(simplified) = simplify_arg(exponent) {
        return Some(Expr::pow(base.clone(), simplified));
    }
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
    {
        if log_base == base {
            return Some(argument.clone());
        }
        if let Some(power) = super::exact_eval_power::exact_base_power(base, log_base) {
            return Some(Expr::pow(argument.clone(), Expr::int(power)));
        }
    }
    if let Some(reduced) = super::exact_eval_power::scaled_log_power_reduction(base, exponent) {
        return Some(reduced);
    }
    if let Some(split) = super::domain_filter_log_ext::split_shifted_power(base, exponent) {
        return Some(split);
    }
    if matches!(base, Expr::Const(MathConst::E)) && as_int(exponent).is_some_and(Int::is_zero) {
        return Some(Expr::int(1));
    }
    let power = as_int(exponent).and_then(Int::to_i64)?;
    int_power_reduction(base, power)
}

fn int_power_reduction(base: &Expr, power: i64) -> Option<Expr> {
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
        Expr::Mul(items)
            if (2..=8).contains(&power)
                && items
                    .iter()
                    .any(|item| matches!(item, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))) =>
        {
            Some(Expr::mul(
                items
                    .iter()
                    .map(|item| Expr::pow(item.clone(), Expr::int(power)))
                    .collect(),
            ))
        }
        _ => None,
    }
}

fn simplify_arg(argument: &Expr) -> Option<Expr> {
    if let Some(value) = QuadSurd::try_from_expr(argument).ok().flatten()
        && value.b().is_zero()
    {
        let simplified = value.to_expr();
        return (simplified != *argument).then_some(simplified);
    }
    simplify_const_affine(argument).filter(|simplified| simplified != argument)
}

fn simplify_const_affine(expr: &Expr) -> Option<Expr> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let (constant, terms) = collect_affine(expr, 0)?;
    if terms.is_empty() {
        return Some(rat_to_expr(&constant));
    }
    if constant.is_zero() && terms.len() == 1 {
        let (atom, coeff) = terms.into_iter().next()?;
        if coeff.is_one() {
            return Some(atom);
        }
        return Some(Expr::mul(vec![rat_to_expr(&coeff), atom]));
    }
    None
}

fn collect_affine(expr: &Expr, depth: usize) -> Option<(Rat, BTreeMap<Expr, Rat>)> {
    if depth > MAX_AFFINE_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(v) => Some((Rat::from_int(v.clone()), BTreeMap::new())),
        Expr::Rat(q) => Some((q.clone(), BTreeMap::new())),
        Expr::Add(items) => add_affine(items, depth + 1),
        Expr::Mul(items) => mul_affine(items, depth + 1),
        _ => {
            let mut terms = BTreeMap::new();
            terms.insert(expr.clone(), Rat::one());
            Some((Rat::zero(), terms))
        }
    }
}

fn add_affine(items: &[Expr], depth: usize) -> Option<(Rat, BTreeMap<Expr, Rat>)> {
    let mut constant = Rat::zero();
    let mut terms: BTreeMap<Expr, Rat> = BTreeMap::new();
    for item in items {
        let (c, map) = collect_affine(item, depth)?;
        constant = constant.checked_add(&c).ok()?;
        for (atom, coeff) in map {
            let next = match terms.remove(&atom) {
                Some(prev) => prev.checked_add(&coeff).ok()?,
                None => coeff,
            };
            if !next.is_zero() {
                terms.insert(atom, next);
            }
            if terms.len() > MAX_AFFINE_TERMS {
                return None;
            }
        }
    }
    Some((constant, terms))
}

fn mul_affine(items: &[Expr], depth: usize) -> Option<(Rat, BTreeMap<Expr, Rat>)> {
    let mut constant = Rat::one();
    let mut terms: BTreeMap<Expr, Rat> = BTreeMap::new();
    for item in items {
        let (c, map) = collect_affine(item, depth)?;
        if terms.is_empty() {
            let scalar = constant;
            constant = scalar.checked_mul(&c).ok()?;
            for (atom, coeff) in map {
                let scaled = scalar.checked_mul(&coeff).ok()?;
                if !scaled.is_zero() {
                    terms.insert(atom, scaled);
                }
                if terms.len() > MAX_AFFINE_TERMS {
                    return None;
                }
            }
        } else if map.is_empty() {
            constant = constant.checked_mul(&c).ok()?;
            for coeff in terms.values_mut() {
                *coeff = coeff.checked_mul(&c).ok()?;
            }
            terms.retain(|_, coeff| !coeff.is_zero());
        } else {
            return None;
        }
    }
    Some((constant, terms))
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn is_positive_arg(argument: &Expr) -> bool {
    matches!(argument, Expr::Const(MathConst::E))
        || constant_expr_value(argument).and_then(|value| value.sign_real().ok())
            == Some(core::cmp::Ordering::Greater)
}
/// True when the constant expression is provably `>= 0`.
pub(crate) fn is_provably_non_negative_const(expr: &Expr) -> bool {
    is_provably_positive_const(expr)
        || constant_expr_value(expr).is_some_and(|value| value.is_zero())
}

pub(crate) fn is_provably_positive_const(expr: &Expr) -> bool {
    if is_positive_atom(expr) {
        return true;
    }
    if !expr.free_symbols().is_empty() {
        return false;
    }
    if super::domain_filter_log_ext::is_interval_positive(expr) {
        return true;
    }
    let Some((constant, terms)) = collect_affine(expr, 0) else {
        return false;
    };
    if constant.is_negative() {
        return false;
    }
    let all_pos = terms
        .iter()
        .all(|(atom, coeff)| coeff.is_positive() && is_positive_atom(atom));
    all_pos && (constant.is_positive() || !terms.is_empty())
}

fn is_positive_atom(expr: &Expr) -> bool {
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

fn exact_rat_power_parts(expr: &Expr) -> Option<(Rat, Rat)> {
    if let Some(val) = super::exact_eval::constant_rational(expr) {
        return val.is_positive().then_some((val, Rat::one()));
    }
    match expr {
        Expr::Pow(base, exponent) => {
            let b = super::exact_eval::constant_rational(base).filter(Rat::is_positive)?;
            let e = super::exact_eval::constant_rational(exponent)?;
            Some((b, e))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let b = super::exact_eval::constant_rational(&args[0]).filter(Rat::is_positive)?;
            Some((b, Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = as_int(&args[0])?.to_i64().filter(|&d| d >= 2)?;
            let b = super::exact_eval::constant_rational(&args[1]).filter(Rat::is_positive)?;
            Some((b, Rat::new(Int::from_i64(1), Int::from_i64(deg)).ok()?))
        }
        _ => None,
    }
}

fn log_power_ratio(argument: &Expr, base: &Expr) -> Option<Expr> {
    let (base_val, base_exp) = exact_rat_power_parts(base)?;
    if base_val.is_one() || base_exp.is_zero() {
        return None;
    }
    let (arg_val, arg_exp) = exact_rat_power_parts(argument)?;
    if arg_val.is_one() || arg_exp.is_zero() {
        return Some(Expr::int(0));
    }
    let k = log_value(
        &QuadSurd::from_rat(&arg_val),
        &QuadSurd::from_rat(&base_val),
    )?;
    if !k.b().is_zero() {
        return None;
    }
    let ratio = k
        .a()
        .checked_mul(&arg_exp)
        .ok()?
        .checked_div(&base_exp)
        .ok()?;
    Some(rat_to_expr(&ratio))
}

fn log_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument, base] = args else {
        return None;
    };
    if matches!(base, Expr::Const(MathConst::E)) {
        return Some(Expr::ln(argument.clone()));
    }
    if super::exact_eval::constant_rational(base) == Some(Rat::from_i64(10)) {
        return Some(Expr::log10(argument.clone()));
    }
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::log(simplified, base.clone()));
    }
    if let Some(simplified) = simplify_arg(base) {
        return Some(Expr::log(argument.clone(), simplified));
    }
    if let Some(ratio) = log_power_ratio(argument, base) {
        return Some(ratio);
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

fn percent_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    Some(Expr::mul(vec![
        argument.clone(),
        Expr::pow(Expr::int(100), Expr::int(-1)),
    ]))
}

fn int_pair(args: &[Expr]) -> Option<(Int, Int)> {
    let [left, right] = args else {
        return None;
    };
    Some((signed_int(left)?, signed_int(right)?))
}

/// Reads a signed integer literal or a product of literals.
fn signed_int(expr: &Expr) -> Option<Int> {
    match expr {
        Expr::Int(value) => Some(value.clone()),
        Expr::Rat(value) if value.is_integer() => Some(value.numer()),
        Expr::Mul(items) => items.iter().try_fold(Int::one(), |total, item| {
            total.checked_mul(&signed_int(item)?).ok()
        }),
        _ => None,
    }
}

fn gcd_reduction(args: &[Expr]) -> Option<Expr> {
    let (left, right) = int_pair(args)?;
    (!left.is_zero() || !right.is_zero()).then(|| Expr::Int(left.gcd(&right)))
}

fn lcm_reduction(args: &[Expr]) -> Option<Expr> {
    let (left, right) = int_pair(args)?;
    if left.is_zero() || right.is_zero() {
        return None;
    }
    let divisor = left.gcd(&right);
    let product = left.abs().checked_mul(&right.abs()).ok()?;
    product
        .checked_div_exact(&divisor)
        .ok()
        .flatten()
        .map(Expr::Int)
}

fn mod_reduction(args: &[Expr]) -> Option<Expr> {
    let (dividend, divisor) = int_pair(args)?;
    divisor
        .is_positive()
        .then(|| dividend.checked_rem_euclid(&divisor).ok())
        .flatten()
        .map(Expr::Int)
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
    if let Some(value) = constant_expr_value(argument)
        && let Some(sign) = value.sign_real().ok()
    {
        return if sign == core::cmp::Ordering::Less {
            Some(value.checked_mul(&minus_one()).ok()?.to_expr())
        } else {
            Some(value.to_expr())
        };
    }
    if super::domain_filter_log_ext::is_interval_positive(argument) {
        return Some(argument.clone());
    }
    if super::domain_filter_log_ext::is_interval_negative(argument) {
        return Some(Expr::mul(vec![Expr::int(-1), argument.clone()]));
    }
    None
}
