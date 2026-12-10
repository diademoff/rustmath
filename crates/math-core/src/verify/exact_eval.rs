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

pub(crate) use super::exact_eval_power::power_normal_form;
pub(crate) use super::exact_eval_reduce::{
    is_provably_non_negative_const, is_provably_positive_const, minus_one, power_reduction,
    reduction,
};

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

/// Exact rational value of a constant expression, when it is rational.
pub(crate) fn constant_rational(expr: &Expr) -> Option<Rat> {
    if let Some(value) = as_rat(expr) {
        return Some(value);
    }
    let value = constant_expr_value(expr)?;
    value.b().is_zero().then(|| value.a().clone())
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
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            None
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => None,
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
    let mut combined_rad: Option<QuadSurd> = None;
    for item in items {
        if let Expr::Func(FuncKind::Sqrt, args) = item
            && let [rad] = args.as_slice()
        {
            let val = eval_depth(rad, values, depth)?;
            if val.sign_real().ok() == Some(core::cmp::Ordering::Less) {
                return None;
            }
            combined_rad = Some(match combined_rad {
                None => val,
                Some(prev) => prev.checked_mul(&val).ok()?,
            });
            continue;
        }
        total = total.checked_mul(&eval_depth(item, values, depth)?).ok()?;
    }
    if let Some(rad) = combined_rad {
        total = total.checked_mul(&rational_eval::sqrt_value(&rad)?).ok()?;
    }
    Some(total)
}
fn eval_power(base: &Expr, exponent: &Expr, values: &Values, depth: usize) -> Option<QuadSurd> {
    let power = match as_rat(exponent) {
        Some(power) => power,
        None => rational_value(&eval_depth(exponent, values, depth)?)?,
    };
    if power.is_zero() {
        let nonzero = eval_depth(base, values, depth)
            .map(|value| !value.is_zero())
            .unwrap_or_else(|| {
                values.is_empty() && super::domain_filter_log_ext::is_interval_nonzero(base)
            });
        return nonzero.then(|| QuadSurd::from_rat(&Rat::one()));
    }
    let value = eval_depth(base, values, depth)?;
    if power.is_integer() {
        return integer_power(&value, i32::try_from(power.numer().to_i64()?).ok()?);
    }
    let denom = u32::try_from(power.denom().to_i64()?).ok()?;
    let root = if denom == 2 {
        rational_eval::sqrt_value(&value)?
    } else {
        rational_eval::nth_root_value(&value, denom)?
    };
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
        FuncKind::Mixed if args.len() == 3 => {
            let whole = eval_depth(&args[0], values, depth)?;
            let num = eval_depth(&args[1], values, depth)?;
            let den = eval_depth(&args[2], values, depth)?;
            let fraction = num.checked_div(&den).ok()?;
            whole.checked_add(&fraction).ok()
        }
        FuncKind::Percent if args.len() == 1 => {
            let value = eval_depth(&args[0], values, depth)?;
            value
                .checked_div(&QuadSurd::from_rat(&Rat::from_i64(100)))
                .ok()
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
    if let Some(power) = integer_log(&argument, &base) {
        return Some(QuadSurd::from_rat(&Rat::from_i64(power)));
    }
    rational_log(&argument, &base).map(|power| QuadSurd::from_rat(&power))
}

fn integer_log(argument: &Rat, base: &Rat) -> Option<i64> {
    let mut power = Rat::one();
    for exponent in 0..=64i64 {
        if &power == argument {
            return Some(exponent);
        }
        power = power.checked_mul(base).ok()?;
    }
    let mut power = Rat::one();
    for exponent in 1..=64i64 {
        power = power.checked_div(base).ok()?;
        if &power == argument {
            return Some(-exponent);
        }
    }
    None
}

/// Exact rational logarithm from prime exponents of `argument` and `base`.
fn rational_log(argument: &Rat, base: &Rat) -> Option<Rat> {
    let argument = prime_exponents(argument)?;
    let base = prime_exponents(base)?;
    if base.is_empty() {
        return None;
    }
    let mut primes: Vec<i64> = argument.keys().chain(base.keys()).copied().collect();
    primes.sort_unstable();
    primes.dedup();
    let mut exponent: Option<Rat> = None;
    for prime in primes {
        let top = *argument.get(&prime).unwrap_or(&0);
        let bottom = *base.get(&prime).unwrap_or(&0);
        if bottom == 0 {
            if top != 0 {
                return None;
            }
            continue;
        }
        let value = Rat::from_i64(top)
            .checked_div(&Rat::from_i64(bottom))
            .ok()?;
        match &exponent {
            None => exponent = Some(value),
            Some(found) if *found == value => {}
            Some(_) => return None,
        }
    }
    exponent
}

fn prime_exponents(value: &Rat) -> Option<BTreeMap<i64, i64>> {
    let mut exponents: BTreeMap<i64, i64> = factor_integer(value.numer().to_i64()?)?
        .into_iter()
        .map(|(prime, power)| (prime, i64::from(power)))
        .collect();
    for (prime, power) in factor_integer(value.denom().to_i64()?)? {
        let entry = exponents.entry(prime).or_insert(0);
        *entry = entry.checked_sub(i64::from(power))?;
    }
    exponents.retain(|_, power| *power != 0);
    Some(exponents)
}

const MAX_FACTOR_VALUE: i64 = 1_000_000_000;

fn factor_integer(value: i64) -> Option<BTreeMap<i64, u32>> {
    if value <= 0 || value > MAX_FACTOR_VALUE {
        return None;
    }
    let mut remaining = value;
    let mut factors = BTreeMap::new();
    let mut prime = 2i64;
    while prime.saturating_mul(prime) <= remaining {
        while remaining % prime == 0 {
            *factors.entry(prime).or_insert(0) += 1;
            remaining /= prime;
        }
        prime = if prime == 2 { 3 } else { prime + 2 };
    }
    if remaining > 1 {
        *factors.entry(remaining).or_insert(0) += 1;
    }
    Some(factors)
}
fn rational_value(value: &QuadSurd) -> Option<Rat> {
    value.b().is_zero().then(|| value.a().clone())
}
