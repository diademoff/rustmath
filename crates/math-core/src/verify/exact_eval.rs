//! Exact point evaluation and inverse reductions for `verify`.

use std::cell::Cell;
use std::collections::BTreeMap;

use super::eval;
use super::rational_eval;
use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

const MAX_EVAL_DEPTH: usize = 128;
const MAX_EVAL_STEPS: usize = 2048;

thread_local! {
    static EVAL_STATE: Cell<Option<(usize, usize)>> = const { Cell::new(None) };
}

struct EvalFrame {
    outer: bool,
    prev_depth: usize,
}

impl EvalFrame {
    fn enter() -> Option<Self> {
        EVAL_STATE.with(|cell| match cell.get() {
            None => {
                cell.set(Some((MAX_EVAL_STEPS - 1, 1)));
                Some(Self {
                    outer: true,
                    prev_depth: 0,
                })
            }
            Some((rem, depth)) => {
                if rem == 0 || depth > MAX_EVAL_DEPTH {
                    return None;
                }
                cell.set(Some((rem - 1, depth + 1)));
                Some(Self {
                    outer: false,
                    prev_depth: depth,
                })
            }
        })
    }
}

impl Drop for EvalFrame {
    fn drop(&mut self) {
        EVAL_STATE.with(|cell| {
            if self.outer {
                cell.set(None);
            } else if let Some((rem, _)) = cell.get() {
                cell.set(Some((rem, self.prev_depth)));
            }
        });
    }
}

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
    is_provably_non_negative_const, is_provably_positive_const, minus_one,
};

pub(crate) fn reduction(expr: &Expr) -> Option<Expr> {
    let _frame = EvalFrame::enter()?;
    super::exact_eval_reduce::reduction_body(expr)
}

pub(crate) fn power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let _frame = EvalFrame::enter()?;
    super::exact_eval_reduce::power_reduction_body(base, exponent)
}

pub(crate) fn eval_with(expr: &Expr, values: &Values) -> Option<QuadSurd> {
    if let Expr::Rel(RelOp::Eq, left, right) = expr {
        let left = eval_depth(left, values)?;
        let right = eval_depth(right, values)?;
        return left.checked_sub(&right).ok();
    }
    eval_depth(expr, values)
}

pub(crate) fn constant_positive_non_one(expr: &Expr) -> bool {
    constant_expr_value(expr).is_some_and(|value| {
        value.sign_real().ok() == Some(core::cmp::Ordering::Greater) && value != eval::one_surd()
    })
}

pub(crate) fn valid_exp_base(base: &Expr) -> bool {
    matches!(base, Expr::Const(MathConst::E | MathConst::Pi)) || constant_positive_non_one(base)
}
pub(crate) fn eval_at_point(expr: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<QuadSurd> {
    let mut values = Values::new();
    values.insert(var.clone(), point.clone());
    eval_with(expr, &values)
}

pub(crate) fn constant_expr_value(expr: &Expr) -> Option<QuadSurd> {
    eval_depth(expr, &Values::new())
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
fn eval_depth(expr: &Expr, values: &Values) -> Option<QuadSurd> {
    let _frame = EvalFrame::enter()?;
    let is_leaf = matches!(
        expr,
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) | Expr::Const(_)
    );
    if !is_leaf
        && let Some(simplified) = reduction(expr)
        && &simplified != expr
    {
        return eval_depth(&simplified, values);
    }
    match expr {
        Expr::Int(value) => Some(QuadSurd::from_rat(&Rat::from_int(value.clone()))),
        Expr::Rat(value) => Some(QuadSurd::from_rat(value)),
        Expr::Symbol(name) => values.get(name).cloned(),
        Expr::Add(items) => fold_sum(items, values),
        Expr::Mul(items) => fold_product(items, values),
        Expr::Pow(base, exponent) => eval_power(base, exponent, values),
        Expr::Func(kind, args) => eval_function(kind, args, values),
        Expr::Const(_) | Expr::Rel(_, _, _) | Expr::System(_) | Expr::Opaque(_) => None,
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            None
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => None,
    }
}

fn fold_sum(items: &[Expr], values: &Values) -> Option<QuadSurd> {
    let mut total = QuadSurd::from_rat(&Rat::zero());
    for item in items {
        total = total.checked_add(&eval_depth(item, values)?).ok()?;
    }
    Some(total)
}

fn fold_product(items: &[Expr], values: &Values) -> Option<QuadSurd> {
    let mut total = QuadSurd::from_rat(&Rat::one());
    let mut combined_rad: Option<QuadSurd> = None;
    for item in items {
        if let Expr::Func(FuncKind::Sqrt, args) = item
            && let [rad] = args.as_slice()
        {
            let val = eval_depth(rad, values)?;
            if val.sign_real().ok() == Some(core::cmp::Ordering::Less) {
                return None;
            }
            combined_rad = Some(match combined_rad {
                None => val,
                Some(prev) => prev.checked_mul(&val).ok()?,
            });
            continue;
        }
        total = total.checked_mul(&eval_depth(item, values)?).ok()?;
    }
    if let Some(rad) = combined_rad {
        total = total.checked_mul(&rational_eval::sqrt_value(&rad)?).ok()?;
    }
    Some(total)
}
fn eval_power(base: &Expr, exponent: &Expr, values: &Values) -> Option<QuadSurd> {
    let power = match as_rat(exponent) {
        Some(power) => power,
        None => rational_value(&eval_depth(exponent, values)?)?,
    };
    if power.is_zero() {
        let nonzero = eval_depth(base, values)
            .map(|value| !value.is_zero())
            .unwrap_or_else(|| {
                values.is_empty() && super::domain_filter_log_ext::is_interval_nonzero(base)
            });
        return nonzero.then(|| QuadSurd::from_rat(&Rat::one()));
    }
    let value = eval_depth(base, values)?;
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
fn eval_function(kind: &FuncKind, args: &[Expr], values: &Values) -> Option<QuadSurd> {
    match kind {
        FuncKind::Abs => abs_value(&eval_depth(args.first()?, values)?),
        FuncKind::Sqrt => rational_eval::sqrt_value(&eval_depth(args.first()?, values)?),
        FuncKind::Root if args.len() == 2 => {
            let degree = as_int(&args[0]).and_then(Int::to_i64)?;
            let degree = u32::try_from(degree).ok()?;
            let radicand = eval_depth(&args[1], values)?;
            rational_eval::nth_root_value(&radicand, degree)
        }
        FuncKind::Ln => ln_value(&eval_depth(args.first()?, values)?),
        FuncKind::Log10 => exact_log(
            &eval_depth(args.first()?, values)?,
            &QuadSurd::from_rat(&Rat::from_i64(10)),
        ),
        FuncKind::Log if args.len() == 2 => {
            let argument = eval_depth(&args[0], values)?;
            let base = eval_depth(&args[1], values)?;
            log_value(&argument, &base)
        }
        FuncKind::Mixed if args.len() == 3 => {
            let whole = eval_depth(&args[0], values)?;
            let num = eval_depth(&args[1], values)?;
            let den = eval_depth(&args[2], values)?;
            let fraction = num.checked_div(&den).ok()?;
            whole.checked_add(&fraction).ok()
        }
        FuncKind::Percent if args.len() == 1 => {
            let value = eval_depth(&args[0], values)?;
            value
                .checked_div(&QuadSurd::from_rat(&Rat::from_i64(100)))
                .ok()
        }
        FuncKind::Factorial if args.len() == 1 => {
            let n = as_int(&args[0]).and_then(Int::to_i64)?;
            if !(0..=20).contains(&n) {
                return None;
            }
            let fact = (1..=n).try_fold(1i64, i64::checked_mul)?;
            Some(QuadSurd::from_rat(&Rat::from_i64(fact)))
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
    let (arg_r, arg_w) = positive_rat_or_pure_surd_sq(argument)?;
    let (base_r, base_w) = positive_rat_or_pure_surd_sq(base)?;
    if !base_r.is_positive() || base_r.is_one() || !arg_r.is_positive() {
        return None;
    }
    let raw = integer_log(&arg_r, &base_r)
        .map(Rat::from_i64)
        .or_else(|| rational_log(&arg_r, &base_r))?;
    let scaled = raw.checked_mul(&arg_w).ok()?.checked_div(&base_w).ok()?;
    Some(QuadSurd::from_rat(&scaled))
}

fn positive_rat_or_pure_surd_sq(value: &QuadSurd) -> Option<(Rat, Rat)> {
    if value.b().is_zero() {
        return value
            .a()
            .is_positive()
            .then(|| (value.a().clone(), Rat::one()));
    }
    if value.a().is_zero() && value.b().is_positive() {
        let sq = value
            .b()
            .checked_mul(value.b())
            .ok()?
            .checked_mul(&Rat::from_int(value.d().clone()))
            .ok()?;
        let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
        return sq.is_positive().then_some((sq, half));
    }
    None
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

fn exact_rat_power_parts(expr: &Expr) -> Option<(Rat, Rat)> {
    if let Some(val) = constant_rational(expr) {
        return val.is_positive().then_some((val, Rat::one()));
    }
    match expr {
        Expr::Pow(base, exponent) => {
            let b = constant_rational(base).filter(Rat::is_positive)?;
            let e = constant_rational(exponent)?;
            Some((b, e))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let b = constant_rational(&args[0]).filter(Rat::is_positive)?;
            Some((b, Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = as_int(&args[0])?.to_i64().filter(|&d| d >= 2)?;
            let b = constant_rational(&args[1]).filter(Rat::is_positive)?;
            Some((b, Rat::new(Int::from_i64(1), Int::from_i64(deg)).ok()?))
        }
        _ => None,
    }
}

pub(super) fn log_power_ratio(argument: &Expr, base: &Expr) -> Option<Expr> {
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
    Some(if ratio.is_integer() {
        Expr::Int(ratio.numer())
    } else {
        Expr::Rat(ratio)
    })
}
