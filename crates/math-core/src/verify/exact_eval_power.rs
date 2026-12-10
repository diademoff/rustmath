//! Exact logarithm-product and power normal forms used by `verify`.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::exact_eval::{as_rat, constant_expr_value};

/// Reduces `1^e -> 1` for finite real constant `e`, and `0^e -> 0` for strictly
/// positive finite real constant `e`, avoiding integer bit-budget exhaustion on
/// huge exponents like `1^(2^235423523)` or `0^(5^6431564)`.
pub(crate) fn unit_base_power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let base_is_one =
        matches!(base, Expr::Int(v) if v.is_one()) || matches!(base, Expr::Rat(v) if v.is_one());
    if base_is_one && is_finite_real_const(exponent, 0) {
        return Some(Expr::int(1));
    }
    let base_is_zero =
        matches!(base, Expr::Int(v) if v.is_zero()) || matches!(base, Expr::Rat(v) if v.is_zero());
    (base_is_zero && is_positive_const(exponent, 0)).then(|| Expr::int(0))
}

fn is_finite_real_const(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|item| is_finite_real_const(item, next))
        }
        Expr::Pow(base, exp) => {
            is_finite_real_const(base, next)
                && is_finite_real_const(exp, next)
                && (is_positive_const(base, next)
                    || matches!(exp.as_ref(), Expr::Int(v) if v.is_positive()))
        }
        _ => false,
    }
}

fn is_positive_const(expr: &Expr, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match expr {
        Expr::Int(v) => v.is_positive(),
        Expr::Rat(v) => v.is_positive(),
        Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Pow(base, exp) => {
            is_positive_const(base, depth + 1) && is_finite_real_const(exp, depth + 1)
        }
        _ => false,
    }
}

/// Reduces `b^(k * log_b(a)) -> a^k` (and `e^(k*ln(a))`, `10^(k*log10(a))`,
/// `(b^p)^(k*log_b(a)) -> a^(p*k)`) for positive `a` and small integer `k`.
pub(crate) fn scaled_log_power_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    let Expr::Mul(_) = exponent else {
        return None;
    };
    let mut flat = Vec::new();
    flatten_mul_refs(exponent, &mut flat);
    let mut coeff_rat = Rat::one();
    let mut log_term: Option<&Expr> = None;
    for item in flat {
        if let Some(q) = constant_rational_of(item) {
            coeff_rat = coeff_rat.checked_mul(&q).ok()?;
        } else if log_term.is_none() {
            log_term = Some(item);
        } else {
            return None;
        }
    }
    let log_term = log_term?;
    let coeff = coeff_rat
        .is_integer()
        .then(|| coeff_rat.numer().to_i64())
        .flatten()
        .filter(|v| v.abs() <= 16)?;
    let (argument, multiplier) = match log_term {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && base == &Expr::Const(MathConst::E) => {
            (&args[0], 1i64)
        }
        Expr::Func(FuncKind::Log10, args)
            if args.len() == 1 && matches!(small_int(base), Some(10)) =>
        {
            (&args[0], 1i64)
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            if &args[1] == base {
                (&args[0], 1i64)
            } else {
                (&args[0], exact_base_power(base, &args[1])?)
            }
        }
        _ => return None,
    };
    let arg_val = constant_expr_value(argument)?;
    if arg_val.sign_real().ok() != Some(core::cmp::Ordering::Greater) {
        return None;
    }
    let total_exp = coeff.checked_mul(multiplier)?;
    (total_exp.abs() <= 16).then(|| Expr::pow(argument.clone(), Expr::int(total_exp)))
}

fn flatten_mul_refs<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| flatten_mul_refs(i, out)),
        other => out.push(other),
    }
}

fn small_int(expr: &Expr) -> Option<i64> {
    let q = constant_rational_of(expr)?;
    q.is_integer()
        .then(|| q.numer().to_i64())
        .flatten()
        .filter(|v| v.abs() <= 16)
}

/// Returns `(p, q)` when positive integers `a = g^p` and `b = g^q` share a base `g >= 2`.
pub(crate) fn common_base_exponents(left: &Expr, right: &Expr) -> Option<(i64, i64)> {
    if left == right && super::exact_eval::valid_exp_base(left) {
        return Some((1, 1));
    }
    if let Some(p) = exact_base_power(left, right) {
        return Some((p, 1));
    }
    if let Some(q) = exact_base_power(right, left) {
        return Some((1, q));
    }
    let a = positive_integer_gt_one(left)?;
    let b = positive_integer_gt_one(right)?;
    for g in 2..=32_i64 {
        if let (Some(p), Some(q)) = (int_log_exact(a, g), int_log_exact(b, g)) {
            return Some((p, q));
        }
    }
    None
}

/// Returns `(p, q)` when `left = g^p` and `right = g^q` for a real base `g > 1`.
pub(crate) fn common_gt_one_exponents(left: &Expr, right: &Expr) -> Option<(i64, i64)> {
    if matches!(left, Expr::Const(MathConst::E)) && matches!(right, Expr::Const(MathConst::E)) {
        return Some((1, 1));
    }
    if super::eval::eval_diff_is_zero(&Expr::mul(vec![left.clone(), right.clone()]), &Expr::int(1))
        && let Some((lo, hi)) = super::rat_interval::rat_interval(left, 0)
    {
        if lo > Rat::one() {
            return Some((1, -1));
        }
        if lo.is_positive() && hi < Rat::one() {
            return Some((-1, 1));
        }
    }
    let rl = constant_rational_of(left)?;
    let rr = constant_rational_of(right)?;
    if !rl.is_positive() || rl.is_one() || !rr.is_positive() || rr.is_one() {
        return None;
    }
    let (a, sl) = if rl > Rat::one() {
        (rl, 1_i64)
    } else {
        (Rat::one().checked_div(&rl).ok()?, -1_i64)
    };
    let (b, sr) = if rr > Rat::one() {
        (rr, 1_i64)
    } else {
        (Rat::one().checked_div(&rr).ok()?, -1_i64)
    };
    if a == b {
        return Some((sl, sr));
    }
    if let Some(k) = rat_power_exact(&a, &b) {
        return Some((sl * k, sr));
    }
    if let Some(k) = rat_power_exact(&b, &a) {
        return Some((sl, sr * k));
    }
    let ai = a.is_integer().then(|| a.numer().to_i64()).flatten()?;
    let bi = b.is_integer().then(|| b.numer().to_i64()).flatten()?;
    for g in 2..=32_i64 {
        if let (Some(p), Some(q)) = (int_log_exact(ai, g), int_log_exact(bi, g)) {
            return Some((sl * p, sr * q));
        }
    }
    None
}

fn rat_power_exact(target: &Rat, base: &Rat) -> Option<i64> {
    let mut acc = base.clone();
    for k in 2..=12_i64 {
        acc = acc.checked_mul(base).ok()?;
        if acc == *target {
            return Some(k);
        }
    }
    None
}

fn int_log_exact(value: i64, base: i64) -> Option<i64> {
    let mut acc = 1i64;
    for k in 1..=12 {
        acc = acc.checked_mul(base)?;
        if acc == value {
            return Some(k);
        }
        if acc > value {
            return None;
        }
    }
    None
}

/// Combines `log(u, b) + log(v, b)` (including `ln` and `log10`) into a single log for positive constants.
pub(crate) fn log_sum_reduction(items: &[Expr]) -> Option<Expr> {
    if items.len() < 2 {
        return None;
    }
    let mut base: Option<Expr> = None;
    let mut product = QuadSurd::from_rat(&Rat::one());
    for item in items {
        let (sign, term) = log_factor(item)?;
        let (argument, item_base) = log_arg_and_base(term)?;
        match &base {
            Some(existing) if existing != &item_base => return None,
            Some(_) => {}
            None => base = Some(item_base),
        }
        let value = constant_expr_value(argument)?;
        if value.sign_real().ok() != Some(core::cmp::Ordering::Greater) {
            return None;
        }
        let powered = if sign == 1 {
            value
        } else {
            QuadSurd::from_rat(&Rat::one()).checked_div(&value).ok()?
        };
        product = product.checked_mul(&powered).ok()?;
    }
    let base = base?;
    if base == Expr::Const(MathConst::E) {
        Some(Expr::ln(product.to_expr()))
    } else if matches!(&base, Expr::Int(v) if v.to_i64() == Some(10)) {
        Some(Expr::log10(product.to_expr()))
    } else {
        Some(Expr::log(product.to_expr(), base))
    }
}

fn log_arg_and_base(term: &Expr) -> Option<(&Expr, Expr)> {
    match term {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((&args[0], Expr::Const(MathConst::E)))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Expr::int(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        _ => None,
    }
}

fn log_factor(item: &Expr) -> Option<(i64, &Expr)> {
    if log_arg_and_base(item).is_some() {
        return Some((1, item));
    }
    let Expr::Mul(items) = item else {
        return None;
    };
    let [coefficient, term] = items.as_slice() else {
        return None;
    };
    let value = constant_expr_value(coefficient)?;
    if !value.b().is_zero() || !value.a().is_integer() {
        return None;
    }
    let sign = value.a().numer().to_i64()?;
    matches!(sign, 1 | -1).then_some((sign, term))
}

/// Normal form for `a^(log_b(c))` and affine log exponents.
///
/// `a^(log_b(c)) = c^(log_b(a))`, and a rational shift in the exponent is a
/// log of a scaled argument. This lets `verify` compare exponential equations
/// such as `2^x = 3^(x-1)` exactly.
pub(crate) fn power_normal_form(expr: &Expr) -> Option<Expr> {
    let Expr::Pow(base, exponent) = expr else {
        return None;
    };
    let base_value = positive_rational(base)?;
    let exponent = log_affine_argument(exponent)?;
    let Expr::Func(FuncKind::Log, args) = &exponent else {
        return None;
    };
    let [argument, log_base] = args.as_slice() else {
        return None;
    };
    let argument_value = positive_rational(argument)?;
    let log_base_value = positive_rational(log_base)?;
    if log_base_value.is_one() {
        return None;
    }
    let result = if base_value >= argument_value {
        Expr::pow(base.as_ref().clone(), exponent.clone())
    } else {
        Expr::pow(
            argument.clone(),
            Expr::log(base.as_ref().clone(), log_base.clone()),
        )
    };
    Some(result)
}

fn positive_rational(expr: &Expr) -> Option<Rat> {
    let value = QuadSurd::try_from_expr(expr).ok().flatten()?;
    if !value.b().is_zero() || !value.a().is_positive() {
        return None;
    }
    Some(value.a().clone())
}

fn log_affine_argument(expr: &Expr) -> Option<Expr> {
    let items = match expr {
        Expr::Add(items) => items.as_slice(),
        other => core::slice::from_ref(other),
    };
    let mut base: Option<Expr> = None;
    let mut product = Rat::one();
    let mut constant = Rat::zero();
    let mut saw_log = false;
    for item in items {
        if let Some(value) = constant_rational_of(item) {
            constant = constant.checked_add(&value).ok()?;
            continue;
        }
        let (coefficient, term) = coefficient_and_log(item)?;
        let Expr::Func(FuncKind::Log, args) = term else {
            return None;
        };
        let [argument, log_base] = args.as_slice() else {
            return None;
        };
        let argument_value = positive_rational(argument)?;
        let log_base_value = positive_rational(log_base)?;
        if log_base_value.is_one() {
            return None;
        }
        match &base {
            Some(existing) if existing != log_base => return None,
            Some(_) => {}
            None => base = Some(log_base.clone()),
        }
        product = product
            .checked_mul(&rational_power(&argument_value, &coefficient)?)
            .ok()?;
        saw_log = true;
    }
    if !saw_log || !constant.is_integer() {
        return None;
    }
    let shift = constant.numer().to_i64()?;
    let shift = i32::try_from(shift).ok()?;
    let base_expr = base?;
    let base_value = positive_rational(&base_expr)?;
    product = product
        .checked_mul(&base_value.checked_pow(shift).ok()?)
        .ok()?;
    product
        .is_positive()
        .then(|| Expr::log(rat_to_expr(&product), base_expr))
}

fn coefficient_and_log(item: &Expr) -> Option<(Rat, &Expr)> {
    if matches!(item, Expr::Func(FuncKind::Log, _)) {
        return Some((Rat::one(), item));
    }
    let Expr::Mul(items) = item else {
        return None;
    };
    let [coefficient, term] = items.as_slice() else {
        return None;
    };
    Some((constant_rational_of(coefficient)?, term))
}

fn constant_rational_of(expr: &Expr) -> Option<Rat> {
    if let Some(value) = as_rat(expr) {
        return Some(value);
    }
    let value = QuadSurd::try_from_expr(expr).ok().flatten()?;
    value.b().is_zero().then(|| value.a().clone())
}

fn rational_power(base: &Rat, exponent: &Rat) -> Option<Rat> {
    if !exponent.is_integer() {
        return None;
    }
    let power = i32::try_from(exponent.numer().to_i64()?).ok()?;
    base.checked_pow(power).ok()
}

/// Returns `k >= 2` when `base == log_base^k` for small positive integers.
pub(crate) fn exact_base_power(base: &Expr, log_base: &Expr) -> Option<i64> {
    let base_int = positive_integer_gt_one(base)?;
    let log_int = positive_integer_gt_one(log_base)?;
    let mut acc = log_int;
    for k in 2..=12 {
        acc = acc.checked_mul(log_int)?;
        if acc == base_int {
            return Some(k);
        }
        if acc > base_int {
            return None;
        }
    }
    None
}

fn positive_integer_gt_one(expr: &Expr) -> Option<i64> {
    let value = match expr {
        Expr::Int(v) => v.to_i64()?,
        _ => return None,
    };
    (value > 1).then_some(value)
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
