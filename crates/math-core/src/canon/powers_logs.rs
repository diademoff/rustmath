//! Domain-preserving canonicalization of roots, logarithms, `abs` and `e^x`.
//!
//! Every rewrite is exact: integers and rationals only, never floating point.
//! Rewrites that could shrink the domain (for example `ln(x)` at `x <= 0`) are
//! only applied when the argument is a provable positive constant.

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, Unsupported};
use crate::num::{Int, Rat};

use super::eval::{
    as_int, as_rat, exact_log, exact_nth_root, exact_nth_root_rat, exact_power, is_positive_const,
    rat_to_expr, to_unsupported, try_sqrt,
};
use super::surd::QuadSurd;

/// Primes tried when extracting a perfect `n`-th power factor from an integer.
const ROOT_TRIAL_PRIMES: [u64; 25] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
];

/// Canonicalizes one typed function application.
///
/// Returns `Ok(None)` when no rule applies, so the caller keeps the function
/// unchanged.
pub(crate) fn canon_func(kind: FuncKind, args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    match kind {
        FuncKind::Sqrt => canon_sqrt(args),
        FuncKind::Abs => canon_abs(args),
        FuncKind::Root => canon_root(args),
        FuncKind::Ln => canon_ln(args),
        FuncKind::Log10 => canon_log10(args),
        FuncKind::Log => canon_log(args),
        FuncKind::Mixed => Ok(Expr::mixed_to_sum(args)),
        FuncKind::Percent => Ok(args
            .first()
            .map(|arg| Expr::mul(vec![arg.clone(), Expr::pow(Expr::int(100), Expr::int(-1))]))),
        _ => Ok(None),
    }
}

/// Canonicalizes `Pow(base, exponent)` for a positive-exponential base.
pub(crate) fn canon_pow(base: &Expr, exponent: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(folded) = super::normalize_m4::canon_i_power(base, exponent) {
        return Ok(Some(folded));
    }
    if !is_e(base) {
        return Ok(None);
    }
    if let Some(value) = as_int(exponent) {
        if value.is_zero() {
            return Ok(Some(Expr::int(1)));
        }
        if value.is_one() {
            return Ok(Some(base.clone()));
        }
    }
    if let Expr::Func(FuncKind::Ln, args) = exponent
        && let [arg] = args.as_slice()
        && is_positive_const(arg)
    {
        return Ok(Some(arg.clone()));
    }
    Ok(None)
}

/// True when `Pow(base, a) * Pow(base, b) -> Pow(base, a + b)` is exact.
pub(crate) fn is_combining_base(expr: &Expr) -> bool {
    is_e(expr) || as_rat(expr).is_some_and(|value| value.is_positive())
}

/// Splits a factor into a combining base and its exact rational exponent.
pub(crate) fn split_combining_power(expr: &Expr) -> Option<(Expr, Rat)> {
    if let Expr::Pow(base, exponent) = expr {
        if is_combining_base(base) {
            return as_rat(exponent).map(|value| ((**base).clone(), value));
        }
        return None;
    }
    if is_combining_base(expr) {
        Some((expr.clone(), Rat::one()))
    } else {
        None
    }
}

fn is_e(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::E))
}
fn canon_sqrt(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    match args {
        [radicand] => try_sqrt(radicand),
        _ => Ok(None),
    }
}

fn canon_root(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    let [degree, radicand] = args else {
        return Ok(None);
    };
    let Some(value) = as_int(degree) else {
        return Ok(None);
    };
    if value.is_one() {
        return Ok(Some(radicand.clone()));
    }
    let Some(integer_degree) = small_positive(value) else {
        return Ok(None);
    };
    if integer_degree >= 2
        && let Some(base) = matching_power(radicand, value)
    {
        return Ok(Some(reduce_power_root(base, integer_degree)));
    }
    if integer_degree == 2 {
        return Ok(Some(sqrt_of(radicand)?));
    }
    if integer_degree < 3 {
        return Ok(None);
    }
    match radicand {
        Expr::Int(radicand) => integer_root(radicand, integer_degree),
        Expr::Rat(radicand) => rational_root(radicand, integer_degree),
        _ => Ok(None),
    }
}

fn matching_power<'a>(radicand: &'a Expr, degree: &Int) -> Option<&'a Expr> {
    match radicand {
        Expr::Pow(base, exponent) if as_int(exponent) == Some(degree) => Some(base),
        _ => None,
    }
}

fn reduce_power_root(base: &Expr, degree: u32) -> Expr {
    if degree.is_multiple_of(2) {
        Expr::func(FuncKind::Abs, vec![base.clone()])
    } else {
        base.clone()
    }
}

fn sqrt_of(radicand: &Expr) -> Result<Expr, Unsupported> {
    match try_sqrt(radicand)? {
        Some(folded) => Ok(folded),
        None => Ok(Expr::func(FuncKind::Sqrt, vec![radicand.clone()])),
    }
}

fn integer_root(value: &Int, degree: u32) -> Result<Option<Expr>, Unsupported> {
    if value.is_zero() {
        return Ok(Some(Expr::int(0)));
    }
    if value.is_one() {
        return Ok(Some(Expr::int(1)));
    }
    if value.is_negative() {
        if degree.is_multiple_of(2) {
            return Ok(None);
        }
        let magnitude = value.abs();
        if magnitude.is_one() {
            return Ok(Some(Expr::int(-1)));
        }
        if let Some(root) = exact_nth_root(&magnitude, degree)? {
            return Ok(Some(Expr::Int(root.neg_val())));
        }
        let positive = Expr::func(
            FuncKind::Root,
            vec![degree_expr(degree), Expr::Int(magnitude)],
        );
        return Ok(Some(Expr::mul(vec![Expr::int(-1), positive])));
    }
    if let Some(root) = exact_nth_root(value, degree)? {
        return Ok(Some(Expr::Int(root)));
    }
    extract_nth_factor(value, degree)
}

fn rational_root(value: &Rat, degree: u32) -> Result<Option<Expr>, Unsupported> {
    if value.is_negative() && degree.is_multiple_of(2) {
        return Ok(None);
    }
    match exact_nth_root_rat(value, degree)? {
        Some(root) => Ok(Some(rat_to_expr(&root))),
        None => Ok(None),
    }
}

fn extract_nth_factor(value: &Int, degree: u32) -> Result<Option<Expr>, Unsupported> {
    let mut core = value.clone();
    let mut factor = Int::one();
    for prime in ROOT_TRIAL_PRIMES {
        let divisor = Int::from_u64(prime);
        let mut exponent = 0u32;
        while let Some(quotient) = core.checked_div_exact(&divisor).map_err(to_unsupported)? {
            core = quotient;
            exponent += 1;
        }
        for _ in 0..(exponent % degree) {
            core = core.checked_mul(&divisor).map_err(to_unsupported)?;
        }
        if exponent >= degree {
            let power = divisor
                .checked_pow(exponent / degree)
                .map_err(to_unsupported)?;
            factor = factor.checked_mul(&power).map_err(to_unsupported)?;
        }
    }
    if let Some(root) = exact_nth_root(&core, degree)? {
        factor = factor.checked_mul(&root).map_err(to_unsupported)?;
        return Ok(Some(Expr::Int(factor)));
    }
    if factor.is_one() {
        return Ok(None);
    }
    let radical = Expr::func(FuncKind::Root, vec![degree_expr(degree), Expr::Int(core)]);
    Ok(Some(Expr::mul(vec![Expr::Int(factor), radical])))
}

fn canon_ln(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    match args {
        [arg] => fold_ln(arg),
        _ => Ok(None),
    }
}

fn fold_ln(arg: &Expr) -> Result<Option<Expr>, Unsupported> {
    if matches!(arg, Expr::Int(value) if value.is_one()) {
        return Ok(Some(Expr::int(0)));
    }
    if is_e(arg) {
        return Ok(Some(Expr::int(1)));
    }
    if let Expr::Pow(base, exponent) = arg
        && is_e(base)
    {
        return Ok(Some((**exponent).clone()));
    }
    Ok(None)
}

fn canon_log10(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    match args {
        [arg] => fold_log10(arg),
        _ => Ok(None),
    }
}

fn fold_log10(arg: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = as_rat(arg) {
        if value.is_positive()
            && let Some(power) = exact_power(&Rat::from_i64(10), &value)?
        {
            return Ok(Some(Expr::Int(Int::from_i64(i64::from(power)))));
        }
        return Ok(None);
    }
    if let Expr::Pow(base, exponent) = arg
        && matches!(base.as_ref(), Expr::Int(value) if value.to_i64() == Some(10))
    {
        return Ok(Some((**exponent).clone()));
    }
    Ok(None)
}

fn canon_log(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    let [arg, base] = args else {
        return Ok(None);
    };
    if is_e(base) {
        return Ok(Some(fold_ln(arg)?.unwrap_or_else(|| Expr::ln(arg.clone()))));
    }
    if matches!(base, Expr::Int(value) if value.to_i64() == Some(10)) {
        return Ok(Some(
            fold_log10(arg)?.unwrap_or_else(|| Expr::log10(arg.clone())),
        ));
    }
    fold_based_log(arg, base)
}

fn extract_rat_power(expr: &Expr) -> Option<(Rat, Rat)> {
    if let Some(value) = as_rat(expr) {
        return value.is_positive().then_some((value, Rat::one()));
    }
    match expr {
        Expr::Pow(base, exponent) => {
            let b = as_rat(base).filter(Rat::is_positive)?;
            let e = as_rat(exponent)?;
            Some((b, e))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let b = as_rat(&args[0]).filter(Rat::is_positive)?;
            let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?;
            Some((b, half))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = as_int(&args[0])
                .and_then(small_positive)
                .filter(|&d| d >= 2)?;
            let b = as_rat(&args[1]).filter(Rat::is_positive)?;
            let exp = Rat::new(Int::from_i64(1), Int::from_u64(u64::from(deg))).ok()?;
            Some((b, exp))
        }
        _ => None,
    }
}

fn fold_based_log(arg: &Expr, base: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(base_value) = as_rat(base) {
        if !base_value.is_positive() || base_value.is_one() {
            return Ok(None);
        }
        if as_rat(arg).is_some_and(|value| value.is_one()) {
            return Ok(Some(Expr::int(0)));
        }
        if arg == base {
            return Ok(Some(Expr::int(1)));
        }
        if let Expr::Pow(inner, exponent) = arg
            && inner.as_ref() == base
        {
            return Ok(Some((**exponent).clone()));
        }
    }
    let Some((base_val, base_exp)) = extract_rat_power(base) else {
        return Ok(None);
    };
    if base_val.is_one() || base_exp.is_zero() {
        return Ok(None);
    }
    let Some((arg_val, arg_exp)) = extract_rat_power(arg) else {
        return Ok(None);
    };
    if arg_val.is_one() || arg_exp.is_zero() {
        return Ok(Some(Expr::int(0)));
    }
    let Some(k) = exact_log(&base_val, &arg_val)? else {
        return Ok(None);
    };
    let numer = k.checked_mul(&arg_exp).map_err(to_unsupported)?;
    let ratio = numer.checked_div(&base_exp).map_err(to_unsupported)?;
    Ok(Some(rat_to_expr(&ratio)))
}

fn canon_abs(args: &[Expr]) -> Result<Option<Expr>, Unsupported> {
    let [arg] = args else {
        return Ok(None);
    };
    if let Some(value) = QuadSurd::try_from_expr(arg)? {
        if value.sign_real()? == Ordering::Less {
            let negated = QuadSurd::from_rat(&Rat::zero()).checked_sub(&value)?;
            return Ok(Some(negated.to_expr()));
        }
        return Ok(Some(arg.clone()));
    }
    if let Expr::Pow(_, exponent) = arg
        && let Some(value) = as_int(exponent)
        && value.is_positive()
        && value
            .to_i64()
            .is_some_and(|n| n.unsigned_abs().is_multiple_of(2))
    {
        return Ok(Some(arg.clone()));
    }
    if matches!(arg, Expr::Func(FuncKind::Abs, inner) if inner.len() == 1) {
        return Ok(Some(arg.clone()));
    }
    if let Expr::Mul(factors) = arg
        && let [minus_one, rest] = factors.as_slice()
        && matches!(minus_one, Expr::Int(value) if value.to_i64() == Some(-1))
    {
        return Ok(Some(Expr::func(FuncKind::Abs, vec![rest.clone()])));
    }
    Ok(None)
}

fn small_positive(value: &Int) -> Option<u32> {
    value
        .to_i64()
        .filter(|number| *number >= 0)
        .and_then(|number| u32::try_from(number).ok())
}

fn degree_expr(degree: u32) -> Expr {
    Expr::Int(Int::from_u64(u64::from(degree)))
}
