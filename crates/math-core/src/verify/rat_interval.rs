//! Certified exact rational interval arithmetic for constant expressions.
//!
//! Uses only exact `Rat` bounds (`e`, `pi`, `sqrt`, `ln`/`log`, integer/real powers)
//! so every positivity/negativity/non-zero claim is sound without floating point.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::num::{Int, Rat};

use super::exact_eval;

/// Proves `expr > 0` via certified exact `Rat` interval arithmetic.
pub(crate) fn is_interval_positive(expr: &Expr) -> bool {
    expr.free_symbols().is_empty() && rat_interval(expr, 0).is_some_and(|(lo, _)| lo.is_positive())
}

/// Proves `expr < 0` via certified exact `Rat` interval arithmetic.
pub(crate) fn is_interval_negative(expr: &Expr) -> bool {
    expr.free_symbols().is_empty() && rat_interval(expr, 0).is_some_and(|(_, hi)| hi.is_negative())
}

/// Proves `expr != 0` via certified exact `Rat` interval arithmetic.
pub(crate) fn is_interval_nonzero(expr: &Expr) -> bool {
    is_interval_positive(expr) || is_interval_negative(expr)
}

/// Computes certified `[lo, hi]` with `lo <= expr <= hi`, or `None`.
pub(crate) fn rat_interval(expr: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    if depth > 32 {
        return None;
    }
    match expr {
        Expr::Int(v) => {
            let r = Rat::from_int(v.clone());
            Some((r.clone(), r))
        }
        Expr::Rat(r) => Some((r.clone(), r.clone())),
        Expr::Const(MathConst::E) => Some((
            Rat::new(Int::from_i64(2_718_281_828), Int::from_i64(1_000_000_000)).ok()?,
            Rat::new(Int::from_i64(2_718_281_829), Int::from_i64(1_000_000_000)).ok()?,
        )),
        Expr::Const(MathConst::Pi) => Some((
            Rat::new(Int::from_i64(3_141_592_653), Int::from_i64(1_000_000_000)).ok()?,
            Rat::new(Int::from_i64(3_141_592_654), Int::from_i64(1_000_000_000)).ok()?,
        )),
        Expr::Add(items) => interval_add(items, depth + 1),
        Expr::Mul(items) => interval_mul(items, depth + 1),
        Expr::Pow(base, exp) => interval_pow_expr(base, exp, depth + 1),
        Expr::Func(kind, args) => interval_func(*kind, args, depth + 1),
        _ => None,
    }
}

fn interval_add(items: &[Expr], depth: usize) -> Option<(Rat, Rat)> {
    let (mut lo, mut hi) = (Rat::zero(), Rat::zero());
    for item in items {
        let (a, b) = rat_interval(item, depth)?;
        lo = lo.checked_add(&a).ok()?;
        hi = hi.checked_add(&b).ok()?;
    }
    Some((lo, hi))
}

fn interval_mul(items: &[Expr], depth: usize) -> Option<(Rat, Rat)> {
    let (mut lo, mut hi) = (Rat::one(), Rat::one());
    for item in items {
        let (a, b) = rat_interval(item, depth)?;
        let products = [
            lo.checked_mul(&a).ok()?,
            lo.checked_mul(&b).ok()?,
            hi.checked_mul(&a).ok()?,
            hi.checked_mul(&b).ok()?,
        ];
        lo = products.iter().min()?.clone();
        hi = products.iter().max()?.clone();
    }
    Some((lo, hi))
}

fn interval_pow_expr(base: &Expr, exp: &Expr, depth: usize) -> Option<(Rat, Rat)> {
    if let Some(k) = exact_eval::constant_rational(exp)
        && let Some(n) = k.is_integer().then(|| k.numer().to_i64()).flatten()
        && n.unsigned_abs() <= 16
    {
        let (a, b) = rat_interval(base, depth)?;
        return interval_pow(&a, &b, i32::try_from(n).ok()?);
    }
    let (b_lo, b_hi) = rat_interval(base, depth)?;
    let (e_lo, e_hi) = rat_interval(exp, depth)?;
    interval_real_pow(&b_lo, &b_hi, &e_lo, &e_hi)
}

fn interval_func(kind: FuncKind, args: &[Expr], depth: usize) -> Option<(Rat, Rat)> {
    match (kind, args) {
        (FuncKind::Sqrt, [arg]) => {
            let (lo, hi) = rat_interval(arg, depth)?;
            interval_sqrt(&lo, &hi)
        }
        (FuncKind::Ln, [arg]) => {
            let (lo, hi) = rat_interval(arg, depth)?;
            interval_ln(&lo, &hi)
        }
        (FuncKind::Log10, [arg]) => {
            let (a_lo, a_hi) = rat_interval(arg, depth)?;
            let ten = Rat::from_i64(10);
            interval_log(&a_lo, &a_hi, &ten, &ten)
        }
        (FuncKind::Log, [arg, base]) => {
            let (a_lo, a_hi) = rat_interval(arg, depth)?;
            let (b_lo, b_hi) = rat_interval(base, depth)?;
            interval_log(&a_lo, &a_hi, &b_lo, &b_hi)
        }
        _ => None,
    }
}

fn interval_sqrt(lo: &Rat, hi: &Rat) -> Option<(Rat, Rat)> {
    if lo.is_negative() {
        return None;
    }
    let scale = Int::from_i64(10_000);
    let sq_scale = scale.checked_mul(&scale).ok()?;
    Some((
        sqrt_rat_bound(lo, &scale, &sq_scale, false)?,
        sqrt_rat_bound(hi, &scale, &sq_scale, true)?,
    ))
}

fn sqrt_rat_bound(r: &Rat, scale: &Int, sq_scale: &Int, round_up: bool) -> Option<Rat> {
    if r.is_zero() {
        return Some(Rat::zero());
    }
    let scaled = r.checked_mul(&Rat::from_int(sq_scale.clone())).ok()?;
    let n = scaled.numer().checked_div_euclid(&scaled.denom()).ok()?;
    let mut root = int_isqrt(&n)?;
    let exact = root.checked_mul(&root).ok()? == n && scaled.is_integer();
    if round_up && !exact {
        root = root.checked_add(&Int::one()).ok()?;
    }
    Rat::new(root, scale.clone()).ok()
}

fn int_isqrt(n: &Int) -> Option<Int> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() || n.is_one() {
        return Some(n.clone());
    }
    let bits = n.bit_len() / 2 + 1;
    let mut high = Int::one();
    let two = Int::from_i64(2);
    for _ in 0..bits {
        high = high.checked_mul(&two).ok()?;
    }
    let mut low = Int::zero();
    let one = Int::one();
    while low.checked_add(&one).ok()? < high {
        let mid = low.checked_add(&high).ok()?.checked_div_euclid(&two).ok()?;
        if mid.checked_mul(&mid).ok()? <= *n {
            low = mid;
        } else {
            high = mid;
        }
    }
    Some(low)
}

/// Certified bounds for `ln(x)` using `1 - 1/x <= ln(x) <= x - 1` for all `x > 0`.
fn interval_ln(lo: &Rat, hi: &Rat) -> Option<(Rat, Rat)> {
    if !lo.is_positive() {
        return None;
    }
    let lower = Rat::one()
        .checked_sub(&Rat::one().checked_div(lo).ok()?)
        .ok()?;
    let upper = hi.checked_sub(&Rat::one()).ok()?;
    Some((lower, upper))
}

fn interval_log(a_lo: &Rat, a_hi: &Rat, b_lo: &Rat, b_hi: &Rat) -> Option<(Rat, Rat)> {
    let (ln_a_lo, ln_a_hi) = interval_ln(a_lo, a_hi)?;
    let (ln_b_lo, ln_b_hi) = interval_ln(b_lo, b_hi)?;
    if !ln_b_lo.is_positive() && !ln_b_hi.is_negative() {
        return None;
    }
    let quotients = [
        ln_a_lo.checked_div(&ln_b_lo).ok()?,
        ln_a_lo.checked_div(&ln_b_hi).ok()?,
        ln_a_hi.checked_div(&ln_b_lo).ok()?,
        ln_a_hi.checked_div(&ln_b_hi).ok()?,
    ];
    Some((
        quotients.iter().min()?.clone(),
        quotients.iter().max()?.clone(),
    ))
}

fn interval_real_pow(b_lo: &Rat, b_hi: &Rat, e_lo: &Rat, e_hi: &Rat) -> Option<(Rat, Rat)> {
    if !b_lo.is_positive() {
        return None;
    }
    if b_lo >= &Rat::one() && !e_lo.is_negative() {
        let hi_exp = e_hi
            .numer()
            .checked_div_euclid(&e_hi.denom())
            .ok()?
            .to_i64()?
            + 1;
        if (0..=16).contains(&hi_exp) {
            return Some((
                Rat::one(),
                b_hi.checked_pow(i32::try_from(hi_exp).ok()?).ok()?,
            ));
        }
    }
    None
}

fn interval_pow(lo: &Rat, hi: &Rat, n: i32) -> Option<(Rat, Rat)> {
    if n == 0 {
        return (!lo.is_negative() || hi.is_negative()).then_some((Rat::one(), Rat::one()));
    }
    if n < 0 {
        if !lo.is_positive() && !hi.is_negative() {
            return None;
        }
        let (p_lo, p_hi) = interval_pow(lo, hi, -n)?;
        if !p_lo.is_positive() && !p_hi.is_negative() {
            return None;
        }
        return Some((
            Rat::one().checked_div(&p_hi).ok()?,
            Rat::one().checked_div(&p_lo).ok()?,
        ));
    }
    let a = lo.checked_pow(n).ok()?;
    let b = hi.checked_pow(n).ok()?;
    if n % 2 == 0 && lo.is_negative() && hi.is_positive() {
        Some((Rat::zero(), a.max(b)))
    } else if a <= b {
        Some((a, b))
    } else {
        Some((b, a))
    }
}
