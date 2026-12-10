//! Exact constant power, root, absolute-value and logarithm simplification.
//!
//! Uses only exact rational and prime-factor polynomial arithmetic (no floats)
//! so every rewrite is algebraically exact and independently verified.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep, expression_step};
use super::poly_extract::rat_expr;

/// Applies one textbook power/root/zero-exp/abs simplification to a constant node.
pub(crate) fn one_const_power_abs_step(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exp) => reduce_const_pow(base, exp),
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => reduce_const_abs(&args[0]),
        _ => None,
    }
}

/// Simplifies all constant rational roots, `(u^n)^(1/n)`, `u^0`, and `|const|` subterms.
pub(crate) fn powers_roots_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let mid_raw = rewrite_powers_roots(current, 0, false);
    let rewritten = rewrite_powers_roots(current, 0, true);
    if rewritten == *current {
        return Ok(None);
    }
    let after = canon(&rewritten)?;
    if mid_raw != *current && mid_raw != rewritten {
        let mid = canon(&mid_raw)?;
        if mid != *current
            && mid != after
            && !crate::verify::is_no_op(current, &mid)
            && !crate::verify::is_no_op(&mid, &after)
            && let Some(mut first) = expression_step(current, mid.clone())?
            && let Some(second) = expression_step(&mid, after.clone())?
        {
            first.extra_steps.push((
                None,
                KernelStep {
                    after: second.step.after,
                    obligation: second.step.obligation,
                    args: second.step.args,
                    kind: second.step.kind,
                    rule: None,
                    detail: None,
                    substeps: Vec::new(),
                },
            ));
            return Ok(Some(first));
        }
    }
    expression_step(current, after)
}

/// Simplifies constant logarithm clusters via exact prime-factor log reduction.
pub(crate) fn log_rules_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !current.free_symbols().is_empty() || !has_log(current) {
        return Ok(None);
    }
    let simplified = simplify_const_log_expr(current)?;
    if let Some(next) = simplified {
        let after = canon(&next)?;
        if let Some(outcome) = expression_step(current, after)? {
            return Ok(Some(outcome));
        }
    }
    Ok(None)
}

fn has_log(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _)
    ) || expr.any_child(has_log)
}

fn rewrite_powers_roots(expr: &Expr, depth: usize, eval_abs: bool) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let step_fn = |node: &Expr| -> Option<Expr> {
        if eval_abs {
            one_const_power_abs_step(node)
        } else if let Expr::Pow(base, exp) = node {
            reduce_const_pow(base, exp)
        } else {
            None
        }
    };
    if let Some(reduced) = step_fn(expr) {
        return rewrite_powers_roots(&reduced, depth + 1, eval_abs);
    }
    let next = depth + 1;
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| rewrite_powers_roots(i, next, eval_abs))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| rewrite_powers_roots(i, next, eval_abs))
                .collect(),
        ),
        Expr::Pow(base, exp) => {
            let b = rewrite_powers_roots(base, next, eval_abs);
            let e = rewrite_powers_roots(exp, next, eval_abs);
            let candidate = Expr::pow(b, e);
            step_fn(&candidate).unwrap_or(candidate)
        }
        Expr::Func(kind, args) => {
            let new_args: Vec<_> = args
                .iter()
                .map(|a| rewrite_powers_roots(a, next, eval_abs))
                .collect();
            let candidate = Expr::func(*kind, new_args);
            step_fn(&candidate).unwrap_or(candidate)
        }
        other => other.clone(),
    }
}

fn reduce_const_pow(base: &Expr, exp: &Expr) -> Option<Expr> {
    let exp_rat = const_rat(exp)?;
    if exp_rat.is_zero() {
        return is_const_nonzero(base).then(|| Expr::int(1));
    }
    if exp_rat.numer().is_one()
        && let Some(deg) = exp_rat.denom().to_i64().filter(|&d| d >= 2)
        && let Expr::Pow(inner, inner_exp) = base
        && as_i64(inner_exp) == Some(deg)
        && !contains_imaginary(inner)
    {
        return Some(if deg % 2 == 0 {
            Expr::func(FuncKind::Abs, vec![inner.as_ref().clone()])
        } else {
            inner.as_ref().clone()
        });
    }
    if exp_rat.is_integer() {
        return None;
    }
    let deg = u32::try_from(exp_rat.denom().to_i64()?).ok()?;
    if deg < 2 {
        return None;
    }
    let base_rat = const_rat(base)?;
    let root = exact_rat_root(&base_rat, deg)?;
    let power = i32::try_from(exp_rat.numer().to_i64()?).ok()?;
    if root.is_zero() && power <= 0 {
        return None;
    }
    let powered = root.checked_pow(power).ok()?;
    Some(rat_expr(&powered))
}

fn reduce_const_abs(arg: &Expr) -> Option<Expr> {
    if !arg.free_symbols().is_empty() {
        return None;
    }
    let (lo, hi) = pi_e_interval(arg, 0)?;
    if !lo.is_negative() {
        return Some(arg.clone());
    }
    if !hi.is_positive() {
        let neg = Expr::mul(vec![Expr::int(-1), arg.clone()]);
        return Some(crate::canon::canon_expand(&neg).unwrap_or(neg));
    }
    None
}

fn is_const_nonzero(expr: &Expr) -> bool {
    if !expr.free_symbols().is_empty() {
        return false;
    }
    pi_e_interval(expr, 0).is_some_and(|(lo, hi)| lo.is_positive() || hi.is_negative())
}

fn pi_e_interval(expr: &Expr, depth: usize) -> Option<(Rat, Rat)> {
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
        Expr::Add(items) => {
            let (mut lo, mut hi) = (Rat::zero(), Rat::zero());
            for item in items {
                let (a, b) = pi_e_interval(item, depth + 1)?;
                lo = lo.checked_add(&a).ok()?;
                hi = hi.checked_add(&b).ok()?;
            }
            Some((lo, hi))
        }
        Expr::Mul(items) => {
            let (mut lo, mut hi) = (Rat::one(), Rat::one());
            for item in items {
                let (a, b) = pi_e_interval(item, depth + 1)?;
                let prods = [
                    lo.checked_mul(&a).ok()?,
                    lo.checked_mul(&b).ok()?,
                    hi.checked_mul(&a).ok()?,
                    hi.checked_mul(&b).ok()?,
                ];
                lo = prods.iter().min()?.clone();
                hi = prods.iter().max()?.clone();
            }
            Some((lo, hi))
        }
        _ => None,
    }
}

fn exact_rat_root(value: &Rat, degree: u32) -> Option<Rat> {
    let neg = value.is_negative();
    if neg && degree.is_multiple_of(2) {
        return None;
    }
    let num = exact_int_root(&value.numer().abs(), degree)?;
    let den = exact_int_root(&value.denom(), degree)?;
    let root = Rat::new(num, den).ok()?;
    Some(if neg { root.neg_val() } else { root })
}

fn exact_int_root(value: &Int, degree: u32) -> Option<Int> {
    if value.is_zero() || value.is_one() {
        return Some(value.clone());
    }
    let bits = value.bit_len() / u64::from(degree) + 1;
    let two = Int::from_i64(2);
    let mut high = Int::one();
    for _ in 0..bits {
        high = high.checked_mul(&two).ok()?;
    }
    let mut low = Int::zero();
    let one = Int::one();
    while low.checked_add(&one).ok()? < high {
        let mid = low.checked_add(&high).ok()?.checked_div_euclid(&two).ok()?;
        if mid.checked_pow(degree).ok()? <= *value {
            low = mid;
        } else {
            high = mid;
        }
    }
    (low.checked_pow(degree).ok()? == *value).then_some(low)
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    const_rat_depth(expr, 0)
}

fn const_rat_depth(expr: &Expr, depth: usize) -> Option<Rat> {
    if depth > 16 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |acc, item| {
            acc.checked_mul(&const_rat_depth(item, next)?).ok()
        }),
        Expr::Add(items) => items.iter().try_fold(Rat::zero(), |acc, item| {
            acc.checked_add(&const_rat_depth(item, next)?).ok()
        }),
        Expr::Pow(base, exp) => {
            let b = const_rat_depth(base, next)?;
            let e = const_rat_depth(exp, next)?;
            let n = e.is_integer().then(|| e.numer().to_i64()).flatten()?;
            let n = i32::try_from(n).ok()?;
            if b.is_zero() && n <= 0 {
                return None;
            }
            b.checked_pow(n).ok()
        }
        _ => None,
    }
}

fn as_i64(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(v) => v.to_i64(),
        _ => None,
    }
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}

// --- Exact prime-factor constant logarithm simplification ------------------

fn simplify_const_log_expr(expr: &Expr) -> Result<Option<Expr>, Unsupported> {
    if let Some(val) = eval_prime_log_rational(expr) {
        return Ok(Some(rat_expr(&val)));
    }
    let Expr::Add(items) = expr else {
        return Ok(None);
    };
    let (mut log_items, mut other_items) = (Vec::new(), Vec::new());
    for item in items {
        if has_log(item) {
            log_items.push(item.clone());
        } else {
            other_items.push(item.clone());
        }
    }
    if log_items.is_empty() {
        return Ok(None);
    }
    let log_sum = if log_items.len() == 1 {
        log_items.remove(0)
    } else {
        Expr::add(log_items)
    };
    let Some(val) = eval_prime_log_rational(&log_sum) else {
        return Ok(None);
    };
    other_items.push(rat_expr(&val));
    Ok(Some(if other_items.len() == 1 {
        other_items.remove(0)
    } else {
        Expr::add(other_items)
    }))
}

pub(crate) fn eval_prime_log_rational(expr: &Expr) -> Option<Rat> {
    let (num, den) = log_frac(expr, 0)?;
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some(Rat::zero());
    }
    let (first_mon, num_coeff) = num.terms().iter().next()?;
    let den_coeff = den.terms().get(first_mon)?;
    let ratio = num_coeff.checked_div(den_coeff).ok()?;
    let scaled_den = den.checked_mul(&MultiPoly::constant(ratio.clone())).ok()?;
    (scaled_den == num).then_some(ratio)
}

fn log_frac(expr: &Expr, depth: usize) -> Option<(MultiPoly, MultiPoly)> {
    if depth > 32 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(v) => Some((
            MultiPoly::constant(Rat::from_int(v.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(r) => Some((MultiPoly::constant(r.clone()), MultiPoly::one())),
        Expr::Add(items) => log_frac_add(items, next),
        Expr::Mul(items) => log_frac_mul(items, next),
        Expr::Pow(base, exp) => {
            let n = as_i64(exp)?;
            if n.unsigned_abs() > 8 {
                return None;
            }
            let (num, den) = log_frac(base, next)?;
            let p = u32::try_from(n.unsigned_abs()).ok()?;
            if n >= 0 {
                Some((num.checked_pow(p).ok()?, den.checked_pow(p).ok()?))
            } else {
                Some((den.checked_pow(p).ok()?, num.checked_pow(p).ok()?))
            }
        }
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            Some((prime_ln_mpoly(&args[0])?, MultiPoly::one()))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            let num = prime_ln_mpoly(&args[0])?;
            let den = prime_ln_mpoly(&Expr::int(10))?;
            (!den.is_zero()).then_some((num, den))
        }
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            let num = prime_ln_mpoly(&args[0])?;
            let den = prime_ln_mpoly(&args[1])?;
            (!den.is_zero()).then_some((num, den))
        }
        _ => None,
    }
}

fn log_frac_add(items: &[Expr], depth: usize) -> Option<(MultiPoly, MultiPoly)> {
    let (mut num, mut den) = (MultiPoly::zero(), MultiPoly::one());
    for item in items {
        let (n, d) = log_frac(item, depth)?;
        num = num
            .checked_mul(&d)
            .ok()?
            .checked_add(&n.checked_mul(&den).ok()?)
            .ok()?;
        den = den.checked_mul(&d).ok()?;
        if num.terms().len() > 256 || den.terms().len() > 256 {
            return None;
        }
    }
    Some((num, den))
}

fn log_frac_mul(items: &[Expr], depth: usize) -> Option<(MultiPoly, MultiPoly)> {
    let (mut num, mut den) = (MultiPoly::one(), MultiPoly::one());
    for item in items {
        let (n, d) = log_frac(item, depth)?;
        num = num.checked_mul(&n).ok()?;
        den = den.checked_mul(&d).ok()?;
        if num.terms().len() > 256 || den.terms().len() > 256 {
            return None;
        }
    }
    Some((num, den))
}

fn prime_ln_mpoly(expr: &Expr) -> Option<MultiPoly> {
    let (base_rat, exp_rat) = exact_pos_rat_power(expr)?;
    let mut factors = BTreeMap::new();
    factor_prime(base_rat.numer().to_i64()?, 1, &mut factors)?;
    factor_prime(base_rat.denom().to_i64()?, -1, &mut factors)?;
    let mut total = MultiPoly::zero();
    for (prime, power) in factors {
        if power == 0 {
            continue;
        }
        let coeff = Rat::from_i64(power).checked_mul(&exp_rat).ok()?;
        let var = MultiPoly::var(SymbolId::new(format!("\u{1}lnp\u{1}{prime}")));
        let term = var.checked_mul(&MultiPoly::constant(coeff)).ok()?;
        total = total.checked_add(&term).ok()?;
    }
    Some(total)
}

fn exact_pos_rat_power(expr: &Expr) -> Option<(Rat, Rat)> {
    if let Some(val) = const_rat(expr) {
        return val.is_positive().then_some((val, Rat::one()));
    }
    match expr {
        Expr::Pow(base, exp) => {
            let b = const_rat(base).filter(Rat::is_positive)?;
            let e = const_rat(exp)?;
            Some((b, e))
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let b = const_rat(&args[0]).filter(Rat::is_positive)?;
            Some((b, Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = as_i64(&args[0]).filter(|&d| d >= 2)?;
            let b = const_rat(&args[1]).filter(Rat::is_positive)?;
            Some((b, Rat::new(Int::from_i64(1), Int::from_i64(deg)).ok()?))
        }
        _ => None,
    }
}

fn factor_prime(mut n: i64, sign: i64, out: &mut BTreeMap<i64, i64>) -> Option<()> {
    if n <= 0 || n > 1_000_000_000 {
        return None;
    }
    let mut p = 2i64;
    while p.saturating_mul(p) <= n {
        while n % p == 0 {
            *out.entry(p).or_insert(0) += sign;
            n /= p;
        }
        p = if p == 2 { 3 } else { p + 2 };
    }
    if n > 1 {
        *out.entry(n).or_insert(0) += sign;
    }
    Some(())
}
