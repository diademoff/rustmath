//! Independent TCB verification for general same-base / quotient logarithmic
//! equation reductions and exact constant logarithmic sum sign evaluation.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, Step, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::domain_filter::rel_parts;
use super::{eval, exact_eval, rational_eval};

const MAX_LCM: i64 = 12;
const MAX_POWER: u32 = 4;

fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    match (kind, args.as_slice()) {
        (FuncKind::Ln, [arg]) => Some((arg, Expr::Const(MathConst::E))),
        (FuncKind::Log10, [arg]) => Some((arg, Expr::int(10))),
        (FuncKind::Log, [arg, base]) => Some((arg, base.clone())),
        _ => None,
    }
}

fn contains_log(expr: &Expr) -> bool {
    log_parts(expr).is_some() || expr.any_child(contains_log)
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(items) = expr {
        for item in items {
            flatten_mul(item, out);
        }
    } else {
        out.push(expr);
    }
}

fn split_quotient(expr: &Expr) -> Option<(Expr, Expr)> {
    let mut items = Vec::new();
    flatten_mul(expr, &mut items);
    if items.len() < 2 {
        return None;
    }
    let mut num = Vec::new();
    let mut den = None;
    for item in items {
        if let Expr::Pow(b, e) = item
            && matches!(e.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            && den.is_none()
            && contains_log(b)
        {
            den = Some(b.as_ref().clone());
        } else {
            num.push(item.clone());
        }
    }
    let d = den?;
    let n = match num.len() {
        0 => Expr::int(1),
        1 => num.remove(0),
        _ => Expr::mul(num),
    };
    Some((n, d))
}

fn clear_log_quotient(left: &Expr, right: &Expr) -> Option<(Expr, Expr)> {
    if let Some((num, den)) = split_quotient(left)
        && let Some(c) = exact_eval::constant_rational(right)
        && !c.is_zero()
    {
        return Some((num, Expr::mul(vec![Expr::Rat(c), den])));
    }
    if let Some((num, den)) = split_quotient(right)
        && let Some(c) = exact_eval::constant_rational(left)
        && !c.is_zero()
    {
        return Some((num, Expr::mul(vec![Expr::Rat(c), den])));
    }
    None
}

fn first_const_base(expr: &Expr) -> Option<Expr> {
    if let Some((_, base)) = log_parts(expr)
        && base.free_symbols().is_empty()
    {
        return Some(base);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(first_const_base),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => first_const_base(a).or_else(|| first_const_base(b)),
        _ => None,
    }
}

fn exact_rat_log(target: &Rat, base: &Rat) -> Option<Rat> {
    if !target.is_positive() || !base.is_positive() || base.is_one() {
        return None;
    }
    if target.is_one() {
        return Some(Rat::zero());
    }
    for den in 1i32..=6 {
        let t_pow = target.checked_pow(den).ok()?;
        for num in -12i32..=12 {
            if num == 0 {
                continue;
            }
            if base.checked_pow(num).ok()? == t_pow {
                return Rat::new(
                    crate::num::Int::from_i64(i64::from(num)),
                    crate::num::Int::from_i64(i64::from(den)),
                )
                .ok();
            }
        }
    }
    None
}

fn unwrap_root_log(coeff: Rat, arg: Expr) -> Option<(Rat, Expr)> {
    match arg {
        Expr::Func(FuncKind::Sqrt, mut args) if args.len() == 1 => {
            let half = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(2)).ok()?;
            Some((coeff.checked_mul(&half).ok()?, args.remove(0)))
        }
        Expr::Func(FuncKind::Root, mut args) if args.len() == 2 => {
            let n = exact_eval::constant_rational(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=4).contains(&n))?;
            let inv = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(n)).ok()?;
            Some((coeff.checked_mul(&inv).ok()?, args.remove(1)))
        }
        other => Some((coeff, other)),
    }
}

fn log_in_base(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    // Reciprocal change of base: `1 / log_u(B) = (1 / log_common(B)) * log_common(u)`.
    if let Expr::Pow(inner, exp) = term
        && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
        && let Some((arg, base)) = log_parts(inner)
        && arg.free_symbols().is_empty()
    {
        let coeff = if *arg == *common {
            Rat::one()
        } else {
            let a_rat = exact_eval::constant_rational(arg)?;
            let c_rat = exact_eval::constant_rational(common)?;
            let power = exact_rat_log(&a_rat, &c_rat)?;
            if power.is_zero() {
                return None;
            }
            Rat::one().checked_div(&power).ok()?
        };
        return unwrap_root_log(coeff, base);
    }
    let (arg, base) = log_parts(term)?;
    let (base_scale, base_eff) = match &base {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => (Rat::from_i64(2), args[0].clone()),
        _ => (Rat::one(), base),
    };
    let coeff = if base_eff == *common {
        base_scale
    } else {
        let b_rat = exact_eval::constant_rational(&base_eff)?;
        let c_rat = exact_eval::constant_rational(common)?;
        let power = exact_rat_log(&b_rat, &c_rat)?;
        if power.is_zero() {
            return None;
        }
        base_scale.checked_div(&power).ok()?
    };
    unwrap_root_log(coeff, arg.clone())
}

fn unwrap_const_sqrt_base(base: &Expr) -> Expr {
    if let Expr::Func(FuncKind::Sqrt, args) = base
        && args.len() == 1
    {
        return args[0].clone();
    }
    base.clone()
}

fn signed_log(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    if let Some(res) = log_in_base(term, common) {
        return Some(res);
    }
    let mut items = Vec::new();
    flatten_mul(term, &mut items);
    if items.len() < 2 {
        return None;
    }
    let (mut coeff, mut log_item) = (Rat::one(), None);
    for item in items {
        if let Some(r) = exact_eval::constant_rational(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if log_item.is_none() {
            log_item = Some(item);
        } else {
            return None;
        }
    }
    let (bc, arg) = log_in_base(log_item?, common)?;
    Some((coeff.checked_mul(&bc).ok()?, arg))
}

fn collect_side(
    expr: &Expr,
    scale: &Rat,
    common: &Expr,
    logs: &mut Vec<(Rat, Expr)>,
    const_sum: &mut Rat,
) -> Option<()> {
    match expr {
        Expr::Add(xs) => {
            for item in xs {
                collect_side(item, scale, common, logs, const_sum)?;
            }
            Some(())
        }
        _ => {
            if let Some(r) = exact_eval::constant_rational(expr) {
                *const_sum = const_sum.checked_add(&r.checked_mul(scale).ok()?).ok()?;
                return Some(());
            }
            if let Expr::Mul(factors) = expr {
                let (mut rat, mut add, mut others) = (scale.clone(), None, 0usize);
                for f in factors {
                    if let Some(r) = exact_eval::constant_rational(f) {
                        rat = rat.checked_mul(&r).ok()?;
                    } else if matches!(f, Expr::Add(_)) && add.is_none() {
                        add = Some(f);
                    } else {
                        others += 1;
                    }
                }
                if let Some(a) = add
                    && others == 0
                {
                    return collect_side(a, &rat, common, logs, const_sum);
                }
            }
            let (c, arg) = signed_log(expr, common)?;
            let scaled = c.checked_mul(scale).ok()?;
            if !scaled.is_zero() {
                logs.push((scaled, arg));
            }
            Some(())
        }
    }
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x != 0).then(|| (a / x).checked_mul(b)).flatten()
}

fn pow_simplified(arg: &Expr, power: u32) -> Expr {
    if let Expr::Func(FuncKind::Sqrt, args) = arg
        && args.len() == 1
        && power.is_multiple_of(2)
    {
        let half = power / 2;
        return if half == 1 {
            args[0].clone()
        } else {
            Expr::pow(args[0].clone(), Expr::int(i64::from(half)))
        };
    }
    if power == 1 {
        arg.clone()
    } else {
        Expr::pow(arg.clone(), Expr::int(i64::from(power)))
    }
}

fn build_product(factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(1)),
        _ => Expr::mul(factors),
    }
}

fn compute_lcm(logs: &[(Rat, Expr)], const_val: &Rat) -> Option<i64> {
    let mut lcm = 1i64;
    for (c, _) in logs {
        lcm = lcm_i64(lcm, c.denom().to_i64()?)?;
    }
    if !const_val.is_zero() {
        let next = lcm_i64(lcm, const_val.denom().to_i64()?)?;
        if next <= MAX_LCM {
            lcm = next;
        }
    }
    (1..=MAX_LCM).contains(&lcm).then_some(lcm)
}

fn eval_scaled_log_products(logs: Vec<(Rat, Expr)>, scale: &Rat) -> Option<(QuadSurd, QuadSurd)> {
    let mut pos = QuadSurd::from_rat(&Rat::one());
    let mut neg = QuadSurd::from_rat(&Rat::one());
    for (c, arg) in logs {
        let val = exact_eval::constant_expr_value(&arg)?;
        if val.sign_real().ok()? != Ordering::Greater {
            return None;
        }
        let m = c.checked_mul(scale).ok()?;
        let p = m.is_integer().then(|| m.numer().to_i64()).flatten()?;
        let mag = u32::try_from(p.unsigned_abs()).ok()?;
        if mag > 24 {
            return None;
        }
        let pw = val.checked_pow(mag).ok()?;
        if p > 0 {
            pos = pos.checked_mul(&pw).ok()?;
        } else if p < 0 {
            neg = neg.checked_mul(&pw).ok()?;
        }
    }
    Some((pos, neg))
}

/// Computes the exact real sign of a constant same-base logarithmic sum `sum c_i log_b(u_i) + k`.
pub(crate) fn exact_log_sum_sign(expr: &Expr) -> Option<Ordering> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let raw_base = first_const_base(expr)?;
    let base = unwrap_const_sqrt_base(&raw_base);
    let base_gt_one = match &base {
        Expr::Const(MathConst::E) => true,
        _ => {
            let b = exact_eval::constant_rational(&base)?;
            if !b.is_positive() || b.is_one() {
                return None;
            }
            b > Rat::one()
        }
    };
    let (mut logs, mut const_sum) = (Vec::new(), Rat::zero());
    collect_side(expr, &Rat::one(), &base, &mut logs, &mut const_sum)?;
    if logs.is_empty() {
        return Some(const_sum.cmp(&Rat::zero()));
    }
    let scale = Rat::from_i64(compute_lcm(&logs, &const_sum)?);
    let (mut pos, mut neg) = eval_scaled_log_products(logs, &scale)?;
    let k_scaled = const_sum.checked_mul(&scale).ok()?;
    if !k_scaled.is_zero() {
        let b_rat = exact_eval::constant_rational(&base)?;
        let e = i32::try_from(
            k_scaled
                .is_integer()
                .then(|| k_scaled.numer().to_i64())
                .flatten()?,
        )
        .ok()?;
        if !(-24..=24).contains(&e) {
            return None;
        }
        let b_val = QuadSurd::from_rat(&b_rat.checked_pow(e.abs()).ok()?);
        if e > 0 {
            pos = pos.checked_mul(&b_val).ok()?;
        } else {
            neg = neg.checked_mul(&b_val).ok()?;
        }
    }
    let ord = pos.cmp_real(&neg).ok()?;
    Some(if base_gt_one { ord } else { ord.reverse() })
}

/// Proves `left == right` when one side is a log quotient `A / B` and the other is rational `c`.
pub(crate) fn check_log_quotient_zero(left: &Expr, right: &Expr) -> bool {
    let Some((num, den, c)) = split_quotient(left)
        .and_then(|(n, d)| Some((n, d, exact_eval::constant_rational(right)?)))
        .or_else(|| {
            split_quotient(right)
                .and_then(|(n, d)| Some((n, d, exact_eval::constant_rational(left)?)))
        })
    else {
        return false;
    };
    let Some(den_sign) = exact_log_sum_sign(&den) else {
        return false;
    };
    if den_sign == Ordering::Equal {
        return false;
    }
    let diff = Expr::add(vec![num, Expr::mul(vec![Expr::Rat(c.neg_val()), den])]);
    exact_log_sum_sign(&diff) == Some(Ordering::Equal)
}

fn expected_exponentiated(
    logs: Vec<(Rat, Expr)>,
    const_rhs: &Rat,
    base: Expr,
) -> Option<(Expr, Expr)> {
    let scale = Rat::from_i64(compute_lcm(&logs, const_rhs)?);
    let (mut pos, mut neg) = (Vec::new(), Vec::new());
    for (c, arg) in logs {
        let m = c.checked_mul(&scale).ok()?;
        let p = m.is_integer().then(|| m.numer().to_i64()).flatten()?;
        let mag = u32::try_from(p.unsigned_abs()).ok()?;
        if mag == 0 || mag > MAX_POWER {
            return None;
        }
        if p > 0 {
            pos.push(pow_simplified(&arg, mag));
        } else {
            neg.push(pow_simplified(&arg, mag));
        }
    }
    let exp_rhs = const_rhs.checked_mul(&scale).ok()?;
    let b_pow = if exp_rhs.is_zero() {
        Expr::int(1)
    } else if exp_rhs.is_integer() {
        let e = exp_rhs.numer().to_i64()?;
        if !(-8..=8).contains(&e) {
            return None;
        }
        Expr::pow(base, Expr::int(e))
    } else {
        return None;
    };
    let mut rhs_factors = Vec::new();
    if b_pow != Expr::int(1) {
        rhs_factors.push(b_pow);
    }
    rhs_factors.extend(neg);
    Some((build_product(pos), build_product(rhs_factors)))
}

/// Independently computes `(exp_l, exp_r)` for a same-base or quotient log equation.
pub(super) fn exponentiate_same_base_tcb(orig_l: &Expr, orig_r: &Expr) -> Option<(Expr, Expr)> {
    let (lhs, rhs) =
        clear_log_quotient(orig_l, orig_r).unwrap_or_else(|| (orig_l.clone(), orig_r.clone()));
    let base = first_const_base(&lhs)
        .or_else(|| first_const_base(&rhs))
        .or_else(|| first_any_base(&lhs))
        .or_else(|| first_any_base(&rhs))?;
    let (mut logs, mut const_lhs) = (Vec::new(), Rat::zero());
    let valid_base = !base.free_symbols().is_empty() || exact_eval::valid_exp_base(&base);
    if !valid_base
        || collect_side(&lhs, &Rat::one(), &base, &mut logs, &mut const_lhs).is_none()
        || collect_side(&rhs, &Rat::from_i64(-1), &base, &mut logs, &mut const_lhs).is_none()
        || logs.is_empty()
    {
        return None;
    }
    expected_exponentiated(logs, &const_lhs.neg_val(), base)
}

/// Independently verifies a same-base or log-quotient reduction step (`LogSameBase`).
pub(crate) fn check_log_reduce_step(step: &Step) -> Option<VerifyFailure> {
    let Some((RelOp::Eq, orig_l, orig_r)) = rel_parts(&step.before) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((RelOp::Eq, after_l, after_r)) = rel_parts(&step.after) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let Some((exp_l, exp_r)) = exponentiate_same_base_tcb(orig_l, orig_r) else {
        return Some(VerifyFailure::NonZeroResidual);
    };
    let matched = rational_eval::numerators_equal((&exp_l, &exp_r), (after_l, after_r))
        || (eval::eval_diff_is_zero(&exp_l, after_l) && eval::eval_diff_is_zero(&exp_r, after_r))
        || (eval::eval_diff_is_zero(&exp_l, after_r) && eval::eval_diff_is_zero(&exp_r, after_l))
        || (super::chain_equiv::chain_equiv(&exp_l, after_l)
            && super::chain_equiv::chain_equiv(&exp_r, after_r))
        || (super::chain_equiv::chain_equiv(&exp_l, after_r)
            && super::chain_equiv::chain_equiv(&exp_r, after_l));
    (!matched).then_some(VerifyFailure::NonZeroResidual)
}

fn first_any_base(expr: &Expr) -> Option<Expr> {
    if let Some((_, base)) = log_parts(expr) {
        return Some(base);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(first_any_base),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => first_any_base(a).or_else(|| first_any_base(b)),
        _ => None,
    }
}
