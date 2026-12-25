//! Parsing and algebraic reduction of same-base and quotient logarithmic equations
//! into exponentiated algebraic/radical/rational equations on the log domain.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;

use super::log_eq_ext::{flatten_add, normalized_log_parts};
use super::poly_extract::rat_expr;
use super::transcendental_eq::{const_rational, is_valid_base, log_target};

const MAX_LCM: i64 = 6;
const MAX_POWER: u32 = 4;

fn eval_const_rat(expr: &Expr) -> Option<Rat> {
    if let Some(r) = const_rational(expr) {
        return Some(r);
    }
    match expr {
        Expr::Pow(b, e) => {
            let Expr::Int(k) = e.as_ref() else {
                return None;
            };
            let exp = i32::try_from(k.to_i64()?).ok()?;
            if !(-8..=8).contains(&exp) {
                return None;
            }
            eval_const_rat(b)?.checked_pow(exp).ok()
        }
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(Rat::one(), |a, x| a.checked_mul(&eval_const_rat(x)?).ok()),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(Rat::zero(), |a, x| a.checked_add(&eval_const_rat(x)?).ok()),
        _ => None,
    }
}

pub(super) fn contains_log(expr: &Expr) -> bool {
    normalized_log_parts(expr).is_some() || expr.any_child(contains_log)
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

fn clear_log_quotient(left: &Expr, right: &Expr) -> Option<(Expr, Expr, Expr)> {
    if let Some((num, den)) = split_quotient(left)
        && let Some(c) = eval_const_rat(right)
        && !c.is_zero()
    {
        return Some((num, Expr::mul(vec![rat_expr(&c), den.clone()]), den));
    }
    if let Some((num, den)) = split_quotient(right)
        && let Some(c) = eval_const_rat(left)
        && !c.is_zero()
    {
        return Some((num, Expr::mul(vec![rat_expr(&c), den.clone()]), den));
    }
    None
}

fn first_const_log_base(expr: &Expr) -> Option<Expr> {
    if let Some((_, base)) = normalized_log_parts(expr)
        && base.free_symbols().is_empty()
        && is_valid_base(&base)
    {
        return Some(base);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(first_const_log_base)
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            first_const_log_base(a).or_else(|| first_const_log_base(b))
        }
        _ => None,
    }
}

fn unwrap_root_log(coeff: Rat, arg: Expr) -> Option<(Rat, Expr)> {
    match arg {
        Expr::Func(FuncKind::Sqrt, mut args) if args.len() == 1 => {
            let half = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(2)).ok()?;
            Some((coeff.checked_mul(&half).ok()?, args.remove(0)))
        }
        Expr::Func(FuncKind::Root, mut args) if args.len() == 2 => {
            let n = eval_const_rat(&args[0])
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                .filter(|&n| (2..=4).contains(&n))?;
            let inv = Rat::new(crate::num::Int::from_i64(1), crate::num::Int::from_i64(n)).ok()?;
            Some((coeff.checked_mul(&inv).ok()?, args.remove(1)))
        }
        other => Some((coeff, other)),
    }
}

fn log_depth(expr: &Expr) -> usize {
    let inner = match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().map(log_depth).max().unwrap_or(0)
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => log_depth(a).max(log_depth(b)),
        _ => 0,
    };
    inner + usize::from(normalized_log_parts(expr).is_some())
}

fn first_any_log_base(expr: &Expr) -> Option<Expr> {
    if let Some((_, base)) = normalized_log_parts(expr) {
        return Some(base);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(first_any_log_base),
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            first_any_log_base(a).or_else(|| first_any_log_base(b))
        }
        _ => None,
    }
}

fn log_term_in_base(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    // Reciprocal change of base: `1 / log_u(B) = (1 / log_common(B)) * log_common(u)`.
    if let Expr::Pow(inner, exp) = term
        && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
        && let Some((arg, base)) = normalized_log_parts(inner)
        && arg.free_symbols().is_empty()
    {
        let coeff = if *arg == *common {
            Rat::one()
        } else {
            let target = log_target(arg, common);
            let power = canon(&target)
                .ok()
                .and_then(|r| eval_const_rat(&r))
                .or_else(|| super::powers_logs_eval::eval_prime_log_rational(&target))?;
            if power.is_zero() {
                return None;
            }
            Rat::one().checked_div(&power).ok()?
        };
        return unwrap_root_log(coeff, base);
    }
    let (arg, base) = normalized_log_parts(term)?;
    let coeff = if base == *common {
        Rat::one()
    } else {
        let target = log_target(&base, common);
        let power = canon(&target)
            .ok()
            .and_then(|r| eval_const_rat(&r))
            .or_else(|| super::powers_logs_eval::eval_prime_log_rational(&target))?;
        if power.is_zero() {
            return None;
        }
        Rat::one().checked_div(&power).ok()?
    };
    unwrap_root_log(coeff, arg.clone())
}

fn parse_signed_log(term: &Expr, common: &Expr) -> Option<(Rat, Expr)> {
    if let Some(res) = log_term_in_base(term, common) {
        return Some(res);
    }
    let mut items = Vec::new();
    flatten_mul(term, &mut items);
    if items.len() < 2 {
        return None;
    }
    let mut coeff = Rat::one();
    let mut log_item = None;
    for item in items {
        if let Some(r) = eval_const_rat(item) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if log_item.is_none() {
            log_item = Some(item);
        } else {
            return None;
        }
    }
    let (bc, arg) = log_term_in_base(log_item?, common)?;
    Some((coeff.checked_mul(&bc).ok()?, arg))
}

fn collect_side(
    expr: &Expr,
    scale: &Rat,
    common: &Expr,
    logs: &mut Vec<(Rat, Expr)>,
    const_sum: &mut Rat,
) -> Option<()> {
    let mut items = Vec::new();
    flatten_add(expr, &mut items);
    for item in items {
        if let Some(r) = eval_const_rat(item) {
            *const_sum = const_sum.checked_add(&r.checked_mul(scale).ok()?).ok()?;
            continue;
        }
        if let Expr::Mul(factors) = item {
            let (mut rat, mut add, mut others) = (scale.clone(), None, 0usize);
            for f in factors {
                if let Some(r) = eval_const_rat(f) {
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
                collect_side(a, &rat, common, logs, const_sum)?;
                continue;
            }
        }
        let (c, arg) = parse_signed_log(item, common)?;
        let scaled = c.checked_mul(scale).ok()?;
        if !scaled.is_zero() {
            logs.push((scaled, arg));
        }
    }
    Some(())
}

fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let (mut x, mut y) = (a.abs(), b.abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (x != 0).then(|| (a / x).checked_mul(b)).flatten()
}

fn compute_lcm(logs: &[(Rat, Expr)], const_rhs: &Rat) -> Option<i64> {
    let mut lcm = 1i64;
    for (c, _) in logs {
        lcm = lcm_i64(lcm, c.denom().to_i64()?)?;
    }
    if !const_rhs.is_zero() {
        let next = lcm_i64(lcm, const_rhs.denom().to_i64()?)?;
        if next <= MAX_LCM {
            lcm = next;
        }
    }
    (1..=MAX_LCM).contains(&lcm).then_some(lcm)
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

fn collect_all_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    for g in super::log_eq::powers_logs_guards(expr, expr, var) {
        if !out.contains(&g) {
            out.push(g);
        }
    }
    collect_neg_pow_guards(expr, var, out);
}

fn collect_neg_pow_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            if eval_const_rat(e).is_some_and(|r| r.is_negative()) && b.free_symbols().contains(var)
            {
                let g = Constraint::non_zero(b.as_ref().clone());
                if !out.contains(&g) {
                    out.push(g);
                }
            }
            collect_neg_pow_guards(b, var, out);
            collect_neg_pow_guards(e, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            for x in xs {
                collect_neg_pow_guards(x, var, out);
            }
        }
        Expr::Rel(_, a, b) => {
            collect_neg_pow_guards(a, var, out);
            collect_neg_pow_guards(b, var, out);
        }
        _ => {}
    }
}

fn exponentiate_logs(
    logs: Vec<(Rat, Expr)>,
    const_rhs: &Rat,
    base: Expr,
    orig_depth: usize,
) -> Option<Expr> {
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
        canon(&Expr::pow(base, Expr::int(e))).ok()?
    } else {
        return None;
    };
    let mut rhs_factors = Vec::new();
    if b_pow != Expr::int(1) {
        rhs_factors.push(b_pow);
    }
    rhs_factors.extend(neg);
    let reduced = Expr::rel(RelOp::Eq, build_product(pos), build_product(rhs_factors));
    (log_depth(&reduced) < orig_depth).then_some(reduced)
}

/// Reduces a same-base or quotient log equation to an exponentiated equation + guards.
pub(super) fn reduce_log_equation(input: &Expr, var: &SymbolId) -> Option<(Expr, Vec<Constraint>)> {
    let Expr::Rel(RelOp::Eq, orig_l, orig_r) = input else {
        return None;
    };
    let mut guards = Vec::new();
    collect_all_guards(input, var, &mut guards);
    let (lhs, rhs) = match clear_log_quotient(orig_l, orig_r) {
        Some((n, d_rhs, den)) => {
            let g = Constraint::non_zero(den);
            if !guards.contains(&g) {
                guards.push(g);
            }
            (n, d_rhs)
        }
        None => (orig_l.as_ref().clone(), orig_r.as_ref().clone()),
    };
    let base = first_const_log_base(&lhs)
        .or_else(|| first_const_log_base(&rhs))
        .or_else(|| first_any_log_base(&lhs))
        .or_else(|| first_any_log_base(&rhs))?;
    let (mut logs, mut const_lhs) = (Vec::new(), Rat::zero());
    if collect_side(&lhs, &Rat::one(), &base, &mut logs, &mut const_lhs).is_some()
        && collect_side(&rhs, &Rat::from_i64(-1), &base, &mut logs, &mut const_lhs).is_some()
        && !logs.is_empty()
    {
        let has_var = base.free_symbols().contains(var)
            || logs.iter().any(|(_, a)| a.free_symbols().contains(var));
        if has_var
            && let Some(reduced) =
                exponentiate_logs(logs, &const_lhs.neg_val(), base, log_depth(input))
        {
            return Some((reduced, guards));
        }
    }
    let reduced = super::log_eq_reduce_alg::reduce_alg_log_equation(&lhs, &rhs, var)?;
    Some((reduced, guards))
}
