//! TCB base/power parsing and constant exp-log evaluation helpers for `exp_log_ext_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, eval_const_exp_surd, vec_ratio,
};
use super::super::log_eq_reduce_ext::{gcd_i64, lcm_i64};
use super::super::{domain_check, eval, exact_eval, rational_eval};

pub(crate) fn log_parts(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((&a[0], a[1].clone())),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((&a[0], Expr::int(10))),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => Some((&a[0], Expr::Const(MathConst::E))),
        _ => None,
    }
}

pub(crate) fn reduced_ratio_pair(r1: &Rat, r2: &Rat, max_p: i64) -> Option<(i64, i64)> {
    let scale = Rat::from_i64(lcm_i64(r1.denom().to_i64()?, r2.denom().to_i64()?)?);
    let (m1, m2) = (
        r1.checked_mul(&scale).ok()?.numer().to_i64()?,
        r2.checked_mul(&scale).ok()?.numer().to_i64()?,
    );
    let g = gcd_i64(m1, m2).max(1);
    let (mut p1, mut p2) = (m1 / g, m2 / g);
    if p1 < 0 {
        (p1, p2) = (-p1, -p2);
    }
    ((1..=max_p).contains(&p1) && p2 != 0 && p2.abs() <= max_p).then_some((p1, p2))
}

pub(crate) fn pow_int(e: &Expr, p: i64) -> Expr {
    if p == 1 {
        e.clone()
    } else {
        Expr::pow(e.clone(), Expr::int(p))
    }
}

pub(crate) fn split_eq_pair(l: &Expr, r: &Expr) -> (Expr, Expr) {
    match (l, r) {
        (Expr::Add(xs), Expr::Int(v)) | (Expr::Int(v), Expr::Add(xs))
            if v.is_zero() && xs.len() == 2 =>
        {
            (xs[0].clone(), Expr::mul(vec![Expr::int(-1), xs[1].clone()]))
        }
        _ => (l.clone(), r.clone()),
    }
}

pub(crate) fn strip_var_power(expr: &Expr) -> (Expr, i64) {
    let (inner, r) = strip_var_power_rat(expr);
    if let Some(k) = r
        .is_integer()
        .then(|| r.numer().to_i64())
        .flatten()
        .filter(|&k| (1..=4).contains(&k))
    {
        return (inner, k);
    }
    (expr.clone(), 1)
}

pub(crate) fn strip_var_power_rat(expr: &Expr) -> (Expr, Rat) {
    strip_power_rec(expr, false, 0)
}

pub(crate) fn strip_pos_root(expr: &Expr) -> (Expr, Rat) {
    strip_power_rec(expr, true, 0)
}

fn strip_power_rec(expr: &Expr, roots_only: bool, depth: usize) -> (Expr, Rat) {
    if depth >= 4 {
        return (expr.clone(), Rat::one());
    }
    let step = match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Rat::new(Int::one(), Int::from_i64(2))
            .ok()
            .map(|r| (&a[0], r)),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => eval_const_exp_rat(&a[0], 0)
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .filter(|&n| (2..=6).contains(&n))
            .and_then(|n| Rat::new(Int::one(), Int::from_i64(n)).ok())
            .map(|r| (&a[1], r)),
        Expr::Pow(b, e) => eval_const_exp_rat(e, 0)
            .filter(|r| {
                let d_ok = r.denom().to_i64().is_some_and(|d| (1..=6).contains(&d));
                if roots_only {
                    r.is_positive() && !r.is_integer() && r.numer().to_i64() == Some(1) && d_ok
                } else {
                    !r.is_zero()
                        && d_ok
                        && r.numer()
                            .abs()
                            .to_i64()
                            .is_some_and(|n| (1..=6).contains(&n))
                }
            })
            .map(|r| (b.as_ref(), r)),
        _ => None,
    };
    if let Some((child, exp)) = step {
        let (inner, p) = strip_power_rec(child, roots_only, depth + 1);
        if let Ok(prod) = p.checked_mul(&exp) {
            return (inner, prod);
        }
    }
    (expr.clone(), Rat::one())
}

pub(crate) fn flatten_exp_terms(
    expr: &Expr,
    scale: &Rat,
    out: &mut Vec<(Rat, Expr)>,
) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs.iter().try_for_each(|x| flatten_exp_terms(x, scale, out)),
        Expr::Mul(xs) => {
            let (mut coeff, mut add_node, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(r) = eval_const_exp_rat(x, 0) {
                    coeff = coeff.checked_mul(&r).ok()?;
                } else if matches!(x, Expr::Add(_)) && add_node.is_none() {
                    add_node = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(a) = add_node
                && rest.is_empty()
            {
                return flatten_exp_terms(a, &coeff, out);
            }
            if rest.len() == 1 && matches!(rest[0], Expr::Mul(_)) {
                return flatten_exp_terms(&rest[0], &coeff, out);
            }
            let item = match rest.len() {
                0 => Expr::int(1),
                1 => rest.remove(0),
                _ => Expr::mul(rest),
            };
            out.push((coeff, item));
            Some(())
        }
        _ => {
            if let Some(r) = eval_const_exp_rat(expr, 0) {
                out.push((scale.checked_mul(&r).ok()?, Expr::int(1)));
            } else {
                out.push((scale.clone(), expr.clone()));
            }
            Some(())
        }
    }
}

fn has_nonzero_minus_one(domain: &Domain, base: &Expr) -> bool {
    let m1 = Expr::add(vec![base.clone(), Expr::int(-1)]);
    super::super::domain_check_imply::covers_set(domain, &BTreeSet::from([Constraint::NonZero(m1)]))
        .is_ok()
}

pub(crate) fn base_log_ratio_domain(outer: &Expr, log_base: &Expr, domain: &Domain) -> Option<Rat> {
    if outer.free_symbols().is_empty() && log_base.free_symbols().is_empty() {
        if matches!(outer, Expr::Const(MathConst::E))
            && matches!(log_base, Expr::Const(MathConst::E))
        {
            return Some(Rat::one());
        }
        let (ob, lb) = (const_base_primes(outer)?, const_base_primes(log_base)?);
        let ratio = (!ob.is_empty() && !lb.is_empty()).then(|| vec_ratio(&ob, &lb))??;
        return (!ratio.is_zero()).then_some(ratio);
    }
    let (v1, ratio) = if eval::eval_diff_is_zero(outer, log_base) {
        (outer.clone(), Rat::one())
    } else {
        let ((a, p1), (b, p2)) = (strip_var_power_rat(outer), strip_var_power_rat(log_base));
        if !eval::eval_diff_is_zero(&a, &b) {
            return None;
        }
        (a, p1.checked_div(&p2).ok()?)
    };
    let root_equiv = eval::eval_diff_is_zero(&strip_pos_root(log_base).0, &v1);
    let pos_ok = domain_check::require_positive(domain, &v1).is_ok()
        || (root_equiv && domain_check::require_positive(domain, log_base).is_ok());
    let nz_ok = has_nonzero_minus_one(domain, &v1)
        || (root_equiv && has_nonzero_minus_one(domain, log_base));
    (pos_ok && nz_ok).then_some(ratio)
}

fn defined_const_exp_log(expr: &Expr, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    if eval_const_exp_log(expr, depth + 1).is_some() {
        return true;
    }
    if let Some((arg, base)) = log_parts(expr) {
        return eval_const_exp_log(arg, depth + 1)
            .zip(eval_const_exp_log(&base, depth + 1))
            .is_some_and(|(av, bv)| {
                av.sign_real().ok() == Some(Ordering::Greater)
                    && bv.sign_real().ok() == Some(Ordering::Greater)
                    && bv != eval::one_surd()
            });
    }
    matches!(expr, Expr::Add(xs) | Expr::Mul(xs) if xs.iter().all(|x| defined_const_exp_log(x, depth + 1)))
}

fn eval_const_log_node(expr: &Expr, arg: &Expr, base: &Expr, depth: usize) -> Option<QuadSurd> {
    if let Some(v) = eval_const_exp_surd(expr, depth) {
        return Some(v);
    }
    let (av, bv) = (
        eval_const_exp_log(arg, depth + 1)?,
        eval_const_exp_log(base, depth + 1)?,
    );
    if av.sign_real().ok() != Some(Ordering::Greater)
        || bv.sign_real().ok() != Some(Ordering::Greater)
        || bv == eval::one_surd()
    {
        return None;
    }
    exact_eval::log_value(&av, &bv)
        .or_else(|| surd_log_ratio(&av, &bv).map(|r| QuadSurd::from_rat(&r)))
}

pub(crate) fn eval_const_exp_log(expr: &Expr, depth: usize) -> Option<QuadSurd> {
    if depth > 24 {
        return None;
    }
    if let Some(v) = exact_eval::constant_expr_value(expr) {
        return Some(v);
    }
    if let Some((arg, base)) = log_parts(expr) {
        return eval_const_log_node(expr, arg, &base, depth);
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            rational_eval::sqrt_value(&eval_const_exp_log(&a[0], depth + 1)?)
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let n = eval_const_exp_rat(&a[0], 0)
                .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())?;
            rational_eval::nth_root_value(
                &eval_const_exp_log(&a[1], depth + 1)?,
                u32::try_from(n).ok().filter(|&k| (2..=12).contains(&k))?,
            )
        }
        Expr::Add(xs) => xs
            .iter()
            .try_fold(QuadSurd::from_rat(&Rat::zero()), |a, x| {
                a.checked_add(&eval_const_exp_log(x, depth + 1)?).ok()
            }),
        Expr::Mul(xs) => xs.iter().try_fold(QuadSurd::from_rat(&Rat::one()), |a, x| {
            a.checked_mul(&eval_const_exp_log(x, depth + 1)?).ok()
        }),
        Expr::Pow(base, exp) => {
            if let Some(bv) = eval_const_exp_log(base, depth + 1) {
                if let Some(ev) = eval_const_exp_log(exp, depth + 1) {
                    return eval_surd_pow(&bv, &ev);
                }
                if bv == eval::one_surd() && defined_const_exp_log(exp, depth + 1) {
                    return Some(eval::one_surd());
                }
                return eval_const_pow_with_logs(&bv, &Rat::one(), exp, depth + 1);
            }
            let (bi, be) = strip_var_power_rat(base);
            (!be.is_one())
                .then(|| eval_const_exp_log(&bi, depth + 1))
                .flatten()
                .and_then(|bv| eval_const_pow_with_logs(&bv, &be, exp, depth + 1))
        }
        _ => None,
    }
}

pub(crate) fn eval_surd_pow(base: &QuadSurd, exp: &QuadSurd) -> Option<QuadSurd> {
    if !exp.b().is_zero() {
        return None;
    }
    let e = exp.a();
    if e.is_integer() {
        let k = i32::try_from(e.numer().to_i64()?)
            .ok()
            .filter(|k| (-8..=8).contains(k))?;
        let mag = base.checked_pow(k.unsigned_abs()).ok()?;
        return if k < 0 {
            QuadSurd::from_rat(&Rat::one()).checked_div(&mag).ok()
        } else {
            Some(mag)
        };
    }
    let k2 = e.checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = k2
        .is_integer()
        .then(|| k2.numer().to_i64())
        .flatten()
        .filter(|k| (-8..=8).contains(k))?;
    eval_surd_pow(
        &rational_eval::sqrt_value(base)?,
        &QuadSurd::from_rat(&Rat::from_i64(k2)),
    )
}

fn eval_const_pow_with_logs(
    base: &QuadSurd,
    base_exp: &Rat,
    exp: &Expr,
    depth: usize,
) -> Option<QuadSurd> {
    if base.sign_real().ok() != Some(Ordering::Greater) || *base == eval::one_surd() {
        return None;
    }
    let mut terms = Vec::new();
    flatten_exp_terms(exp, &Rat::one(), &mut terms)?;
    let mut acc = QuadSurd::from_rat(&Rat::one());
    for (c, item) in terms {
        let sc = c.checked_mul(base_exp).ok()?;
        if item == Expr::int(1) {
            acc = acc
                .checked_mul(&eval_surd_pow(base, &QuadSurd::from_rat(&sc))?)
                .ok()?;
            continue;
        }
        if let Some((arg, lb)) = log_parts(&item) {
            let ((ai, ae), (bi, be)) = (strip_var_power_rat(arg), strip_var_power_rat(&lb));
            let (av, lbv) = (
                eval_const_exp_log(&ai, depth + 1)?,
                eval_const_exp_log(&bi, depth + 1)?,
            );
            if av.sign_real().ok() != Some(Ordering::Greater)
                || lbv.sign_real().ok() != Some(Ordering::Greater)
                || lbv == eval::one_surd()
            {
                return None;
            }
            if let Some(ratio) = surd_log_ratio(base, &lbv) {
                let eff = sc
                    .checked_mul(&ratio)
                    .ok()?
                    .checked_mul(&ae)
                    .ok()?
                    .checked_div(&be)
                    .ok()?;
                acc = acc
                    .checked_mul(&eval_surd_pow(&av, &QuadSurd::from_rat(&eff))?)
                    .ok()?;
                continue;
            }
        }
        let iv = eval_const_exp_log(&item, depth + 1)?;
        acc = acc
            .checked_mul(&eval_surd_pow(
                base,
                &iv.checked_mul(&QuadSurd::from_rat(&sc)).ok()?,
            )?)
            .ok()?;
    }
    Some(acc)
}

pub(crate) fn surd_log_ratio(outer: &QuadSurd, inner: &QuadSurd) -> Option<Rat> {
    if outer == inner {
        return Some(Rat::one());
    }
    if let Some(v) = exact_eval::log_value(outer, inner)
        && v.b().is_zero()
    {
        return Some(v.a().clone());
    }
    for k in 2u32..=4 {
        if outer.checked_pow(k).ok()? == *inner {
            return Rat::new(Int::one(), Int::from_i64(i64::from(k))).ok();
        }
        if inner.checked_pow(k).ok()? == *outer {
            return Some(Rat::from_i64(i64::from(k)));
        }
    }
    None
}
