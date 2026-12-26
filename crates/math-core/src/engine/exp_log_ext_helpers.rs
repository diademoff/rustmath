//! Power/log rewriting, prime-vector ratio, and domain-guard helpers for `exp_log_ext`.
#![forbid(unsafe_code)]

use crate::ast::{Constraint, Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::super::exp_subst_common::{
    const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio, vec_to_const_rat,
};
use super::super::poly_extract::rat_expr;
use super::log_parts;

pub(crate) fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    (a, b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub(crate) fn lcm_i64(a: i64, b: i64) -> Option<i64> {
    let g = gcd_i64(a, b);
    (g > 0).then(|| (a / g).checked_mul(b)).flatten()
}

pub(crate) fn strip_var_power(expr: &Expr) -> (Expr, Rat) {
    strip_power_rec(expr, false, 0)
}

pub(crate) fn strip_power_rec(expr: &Expr, roots_only: bool, depth: usize) -> (Expr, Rat) {
    if depth >= 4 {
        return (expr.clone(), Rat::one());
    }
    let step = match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => Rat::new(Int::one(), Int::from_i64(2))
            .ok()
            .map(|r| (&a[0], r)),
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => eval_const_rat(&a[0])
            .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
            .filter(|&n| (2..=6).contains(&n))
            .and_then(|n| Rat::new(Int::one(), Int::from_i64(n)).ok())
            .map(|r| (&a[1], r)),
        Expr::Pow(b, e) => eval_const_rat(e)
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

pub(crate) fn base_log_ratio(
    outer: &Expr,
    log_base: &Expr,
    var: &SymbolId,
) -> Option<(Rat, Vec<Constraint>)> {
    if !outer.free_symbols().contains(var) && !log_base.free_symbols().contains(var) {
        if matches!(outer, Expr::Const(MathConst::E))
            && matches!(log_base, Expr::Const(MathConst::E))
        {
            return Some((Rat::one(), Vec::new()));
        }
        let (ob, lb) = (const_base_primes(outer)?, const_base_primes(log_base)?);
        let ratio = (!ob.is_empty() && !lb.is_empty()).then(|| vec_ratio(&ob, &lb))??;
        return (!ratio.is_zero()).then_some((ratio, Vec::new()));
    }
    let (v1, ratio) = if canon(outer).ok()? == canon(log_base).ok()? {
        (outer.clone(), Rat::one())
    } else {
        let ((a, p), (b, q)) = (strip_var_power(outer), strip_var_power(log_base));
        if canon(&a).ok()? != canon(&b).ok()? {
            return None;
        }
        (a, p.checked_div(&q).ok()?)
    };
    Some((
        ratio,
        vec![
            Constraint::positive(v1.clone()),
            Constraint::non_zero(Expr::add(vec![v1, Expr::int(-1)])),
        ],
    ))
}

fn flatten_exp_terms(expr: &Expr, scale: &Rat, out: &mut Vec<(Rat, Expr)>) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs.iter().try_for_each(|x| flatten_exp_terms(x, scale, out)),
        Expr::Mul(xs) => {
            let (mut c, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(r) = eval_const_rat(x) {
                    c = c.checked_mul(&r).ok()?;
                } else if matches!(x, Expr::Add(_)) && add.is_none() {
                    add = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(a) = add
                && rest.is_empty()
            {
                return flatten_exp_terms(a, &c, out);
            }
            if rest.len() == 1 && matches!(rest[0], Expr::Mul(_)) {
                return flatten_exp_terms(&rest[0], &c, out);
            }
            let item = match rest.len() {
                0 => Expr::int(1),
                1 => rest.remove(0),
                _ => Expr::mul(rest),
            };
            out.push((c, item));
            Some(())
        }
        _ => {
            if let Some(r) = eval_const_rat(expr) {
                out.push((scale.checked_mul(&r).ok()?, Expr::int(1)));
            } else {
                out.push((scale.clone(), expr.clone()));
            }
            Some(())
        }
    }
}

fn build_arg_power(arg: &Expr, exp: &Rat) -> Option<Expr> {
    let k2 = exp.checked_mul(&Rat::from_i64(2)).ok()?;
    let k2 = k2.is_integer().then(|| k2.numer().to_i64()).flatten()?;
    if !(-8..=8).contains(&k2) || k2 == 0 {
        return None;
    }
    if let Some(r) = eval_const_rat(arg) {
        if !r.is_positive() {
            return None;
        }
        if let Some(v) = rat_prime_vec(&r)
            .and_then(|pv| scale_vec(&pv, exp))
            .and_then(|s| vec_to_const_rat(&s))
        {
            return Some(rat_expr(&v));
        }
    }
    if k2 % 2 == 0 {
        let k = k2 / 2;
        return Some(if k == 1 {
            arg.clone()
        } else {
            Expr::pow(arg.clone(), Expr::int(k))
        });
    }
    let sq = Expr::func(FuncKind::Sqrt, vec![arg.clone()]);
    Some(match k2 {
        1 => sq,
        -1 => Expr::pow(sq, Expr::int(-1)),
        _ => Expr::pow(sq, Expr::int(k2)),
    })
}

pub(crate) fn push_unique(guards: &mut Vec<Constraint>, g: Constraint) {
    if !guards.contains(&g) {
        guards.push(g);
    }
}

pub(crate) fn collect_input_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    for g in super::super::log_eq::powers_logs_guards(expr, expr, var) {
        push_unique(out, g);
    }
    collect_pow_guards(expr, var, out);
}

fn collect_pow_guards(expr: &Expr, var: &SymbolId, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            if b.free_symbols().contains(var) {
                match eval_const_rat(e) {
                    None => push_unique(out, Constraint::positive(b.as_ref().clone())),
                    Some(r) => {
                        if !r.is_positive() {
                            push_unique(out, Constraint::non_zero(b.as_ref().clone()));
                        }
                        if r.denom()
                            .checked_rem_euclid(&Int::from_i64(2))
                            .is_ok_and(|m| m.is_zero())
                        {
                            push_unique(out, Constraint::non_negative(b.as_ref().clone()));
                        }
                    }
                }
            }
            collect_pow_guards(b, var, out);
            collect_pow_guards(e, var, out);
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().for_each(|x| collect_pow_guards(x, var, out))
        }
        Expr::Rel(_, a, b) => {
            collect_pow_guards(a, var, out);
            collect_pow_guards(b, var, out);
        }
        _ => {}
    }
}

pub(crate) fn rewrite_exp_log(
    expr: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
    changed: &mut bool,
) -> Expr {
    match expr {
        Expr::Pow(b, e) => {
            let (nb, ne) = (
                rewrite_exp_log(b, var, guards, changed),
                rewrite_exp_log(e, var, guards, changed),
            );
            if let Some(s) = simplify_pow_with_logs(&nb, &ne, var, guards) {
                *changed = true;
                return s;
            }
            Expr::pow(nb, ne)
        }
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| rewrite_exp_log(x, var, guards, changed))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| rewrite_exp_log(x, var, guards, changed))
                .collect(),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| rewrite_exp_log(x, var, guards, changed))
                .collect(),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            rewrite_exp_log(a, var, guards, changed),
            rewrite_exp_log(b, var, guards, changed),
        ),
        _ => expr.clone(),
    }
}

fn finalize_pow_factors(
    base: &Expr,
    c_exp: &Rat,
    var: &SymbolId,
    mut rem: Vec<Expr>,
    mut factors: Vec<Expr>,
) -> Expr {
    if !c_exp.is_zero() {
        if !base.free_symbols().contains(var)
            && let Some(v) = const_base_primes(base)
                .and_then(|bp| scale_vec(&bp, c_exp))
                .and_then(|s| vec_to_const_rat(&s))
        {
            factors.push(rat_expr(&v));
        } else {
            rem.push(rat_expr(c_exp));
        }
    }
    if !rem.is_empty() {
        let e = if rem.len() == 1 {
            rem.remove(0)
        } else {
            Expr::add(rem)
        };
        factors.push(Expr::pow(base.clone(), e));
    }
    let prod = match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    };
    canon(&prod).unwrap_or(prod)
}

fn simplify_pow_with_logs(
    base: &Expr,
    exp: &Expr,
    var: &SymbolId,
    guards: &mut Vec<Constraint>,
) -> Option<Expr> {
    let mut terms = Vec::new();
    flatten_exp_terms(exp, &Rat::one(), &mut terms)?;
    let (mut factors, mut rem, mut c_exp, mut did_cancel) =
        (Vec::new(), Vec::new(), Rat::zero(), false);
    let mut local = Vec::new();
    for (c, item) in terms {
        if item == Expr::int(1) {
            c_exp = c_exp.checked_add(&c).ok()?;
            continue;
        }
        if let Some((arg, lb)) = log_parts(&item)
            && let Some((ratio, bg)) = base_log_ratio(base, &lb, var)
        {
            factors.push(build_arg_power(arg, &c.checked_mul(&ratio).ok()?)?);
            if arg.free_symbols().contains(var) {
                push_unique(&mut local, Constraint::positive(arg.clone()));
            } else if eval_const_rat(arg).is_none_or(|r| !r.is_positive()) {
                return None;
            }
            bg.into_iter().for_each(|g| push_unique(&mut local, g));
            did_cancel = true;
            continue;
        }
        rem.push(if c.is_one() {
            item
        } else {
            Expr::mul(vec![rat_expr(&c), item])
        });
    }
    if !did_cancel {
        return None;
    }
    local.into_iter().for_each(|g| push_unique(guards, g));
    Some(finalize_pow_factors(base, &c_exp, var, rem, factors))
}
