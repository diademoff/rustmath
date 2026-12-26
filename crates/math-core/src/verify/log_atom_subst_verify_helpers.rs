//! TCB atom discovery, rewriting, and polynomial `t`-root helpers for `log_atom_subst_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::super::exp_log_ext_verify::{eval_surd_pow, log_parts, strip_var_power_rat};
use super::super::exp_subst_common::opaque_diff_is_zero;
use super::super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, rat_expr, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::super::log_eq_reduce_ext::{gcd_i64, lcm_i64};
use super::super::solution::difference_expr;
use super::super::{eval, interval_roots, rational_eval, sturm};

pub(super) type PrimeVec = BTreeMap<i64, Rat>;

pub(super) struct AtomCtx<'a> {
    pub(super) var: &'a SymbolId,
    pub(super) arg: &'a Expr,
    pub(super) bp: &'a PrimeVec,
    pub(super) pos: bool,
    pub(super) t_sym: &'a SymbolId,
}

fn find_in_expr<T, F: Fn(&Expr) -> Option<T>>(expr: &Expr, f: &F) -> Option<T> {
    if let Some(hit) = f(expr) {
        return Some(hit);
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_in_expr(x, f))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => find_in_expr(a, f).or_else(|| find_in_expr(b, f)),
        _ => None,
    }
}

fn strip_const_mul_var(expr: &Expr, bp: &PrimeVec, var: &SymbolId) -> Expr {
    let Expr::Mul(xs) = expr else {
        return expr.clone();
    };
    let mut kept: Vec<Expr> = xs
        .iter()
        .filter(|x| {
            x.free_symbols().contains(var)
                || const_base_primes(x)
                    .and_then(|pv| vec_ratio(&pv, bp))
                    .is_none()
        })
        .cloned()
        .collect();
    match kept.len() {
        0 => expr.clone(),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    }
}

fn has_odd_log_occ(expr: &Expr, bp: &PrimeVec, var: &SymbolId, core: &Expr) -> bool {
    if let Some((arg, base)) = log_parts(expr) {
        for side in [arg, &base] {
            if side.free_symbols().contains(var) {
                let (c, deg) = strip_var_power_rat(&strip_const_mul_var(side, bp, var));
                if eval::eval_diff_is_zero(&c, core)
                    && deg.numer().to_i64().is_some_and(|n| n % 2 != 0)
                {
                    return true;
                }
            }
        }
    }
    expr.any_child(|ch| has_odd_log_occ(ch, bp, var, core))
}

fn find_innermost_raw(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    find_in_expr(expr, &|e| {
        let (arg, base) = log_parts(e)?;
        (!base.free_symbols().contains(var) && arg.free_symbols().contains(var))
            .then(|| find_innermost_raw(arg, var).unwrap_or_else(|| (arg.clone(), base)))
    })
}

fn find_var_base_log(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    find_in_expr(expr, &|e| {
        let (arg, base) = log_parts(e)?;
        if !base.free_symbols().contains(var) {
            return None;
        }
        let pv = const_base_primes(arg)
            .filter(|m| !m.is_empty())
            .or_else(|| match arg {
                Expr::Mul(xs) => xs.iter().find_map(|x| {
                    (!x.free_symbols().contains(var))
                        .then(|| const_base_primes(x))
                        .flatten()
                        .filter(|m| !m.is_empty())
                }),
                _ => None,
            })?;
        let lcm_d = pv
            .values()
            .try_fold(1i64, |acc, r| lcm_i64(acc, r.denom().to_i64()?))?;
        let ints: Vec<(i64, i64)> = pv
            .iter()
            .map(|(&p, r)| {
                Some((
                    p,
                    r.checked_mul(&Rat::from_i64(lcm_d))
                        .ok()?
                        .numer()
                        .to_i64()?,
                ))
            })
            .collect::<Option<_>>()?;
        let g = ints.iter().fold(0i64, |a, &(_, v)| gcd_i64(a, v));
        let sign = if ints.first()?.1 < 0 { -1 } else { 1 };
        let unit: PrimeVec = ints
            .into_iter()
            .map(|(p, v)| (p, Rat::from_i64((v / g) * sign)))
            .collect();
        Some((
            strip_var_power_rat(&base).0,
            rat_expr(&vec_to_const_rat(&unit)?),
        ))
    })
}

pub(super) fn find_atom_tcb(expr: &Expr, var: &SymbolId) -> Option<(Expr, PrimeVec, bool)> {
    if let Some((arg, base)) = find_innermost_raw(expr, var)
        && let Some(bp) = const_base_primes(&base).filter(|p| !p.is_empty())
    {
        let trimmed = strip_const_mul_var(&arg, &bp, var);
        let (core, deg) = strip_var_power_rat(&trimmed);
        let odd = deg.numer().to_i64().is_some_and(|n| n % 2 != 0)
            || has_odd_log_occ(expr, &bp, var, &core);
        return Some((if odd { core } else { trimmed }, bp, odd));
    }
    let (atom, base) = find_var_base_log(expr, var)?;
    let bp = const_base_primes(&base).filter(|p| !p.is_empty())?;
    let odd = has_odd_log_occ(expr, &bp, var, &atom);
    Some((atom, bp, odd))
}

fn fold_const_pows(expr: &Expr) -> Expr {
    if let Some(r) = eval_const_exp_rat(expr, 0) {
        return rat_expr(&r);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(fold_const_pows).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(fold_const_pows).collect()),
        Expr::Pow(a, b) => Expr::pow(fold_const_pows(a), fold_const_pows(b)),
        _ => expr.clone(),
    }
}

fn commensurate_const_ratio_tcb(expr: &Expr, c: &AtomCtx<'_>) -> Option<Rat> {
    let e1 = fold_const_pows(&super::super::domain_filter_log_ext::expand_shifted_powers(
        expr,
    ));
    let e2 = fold_const_pows(&super::super::domain_filter_log_ext::expand_shifted_powers(
        c.arg,
    ));
    let mut cands: Vec<Rat> = [-3i64, -2, -1, 1, 2, 3]
        .into_iter()
        .filter_map(|k| scale_vec(c.bp, &Rat::from_i64(k)).and_then(|s| vec_to_const_rat(&s)))
        .collect();
    let cpart = |e: &Expr| -> Option<Rat> {
        let Expr::Add(xs) = e else { return None };
        let s = xs
            .iter()
            .filter(|x| !x.free_symbols().contains(c.var))
            .try_fold(Rat::zero(), |a, x| {
                a.checked_add(&eval_const_exp_rat(x, 0)?).ok()
            })?;
        (!s.is_zero()).then_some(s)
    };
    if let (Some(k1), Some(k2)) = (cpart(&e1), cpart(&e2))
        && let Ok(q) = k1.checked_div(&k2)
        && q.is_positive()
    {
        cands.insert(0, q);
    }
    for k in cands {
        let Some(rk) = rat_prime_vec(&k).and_then(|pv| vec_ratio(&pv, c.bp)) else {
            continue;
        };
        if opaque_diff_is_zero(&e1, &Expr::mul(vec![rat_expr(&k), e2.clone()])) {
            return Some(rk);
        }
    }
    None
}

fn decompose_atom_tcb(expr: &Expr, c: &AtomCtx<'_>, depth: usize) -> Option<(Rat, Rat)> {
    if depth >= 6 {
        return None;
    }
    if !expr.free_symbols().contains(c.var) {
        return Some((vec_ratio(&const_base_primes(expr)?, c.bp)?, Rat::zero()));
    }
    if opaque_diff_is_zero(expr, c.arg) {
        return Some((Rat::zero(), Rat::one()));
    }
    let scale_sub = |sub: &Expr, k: Rat| -> Option<(Rat, Rat)> {
        let (r, m) = decompose_atom_tcb(sub, c, depth + 1)?;
        Some((r.checked_mul(&k).ok()?, m.checked_mul(&k).ok()?))
    };
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            return scale_sub(&a[0], Rat::new(Int::one(), Int::from_i64(2)).ok()?);
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let n = eval_const_exp_rat(&a[0], 0)
                .filter(Rat::is_integer)?
                .numer()
                .to_i64()
                .filter(|&k| (2..=6).contains(&k))?;
            return scale_sub(&a[1], Rat::new(Int::one(), Int::from_i64(n)).ok()?);
        }
        Expr::Pow(b, e) if eval_const_exp_rat(e, 0).is_some() => {
            let k = eval_const_exp_rat(e, 0)?;
            if !k.is_zero()
                && k.numer()
                    .abs()
                    .to_i64()
                    .is_some_and(|n| (1..=6).contains(&n))
                && k.denom().to_i64().is_some_and(|d| (1..=6).contains(&d))
                && (c.pos || k.numer().to_i64().is_some_and(|n| n % 2 != 0))
            {
                return scale_sub(b, k);
            }
        }
        Expr::Mul(xs) => {
            if let Some(p) = xs
                .iter()
                .try_fold((Rat::zero(), Rat::zero()), |(ar, am), x| {
                    let (r, m) = decompose_atom_tcb(x, c, depth + 1)?;
                    Some((ar.checked_add(&r).ok()?, am.checked_add(&m).ok()?))
                })
            {
                return Some(p);
            }
        }
        _ => {}
    }
    Some((commensurate_const_ratio_tcb(expr, c)?, Rat::one()))
}

fn affine_t(r: &Rat, m: &Rat, t_sym: &SymbolId) -> Expr {
    let t = Expr::Symbol(t_sym.clone());
    let mut parts = Vec::new();
    if !r.is_zero() {
        parts.push(rat_expr(r));
    }
    if !m.is_zero() {
        parts.push(if m.is_one() {
            t
        } else {
            Expr::mul(vec![rat_expr(m), t])
        });
    }
    match parts.len() {
        0 => Expr::int(0),
        1 => parts.remove(0),
        _ => Expr::add(parts),
    }
}

fn replace_log_atom_children(expr: &Expr, c: &AtomCtx<'_>, denoms: &mut Vec<Expr>) -> Option<Expr> {
    match expr {
        Expr::Symbol(s) if s == c.var => None,
        Expr::Add(xs) => Some(Expr::add(
            xs.iter()
                .map(|x| replace_log_atom_tcb(x, c, denoms))
                .collect::<Option<_>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter()
                .map(|x| replace_log_atom_tcb(x, c, denoms))
                .collect::<Option<_>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(
            replace_log_atom_tcb(a, c, denoms)?,
            replace_log_atom_tcb(b, c, denoms)?,
        )),
        Expr::Func(k, xs) => Some(Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_log_atom_tcb(x, c, denoms))
                .collect::<Option<_>>()?,
        )),
        _ => Some(expr.clone()),
    }
}

pub(super) fn replace_log_atom_tcb(
    expr: &Expr,
    c: &AtomCtx<'_>,
    denoms: &mut Vec<Expr>,
) -> Option<Expr> {
    if let Some((arg, base)) = log_parts(expr)
        && (arg.free_symbols().contains(c.var) || base.free_symbols().contains(c.var))
    {
        if let (Some((ra, ma)), Some((rb, mb))) = (
            decompose_atom_tcb(arg, c, 0),
            decompose_atom_tcb(&base, c, 0),
        ) {
            if rb.is_zero() && mb.is_zero() {
                return None;
            }
            if mb.is_zero() {
                return Some(affine_t(
                    &ra.checked_div(&rb).ok()?,
                    &ma.checked_div(&rb).ok()?,
                    c.t_sym,
                ));
            }
            let den = affine_t(&rb, &mb, c.t_sym);
            denoms.push(den.clone());
            return Some(Expr::mul(vec![
                affine_t(&ra, &ma, c.t_sym),
                Expr::pow(den, Expr::int(-1)),
            ]));
        }
        if !base.free_symbols().contains(c.var) {
            let na = replace_log_atom_tcb(arg, c, denoms)?;
            return Some(match expr {
                Expr::Func(FuncKind::Log, _) => Expr::func(FuncKind::Log, vec![na, base]),
                Expr::Func(FuncKind::Log10, _) => Expr::func(FuncKind::Log10, vec![na]),
                Expr::Func(FuncKind::Ln, _) => Expr::func(FuncKind::Ln, vec![na]),
                _ => return None,
            });
        }
        return None;
    }
    replace_log_atom_children(expr, c, denoms)
}

pub(super) fn frac_roots_sturm(a: &Expr, b: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let (num, den) = rational_eval::univariate_fraction(a, b, var)?;
    let rs = interval_roots::roots_of(&num)?;
    (sturm::real_root_count(&num) == Ok(rs.len())).then(|| {
        rs.into_iter()
            .filter(|r| !den.eval_surd(r).is_ok_and(|v| v.is_zero()))
            .collect()
    })
}

pub(super) fn solve_surd_poly_t(tl: &Expr, tr: &Expr, t_sym: &SymbolId) -> Option<Vec<QuadSurd>> {
    let poly = eval::polynomial(&difference_expr(tl, tr)).ok().flatten()?;
    let coeffs = rational_eval::univariate(&poly, t_sym)?;
    let deg = *coeffs.keys().next_back()?;
    let z = QuadSurd::from_rat(&Rat::zero());
    let g = |d: u32| coeffs.get(&d).cloned().unwrap_or_else(|| z.clone());
    if deg == 1 {
        return Some(vec![z.checked_sub(&g(0)).ok()?.checked_div(&g(1)).ok()?]);
    }
    if deg != 2 {
        return None;
    }
    let (a, b, c) = (g(2), g(1), g(0));
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &QuadSurd::from_rat(&Rat::from_i64(4))
                .checked_mul(&a)
                .ok()?
                .checked_mul(&c)
                .ok()?,
        )
        .ok()?;
    let s = disc.sign_real().ok()?;
    if s == Ordering::Less {
        return Some(Vec::new());
    }
    let (two_a, neg_b) = (
        QuadSurd::from_rat(&Rat::from_i64(2)).checked_mul(&a).ok()?,
        z.checked_sub(&b).ok()?,
    );
    if s == Ordering::Equal {
        return Some(vec![neg_b.checked_div(&two_a).ok()?]);
    }
    let sd = rational_eval::sqrt_value(&disc)?;
    Some(vec![
        neg_b.checked_sub(&sd).ok()?.checked_div(&two_a).ok()?,
        neg_b.checked_add(&sd).ok()?.checked_div(&two_a).ok()?,
    ])
}

pub(super) fn base_pow_surd_tcb(bp: &PrimeVec, t: &QuadSurd) -> Option<Expr> {
    if t.b().is_zero()
        && let Some(sc) = scale_vec(bp, t.a())
    {
        if let Some(val) = vec_to_const_rat(&sc) {
            return Some(rat_expr(&val));
        }
        if let Some(v2) = scale_vec(&sc, &Rat::from_i64(2)).and_then(|s| vec_to_const_rat(&s)) {
            return Some(QuadSurd::from_sqrt_rat(&v2).ok()?.to_expr());
        }
    }
    let lcm_d = bp
        .values()
        .try_fold(1i64, |a, r| lcm_i64(a, r.denom().to_i64()?))?;
    let base_rat = vec_to_const_rat(&scale_vec(bp, &Rat::from_i64(lcm_d))?)?;
    Some(Expr::pow(
        rat_expr(&base_rat),
        t.checked_div(&QuadSurd::from_rat(&Rat::from_i64(lcm_d)))
            .ok()?
            .to_expr(),
    ))
}

pub(super) fn surd_pow_eq(a: &QuadSurd, n1: i64, b: &QuadSurd, n2: i64) -> bool {
    let (Some(pa), Some(pb)) = (
        eval_surd_pow(a, &QuadSurd::from_rat(&Rat::from_i64(n1))),
        eval_surd_pow(b, &QuadSurd::from_rat(&Rat::from_i64(n2.abs()))),
    ) else {
        return false;
    };
    if n2 > 0 {
        pa == pb
    } else {
        pa.checked_mul(&pb).is_ok_and(|p| p == eval::one_surd())
    }
}
