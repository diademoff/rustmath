//! Atom discovery and expression rewriting helpers for `log_atom_subst`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::{canon, canon_expand};
use crate::num::{Int, Rat};
use crate::poly::unipoly::UniPoly;

use super::super::exp_log_ext::{gcd_i64, lcm_i64, log_parts, strip_var_power};
use super::super::exp_subst_common::{
    add_scaled_vec, const_base_primes, eval_const_rat, rat_prime_vec, scale_vec, vec_ratio,
    vec_to_const_rat,
};
use super::super::poly_extract::rat_expr;

pub(super) type PrimeVec = BTreeMap<i64, Rat>;

pub(crate) fn const_factor_primes(expr: &Expr) -> Option<PrimeVec> {
    if let Some(pv) = const_base_primes(expr) {
        return Some(pv);
    }
    match expr {
        Expr::Mul(xs) => xs.iter().try_fold(BTreeMap::new(), |mut acc, x| {
            add_scaled_vec(&mut acc, &const_factor_primes(x)?, &Rat::one())?;
            Some(acc)
        }),
        Expr::Pow(b, e) => scale_vec(&const_factor_primes(b)?, &eval_const_rat(e)?),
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
                || const_factor_primes(x)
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

pub(crate) fn has_odd_log_occ(expr: &Expr, bp: &PrimeVec, var: &SymbolId, core_c: &Expr) -> bool {
    if let Some((arg, base)) = log_parts(expr) {
        for side in [arg, &base] {
            if side.free_symbols().contains(var) {
                let (c, deg) = strip_var_power(&strip_const_mul_var(side, bp, var));
                if canon(&c).ok().as_ref() == Some(core_c)
                    && deg.numer().to_i64().is_some_and(|n| n % 2 != 0)
                {
                    return true;
                }
            }
        }
    }
    expr.any_child(|ch| has_odd_log_occ(ch, bp, var, core_c))
}

fn find_innermost_raw(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    if let Some((arg, base)) = log_parts(expr)
        && !base.free_symbols().contains(var)
        && arg.free_symbols().contains(var)
    {
        return find_innermost_raw(arg, var).or_else(|| Some((arg.clone(), base)));
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_innermost_raw(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_innermost_raw(a, var).or_else(|| find_innermost_raw(b, var))
        }
        _ => None,
    }
}

pub(crate) fn find_innermost_var_log(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    let (arg, base) = find_innermost_raw(expr, var)?;
    let bp = const_factor_primes(&base).filter(|p| !p.is_empty())?;
    let trimmed = strip_const_mul_var(&arg, &bp, var);
    let (core, deg) = strip_var_power(&trimmed);
    let core_c = canon(&core).ok()?;
    let atom = if deg.numer().to_i64().is_some_and(|n| n % 2 != 0)
        || has_odd_log_occ(expr, &bp, var, &core_c)
    {
        core_c
    } else {
        canon(&trimmed).ok()?
    };
    Some((atom, base))
}

pub(crate) fn find_var_base_log(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    if let Some((arg, base)) = log_parts(expr)
        && base.free_symbols().contains(var)
    {
        let pv = const_factor_primes(arg)
            .filter(|m| !m.is_empty())
            .or_else(|| match arg {
                Expr::Mul(xs) => xs.iter().find_map(|x| {
                    (!x.free_symbols().contains(var))
                        .then(|| const_factor_primes(x))
                        .flatten()
                        .filter(|m| !m.is_empty())
                }),
                _ => None,
            });
        if let Some(pv) = pv {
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
            let (core, _) = strip_var_power(&base);
            return Some((canon(&core).ok()?, rat_expr(&vec_to_const_rat(&unit)?)));
        }
    }
    match expr {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_var_base_log(x, var))
        }
        Expr::Pow(a, b) | Expr::Rel(_, a, b) => {
            find_var_base_log(a, var).or_else(|| find_var_base_log(b, var))
        }
        _ => None,
    }
}

fn expand_shifted_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(b, e) => {
            let (nb, ne) = (expand_shifted_powers(b), expand_shifted_powers(e));
            if let Some(br) = eval_const_rat(&nb).filter(|r| r.is_positive() && !r.is_one())
                && let Expr::Add(xs) = &ne
            {
                let (mut shift, mut rest) = (0i64, Vec::new());
                for x in xs {
                    match eval_const_rat(x)
                        .and_then(|r| r.is_integer().then(|| r.numer().to_i64()).flatten())
                    {
                        Some(k) => shift = shift.saturating_add(k),
                        None => rest.push(x.clone()),
                    }
                }
                if shift != 0
                    && shift.abs() <= 8
                    && !rest.is_empty()
                    && let Ok(s32) = i32::try_from(shift)
                    && let Ok(c) = br.checked_pow(s32)
                {
                    let re = if rest.len() == 1 {
                        rest.remove(0)
                    } else {
                        Expr::add(rest)
                    };
                    return Expr::mul(vec![rat_expr(&c), Expr::pow(nb, re)]);
                }
            }
            Expr::pow(nb, ne)
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(expand_shifted_powers).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(expand_shifted_powers).collect()),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(expand_shifted_powers).collect()),
        _ => expr.clone(),
    }
}

fn commensurate_const_ratio(
    expr: &Expr,
    atom_arg: &Expr,
    bp: &PrimeVec,
    var: &SymbolId,
) -> Option<Rat> {
    let (e1, e2) = (expand_shifted_powers(expr), expand_shifted_powers(atom_arg));
    let const_part = |e: &Expr| -> Option<Rat> {
        let Expr::Add(xs) = e else { return None };
        let s = xs
            .iter()
            .filter(|x| !x.free_symbols().contains(var))
            .try_fold(Rat::zero(), |a, x| a.checked_add(&eval_const_rat(x)?).ok())?;
        (!s.is_zero()).then_some(s)
    };
    let mut cands: Vec<Rat> = [-3i64, -2, -1, 1, 2, 3]
        .into_iter()
        .filter_map(|k| scale_vec(bp, &Rat::from_i64(k)).and_then(|s| vec_to_const_rat(&s)))
        .collect();
    if let (Some(k1), Some(k2)) = (const_part(&e1), const_part(&e2))
        && let Ok(q) = k1.checked_div(&k2)
        && q.is_positive()
    {
        cands.insert(0, q);
    }
    if let (Some(p1), Some(p2)) = (
        UniPoly::from_expr(&e1, var).ok().flatten(),
        UniPoly::from_expr(&e2, var).ok().flatten(),
    ) && let (Some(d1), Some(d2)) = (p1.degree(), p2.degree())
        && d1 == d2
        && let Ok(q) = p1.coeff(d1).checked_div(&p2.coeff(d2))
        && q.is_positive()
    {
        cands.insert(0, q);
    }
    for c in cands {
        let Some(rc) = rat_prime_vec(&c).and_then(|pv| vec_ratio(&pv, bp)) else {
            continue;
        };
        let diff = Expr::add(vec![
            e1.clone(),
            Expr::mul(vec![rat_expr(&c.neg_val()), e2.clone()]),
        ]);
        if canon_expand(&diff).is_ok_and(|d| matches!(d, Expr::Int(v) if v.is_zero())) {
            return Some(rc);
        }
    }
    None
}

fn decompose_pow_or_root(
    expr: &Expr,
    atom_arg: &Expr,
    bp: &PrimeVec,
    var: &SymbolId,
    atom_pos: bool,
    depth: usize,
) -> Option<(Rat, Rat)> {
    let scale_sub = |sub: &Expr, k: Rat| -> Option<(Rat, Rat)> {
        let (r, m) = decompose_atom_factor(sub, atom_arg, bp, var, atom_pos, depth + 1)?;
        Some((r.checked_mul(&k).ok()?, m.checked_mul(&k).ok()?))
    };
    match expr {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            scale_sub(&a[0], Rat::new(Int::one(), Int::from_i64(2)).ok()?)
        }
        Expr::Func(FuncKind::Root, a) if a.len() == 2 => {
            let n = eval_const_rat(&a[0])
                .filter(Rat::is_integer)?
                .numer()
                .to_i64()
                .filter(|&k| (2..=6).contains(&k))?;
            scale_sub(&a[1], Rat::new(Int::one(), Int::from_i64(n)).ok()?)
        }
        Expr::Pow(b, e) if eval_const_rat(e).is_some() => {
            let k = eval_const_rat(e)?;
            (!k.is_zero()
                && k.numer()
                    .abs()
                    .to_i64()
                    .is_some_and(|n| (1..=6).contains(&n))
                && k.denom().to_i64().is_some_and(|d| (1..=6).contains(&d))
                && (atom_pos || k.numer().to_i64().is_some_and(|n| n % 2 != 0)))
            .then(|| scale_sub(b, k))
            .flatten()
        }
        _ => None,
    }
}

fn decompose_atom_factor(
    expr: &Expr,
    atom_arg: &Expr,
    bp: &PrimeVec,
    var: &SymbolId,
    atom_pos: bool,
    depth: usize,
) -> Option<(Rat, Rat)> {
    if depth >= 6 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return Some((vec_ratio(&const_factor_primes(expr)?, bp)?, Rat::zero()));
    }
    if canon(expr).ok().as_ref() == Some(atom_arg) {
        return Some((Rat::zero(), Rat::one()));
    }
    if let Some(pair) = decompose_pow_or_root(expr, atom_arg, bp, var, atom_pos, depth) {
        return Some(pair);
    }
    if let Expr::Mul(xs) = expr
        && let Some(pair) = xs
            .iter()
            .try_fold((Rat::zero(), Rat::zero()), |(ar, am), x| {
                let (r, m) = decompose_atom_factor(x, atom_arg, bp, var, atom_pos, depth + 1)?;
                Some((ar.checked_add(&r).ok()?, am.checked_add(&m).ok()?))
            })
    {
        return Some(pair);
    }
    Some((
        commensurate_const_ratio(expr, atom_arg, bp, var)?,
        Rat::one(),
    ))
}

fn affine_t_expr(r: &Rat, m: &Rat, t_sym: &SymbolId) -> Expr {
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

pub(crate) fn replace_log_atom(
    expr: &Expr,
    var: &SymbolId,
    atom_arg: &Expr,
    bp: &PrimeVec,
    atom_pos: bool,
    t_sym: &SymbolId,
) -> Option<Expr> {
    if let Some((arg, base)) = log_parts(expr)
        && (arg.free_symbols().contains(var) || base.free_symbols().contains(var))
    {
        if let (Some((ra, ma)), Some((rb, mb))) = (
            decompose_atom_factor(arg, atom_arg, bp, var, atom_pos, 0),
            decompose_atom_factor(&base, atom_arg, bp, var, atom_pos, 0),
        ) {
            if rb.is_zero() && mb.is_zero() {
                return None;
            }
            if mb.is_zero() {
                return Some(affine_t_expr(
                    &ra.checked_div(&rb).ok()?,
                    &ma.checked_div(&rb).ok()?,
                    t_sym,
                ));
            }
            return Some(Expr::mul(vec![
                affine_t_expr(&ra, &ma, t_sym),
                Expr::pow(affine_t_expr(&rb, &mb, t_sym), Expr::int(-1)),
            ]));
        }
        if !base.free_symbols().contains(var) {
            let na = replace_log_atom(arg, var, atom_arg, bp, atom_pos, t_sym)?;
            return Some(match expr {
                Expr::Func(FuncKind::Log, _) => Expr::func(FuncKind::Log, vec![na, base]),
                Expr::Func(FuncKind::Log10, _) => Expr::func(FuncKind::Log10, vec![na]),
                Expr::Func(FuncKind::Ln, _) => Expr::func(FuncKind::Ln, vec![na]),
                _ => return None,
            });
        }
        return None;
    }
    let rec = |e: &Expr| replace_log_atom(e, var, atom_arg, bp, atom_pos, t_sym);
    match expr {
        Expr::Symbol(s) if s == var => None,
        Expr::Add(xs) => Some(Expr::add(xs.iter().map(rec).collect::<Option<_>>()?)),
        Expr::Mul(xs) => Some(Expr::mul(xs.iter().map(rec).collect::<Option<_>>()?)),
        Expr::Pow(a, b) => Some(Expr::pow(rec(a)?, rec(b)?)),
        Expr::Rel(op, a, b) => Some(Expr::rel(*op, rec(a)?, rec(b)?)),
        Expr::Func(k, xs) => Some(Expr::func(*k, xs.iter().map(rec).collect::<Option<_>>()?)),
        _ => Some(expr.clone()),
    }
}
