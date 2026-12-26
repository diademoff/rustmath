//! Factorable mixed poly-exp and grouped two-base verification routes for `exp_eq_v43_verify`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::exp_subst_common::opaque_diff_is_zero;
use super::super::exp_subst_eval::{
    const_base_primes, eval_const_exp_rat, flatten_mul_expr, rat_expr, rat_prime_vec, scale_vec,
    vec_ratio, vec_to_const_rat,
};
use super::super::{exact_eval, interval_roots, rational_eval};
use super::{affine_expr, ext, flatten_add, routes, split_opaque_exp};

pub(super) fn derive_factorable(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    a_e: &Expr,
    b_e: &Expr,
) -> Option<Vec<Expr>> {
    let (mut raw, mut atoms) = (Vec::new(), Vec::new());
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    flatten_add_signed(
        &Expr::mul(vec![a_e.clone(), b_e.clone()]),
        Rat::from_i64(-1),
        &mut raw,
    );
    let mp_a = MultiPoly::from_expr(&abstract_atoms(a_e, &mut atoms)).ok()??;
    if mp_a.is_zero() || mp_a.as_constant().is_some() {
        return None;
    }
    if !check_factorable_groups(raw, var, &mut atoms) {
        return None;
    }
    let mut out = solve_alg_branch(a_e, var)?;
    if let Some(extra) = solve_two_term_exp_factor(b_e, var) {
        out.extend(extra);
        return Some(out);
    }
    out.extend(routes::derive_abs_or_pv(
        b_e,
        &Expr::int(0),
        var,
        &Rat::zero(),
    )?);
    Some(out)
}

fn check_factorable_groups(raw: Vec<(Rat, Expr)>, var: &SymbolId, atoms: &mut Vec<Expr>) -> bool {
    let mut groups: Vec<(BTreeMap<i64, Expr>, Vec<Expr>)> = Vec::new();
    for (s, term) in raw {
        let Some((alg, key)) = split_alg_exp(&term, s, var) else {
            return false;
        };
        if let Some((_, ts)) = groups.iter_mut().find(|(k, _)| {
            k.len() == key.len()
                && k.iter()
                    .all(|(p, ea)| key.get(p).is_some_and(|eb| opaque_diff_is_zero(ea, eb)))
        }) {
            ts.push(alg);
        } else {
            groups.push((key, vec![alg]));
        }
    }
    for (_, ts) in groups {
        let sum = if ts.len() == 1 {
            let Some(first) = ts.into_iter().next() else {
                return false;
            };
            first
        } else {
            Expr::add(ts)
        };
        let Ok(Some(mp)) = MultiPoly::from_expr(&abstract_atoms(&sum, atoms)) else {
            return false;
        };
        if !mp.is_zero() {
            return false;
        }
    }
    true
}

fn solve_two_term_exp_factor(b_e: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let mut raw_b = Vec::new();
    flatten_add_signed(b_e, Rat::one(), &mut raw_b);
    if raw_b.len() != 2 {
        return None;
    }
    let ((a1, k1), (a2, k2)) = (
        split_alg_exp(&raw_b[0].1, raw_b[0].0.clone(), var)?,
        split_alg_exp(&raw_b[1].1, raw_b[1].0.clone(), var)?,
    );
    let (c1, c2) = (eval_const_exp_rat(&a1, 0)?, eval_const_exp_rat(&a2, 0)?);
    if k1.len() != 1 || k2.len() != 1 {
        return None;
    }
    let ((&p1, e1), (&p2, e2)) = (k1.iter().next()?, k2.iter().next()?);
    let ratio = c2.neg_val().checked_div(&c1).ok()?;
    if p1 != p2 || !ratio.is_positive() {
        return None;
    }
    let k = vec_ratio(&rat_prime_vec(&ratio)?, &BTreeMap::from([(p1, Rat::one())]))?;
    solve_alg_branch(
        &Expr::add(vec![
            e1.clone(),
            Expr::mul(vec![Expr::int(-1), e2.clone()]),
            rat_expr(&k.neg_val()),
        ]),
        var,
    )
}

fn extract_sqrt_split(expr: &Expr) -> Option<(Rat, Expr, Expr)> {
    let (mut flat, mut sq, mut rest) = (Vec::new(), None, Vec::new());
    flatten_add(expr, &mut flat);
    for it in flat {
        let (mut fs, mut c, mut rad, mut ok) = (Vec::new(), Rat::one(), None, true);
        flatten_mul_expr(it, &mut fs);
        for f in &fs {
            if let Some(r) = eval_const_exp_rat(f, 0) {
                if let Ok(n) = c.checked_mul(&r) {
                    c = n;
                } else {
                    ok = false;
                }
            } else if let Expr::Func(FuncKind::Sqrt, a) = f
                && a.len() == 1
                && rad.is_none()
            {
                rad = Some(a[0].clone());
            } else {
                ok = false;
            }
        }
        if ok
            && sq.is_none()
            && let Some(r) = rad
        {
            sq = Some((c, r));
        } else {
            rest.push(it.clone());
        }
    }
    let (c, rad) = sq?;
    let q = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    Some((c, rad, q))
}

fn solve_alg_branch(expr: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    if let Ok(Some(p)) = UniPoly::from_expr(expr, var) {
        return Some(
            interval_roots::roots_of(&p)?
                .into_iter()
                .map(|s| s.to_expr())
                .collect(),
        );
    }
    let (c, rad, q) = extract_sqrt_split(expr)?;
    let diff = Expr::add(vec![
        Expr::mul(vec![rat_expr(&c.checked_mul(&c).ok()?), rad.clone()]),
        Expr::mul(vec![Expr::int(-1), Expr::pow(q.clone(), Expr::int(2))]),
    ]);
    let mut out = Vec::new();
    for r in interval_roots::roots_of(&UniPoly::from_expr(&diff, var).ok()??)? {
        let (Some(vr), Some(vq)) = (
            exact_eval::eval_at_point(&rad, var, &r),
            exact_eval::eval_at_point(&q, var, &r),
        ) else {
            continue;
        };
        if vr.sign_real().ok() != Some(Ordering::Less)
            && let Some(sr) = rational_eval::sqrt_value(&vr)
            && QuadSurd::from_rat(&c)
                .checked_mul(&sr)
                .ok()
                .and_then(|v| v.checked_add(&vq).ok())
                .is_some_and(|v| v.is_zero())
        {
            out.push(r.to_expr());
        }
    }
    Some(out)
}

type TwoBaseGroups = Vec<(i64, UniPoly, Rat)>;

fn collect_two_base_groups(left: &Expr, right: &Expr, var: &SymbolId) -> Option<TwoBaseGroups> {
    let (mut raw, mut groups): (Vec<(Rat, Expr)>, TwoBaseGroups) = (Vec::new(), Vec::new());
    flatten_add_signed(left, Rat::one(), &mut raw);
    flatten_add_signed(right, Rat::from_i64(-1), &mut raw);
    for (s, term) in raw {
        let (mut c, pow) = ext::extract_scaled_pow(&term, s, var)?;
        let (base, exp) = pow?;
        let bp = const_base_primes(&base)?;
        let (&p, m) = (bp.len() == 1).then(|| bp.iter().next()).flatten()?;
        let poly = UniPoly::from_expr(&exp, var).ok()??;
        if !(1..=2).contains(&poly.degree()?) {
            return None;
        }
        let sh = poly.coeff(0);
        if !sh.is_zero() {
            c = c
                .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &sh)?)?)
                .ok()?;
        }
        let u = poly
            .checked_sub(&UniPoly::constant(sh))
            .ok()?
            .checked_scale(m)
            .ok()?;
        if let Some(e) = groups.iter_mut().find(|(gp, gu, _)| *gp == p && *gu == u) {
            e.2 = e.2.checked_add(&c).ok()?;
        } else {
            groups.push((p, u, c));
        }
    }
    groups.retain(|(_, _, c)| !c.is_zero());
    Some(groups)
}

pub(super) fn derive_two_base(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let groups = collect_two_base_groups(left, right, var)?;
    let [(p1, u1, c1), (p2, u2, c2)] = groups.as_slice() else {
        return None;
    };
    let ratio = c2.neg_val().checked_div(c1).ok()?;
    let vr = (*p1 != *p2 && ratio.is_positive())
        .then(|| rat_prime_vec(&ratio))
        .flatten()?;
    if vr.keys().any(|k| *k != *p1 && *k != *p2) {
        return None;
    }
    let a = u1
        .checked_sub(&UniPoly::constant(
            vr.get(p1).cloned().unwrap_or_else(Rat::zero),
        ))
        .ok()?;
    let b = u2
        .checked_add(&UniPoly::constant(
            vr.get(p2).cloned().unwrap_or_else(Rat::zero),
        ))
        .ok()?;
    let g = a.checked_gcd(&b).ok()?;
    let (a1, b1) = (a.checked_div_rem(&g).ok()?.0, b.checked_div_rem(&g).ok()?.0);
    if a1.degree().unwrap_or(0) > 1 || b1.degree().unwrap_or(0) > 1 {
        return None;
    }
    let mut out: Vec<Expr> = interval_roots::roots_of(&g)?
        .into_iter()
        .map(|s| s.to_expr())
        .collect();
    let (aa1, aa0, bb1, bb0) = (a1.coeff(1), a1.coeff(0), b1.coeff(1), b1.coeff(0));
    if aa1.is_zero() && !bb1.is_zero() {
        let inv = bb1.checked_recip().ok()?;
        out.push(affine_expr(
            &bb0.neg_val().checked_mul(&inv).ok()?,
            &aa0.checked_mul(&inv).ok()?,
            Expr::log(Expr::int(*p1), Expr::int(*p2)),
        ));
    } else if bb1.is_zero() && !aa1.is_zero() {
        let inv = aa1.checked_recip().ok()?;
        out.push(affine_expr(
            &aa0.neg_val().checked_mul(&inv).ok()?,
            &bb0.checked_mul(&inv).ok()?,
            Expr::log(Expr::int(*p2), Expr::int(*p1)),
        ));
    } else {
        return None;
    }
    Some(out)
}

pub(super) fn flatten_add_signed(expr: &Expr, scale: Rat, out: &mut Vec<(Rat, Expr)>) {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .for_each(|x| flatten_add_signed(x, scale.clone(), out)),
        Expr::Mul(xs) => {
            let (mut r, mut add, mut rest) = (scale.clone(), None, Vec::new());
            for x in xs {
                if let Some(c) = eval_const_exp_rat(x, 0) {
                    if let Ok(n) = r.checked_mul(&c) {
                        r = n;
                    } else {
                        out.push((scale, expr.clone()));
                        return;
                    }
                } else if matches!(x, Expr::Add(_)) && add.is_none() {
                    add = Some(x);
                } else {
                    rest.push(x.clone());
                }
            }
            if let Some(Expr::Add(items)) = add
                && items.len() <= 6
            {
                for it in items {
                    let mut p = rest.clone();
                    p.push(it.clone());
                    flatten_add_signed(
                        &if p.len() == 1 {
                            p.remove(0)
                        } else {
                            Expr::mul(p)
                        },
                        r.clone(),
                        out,
                    );
                }
                return;
            }
            out.push((scale, expr.clone()));
        }
        _ => out.push((scale, expr.clone())),
    }
}

fn split_alg_exp(term: &Expr, scale: Rat, var: &SymbolId) -> Option<(Expr, BTreeMap<i64, Expr>)> {
    let (mut coeff, mut alg, mut key, mut fs): (
        Rat,
        Vec<Expr>,
        BTreeMap<i64, Vec<Expr>>,
        Vec<Expr>,
    ) = (scale, Vec::new(), BTreeMap::new(), Vec::new());
    flatten_mul_expr(term, &mut fs);
    for f in fs {
        if let Some(r) = eval_const_exp_rat(&f, 0) {
            coeff = coeff.checked_mul(&r).ok()?;
        } else if let Expr::Pow(b, e) = &f
            && e.free_symbols().contains(var)
            && b.free_symbols().is_empty()
        {
            let (bp, (sl, core, sh)) = (const_base_primes(b)?, split_opaque_exp(e, var)?);
            if !sh.is_zero() {
                coeff = coeff
                    .checked_mul(&vec_to_const_rat(&scale_vec(&bp, &sh)?)?)
                    .ok()?;
            }
            let ve = if sl.is_zero() {
                Expr::int(0)
            } else {
                affine_expr(&Rat::zero(), &sl, core)
            };
            for (p, m) in bp {
                key.entry(p)
                    .or_default()
                    .push(affine_expr(&Rat::zero(), &m, ve.clone()));
            }
        } else {
            alg.push(f);
        }
    }
    let norm = key
        .into_iter()
        .map(|(p, ts)| {
            (
                p,
                if ts.len() == 1 {
                    ts.into_iter().next().unwrap_or_else(|| Expr::int(0))
                } else {
                    Expr::add(ts)
                },
            )
        })
        .collect();
    alg.insert(0, rat_expr(&coeff));
    Some((
        if alg.len() == 1 {
            alg.remove(0)
        } else {
            Expr::mul(alg)
        },
        norm,
    ))
}

fn abstract_atoms(e: &Expr, atoms: &mut Vec<Expr>) -> Expr {
    match e {
        Expr::Func(_, _) => Expr::Symbol(SymbolId::new(format!(
            "#a{}",
            atoms.iter().position(|p| p == e).unwrap_or_else(|| {
                atoms.push(e.clone());
                atoms.len() - 1
            })
        ))),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| abstract_atoms(x, atoms)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| abstract_atoms(x, atoms)).collect()),
        Expr::Pow(b, p) => Expr::pow(abstract_atoms(b, atoms), abstract_atoms(p, atoms)),
        _ => e.clone(),
    }
}
