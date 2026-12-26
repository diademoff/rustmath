//! Independent TCB verification for Case D (Vieta symmetric polynomials and
//! quadratic-root `eval_where` targets).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::{Monomial, MultiPoly};

use super::super::{
    ClaimedValues, claimed_matches_vals, eval_const_tcb, eval_target_tcb, flatten_cond_tcb,
    guard_holds_tcb, push_unique_tcb, quad_surd_const_tcb, rat_to_expr_tcb, sub_map_tcb,
    val_equiv_tcb,
};
use super::{eq_diff_rat_tcb, mono_to_poly_tcb, poly_rat_tcb};

/// Independently verifies Case D Vieta `eval_where` claims.
pub(super) fn check_vieta(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    let (eqs, guards) = flatten_cond_tcb(cond);
    let Some((u, v, s_expr, p_expr)) = extract_vieta_tcb(target, &eqs) else {
        return false;
    };
    if let (Some(sr), Some(pr)) = (quad_surd_const_tcb(&s_expr), quad_surd_const_tcb(&p_expr))
        && sr.b().is_zero()
        && pr.b().is_zero()
    {
        return verify_numeric_vieta(
            target,
            &u,
            &v,
            sr.a(),
            pr.a(),
            &s_expr,
            &p_expr,
            &guards,
            claimed,
        );
    }
    if guards.is_empty()
        && let ClaimedValues::Single(ans) = claimed
        && let Some(expected) = eval_sym_poly_tcb(target, &u, &v, &s_expr, &p_expr)
    {
        return val_equiv_tcb(&expected, ans);
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn verify_numeric_vieta(
    target: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    s: &Rat,
    p: &Rat,
    s_expr: &Expr,
    p_expr: &Expr,
    guards: &[Expr],
    claimed: &ClaimedValues<'_>,
) -> bool {
    let Some(disc) = s.checked_mul(s).ok().and_then(|s2| {
        p.checked_mul(&Rat::from_i64(4))
            .ok()
            .and_then(|p4| s2.checked_sub(&p4).ok())
    }) else {
        return false;
    };
    if disc.is_negative() {
        return false;
    }
    let resolved = resolve_abs_tcb(target, u, v, s, p);
    if guards.is_empty()
        && let ClaimedValues::Single(ans) = claimed
        && let Some(expected) = eval_sym_poly_tcb(&resolved, u, v, s_expr, p_expr)
    {
        return val_equiv_tcb(&expected, ans);
    }
    let Some((e1, e2)) = vieta_quad_roots_tcb(s, &disc) else {
        return false;
    };
    let mut expected = Vec::new();
    for (a, b) in [(&e1, &e2), (&e2, &e1)] {
        let env = BTreeMap::from([(u.clone(), a.clone()), (v.clone(), b.clone())]);
        if guards
            .iter()
            .all(|g| guard_holds_tcb(g, &env) == Some(true))
            && let Some(val) = eval_target_tcb(&resolved, &env)
        {
            push_unique_tcb(&mut expected, val);
        }
    }
    claimed_matches_vals(claimed, &expected)
}

fn vieta_quad_roots_tcb(s: &Rat, disc: &Rat) -> Option<(Expr, Expr)> {
    let half = QuadSurd::from_rat(&Rat::from_i64(2));
    let sd = QuadSurd::from_sqrt_rat(disc).ok()?;
    let r1 = QuadSurd::from_rat(s)
        .checked_add(&sd)
        .ok()?
        .checked_div(&half)
        .ok()?;
    let r2 = QuadSurd::from_rat(s)
        .checked_sub(&sd)
        .ok()?
        .checked_div(&half)
        .ok()?;
    Some((r1.to_expr(), r2.to_expr()))
}

fn extract_vieta_tcb(target: &Expr, eqs: &[Expr]) -> Option<(SymbolId, SymbolId, Expr, Expr)> {
    if eqs.len() == 2 {
        return extract_pair_tcb(&eqs[0], &eqs[1]);
    }
    if eqs.len() != 1 {
        return None;
    }
    let t_syms: Vec<SymbolId> = target.free_symbols().into_iter().collect();
    let c_syms: Vec<SymbolId> = eqs[0].free_symbols().into_iter().collect();
    if t_syms.len() != 2 || c_syms.len() != 1 {
        return None;
    }
    let x = &c_syms[0];
    let x1 = SymbolId::new(format!("{}_1", x.as_str()));
    let x2 = SymbolId::new(format!("{}_2", x.as_str()));
    if !t_syms.contains(&x1) || !t_syms.contains(&x2) {
        return None;
    }
    let (num, den) = eq_diff_rat_tcb(&eqs[0])?;
    if den.as_constant().is_none() || num.degree_in(x) != 2 {
        return None;
    }
    let coeffs = num.coeffs_in(x);
    let (a, b, c) = (
        poly_rat_tcb(coeffs.get(&2))?,
        poly_rat_tcb(coeffs.get(&1))?,
        poly_rat_tcb(coeffs.get(&0))?,
    );
    if a.is_zero() {
        return None;
    }
    let s = b.neg_val().checked_div(&a).ok()?;
    let p = c.checked_div(&a).ok()?;
    Some((x1, x2, rat_to_expr_tcb(&s), rat_to_expr_tcb(&p)))
}

fn extract_pair_tcb(e1: &Expr, e2: &Expr) -> Option<(SymbolId, SymbolId, Expr, Expr)> {
    for (se, pe) in [(e1, e2), (e2, e1)] {
        if let Some((u, v, s)) = match_sum_tcb(se)
            && let Some(p) = match_prod_tcb(pe, &u, &v)
        {
            return Some((u, v, s, p));
        }
    }
    None
}

fn match_sum_tcb(eq: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    for (side, other) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Ok(Some(p)) = MultiPoly::from_expr(side) else {
            continue;
        };
        if p.terms().len() != 2 {
            continue;
        }
        let items: Vec<(&Monomial, &Rat)> = p.terms().iter().collect();
        let unit = items
            .iter()
            .all(|(m, c)| m.len() == 1 && m.values().next() == Some(&1) && c.is_one());
        if unit
            && let (Some(u), Some(v)) = (items[0].0.keys().next(), items[1].0.keys().next())
            && !other.free_symbols().contains(u)
            && !other.free_symbols().contains(v)
        {
            return Some((u.clone(), v.clone(), eval_const_tcb(other)));
        }
    }
    None
}

fn match_prod_tcb(eq: &Expr, u: &SymbolId, v: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let mono = BTreeMap::from([(u.clone(), 1u32), (v.clone(), 1u32)]);
    for (side, other) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Ok(Some(p)) = MultiPoly::from_expr(side) else {
            continue;
        };
        if p.terms().len() == 1
            && p.terms().get(&mono).is_some_and(Rat::is_one)
            && !other.free_symbols().contains(u)
            && !other.free_symbols().contains(v)
        {
            return Some(eval_const_tcb(other));
        }
    }
    None
}

fn resolve_abs_tcb(expr: &Expr, u: &SymbolId, v: &SymbolId, s: &Rat, p: &Rat) -> Expr {
    if !p.is_positive() || s.is_zero() {
        return expr.clone();
    }
    rewrite_abs_tcb(expr, u, v, s.is_negative())
}

fn rewrite_abs_tcb(expr: &Expr, u: &SymbolId, v: &SymbolId, neg: bool) -> Expr {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            if let Expr::Symbol(sym) = &args[0]
                && (sym == u || sym == v)
            {
                return if neg {
                    Expr::mul(vec![Expr::int(-1), args[0].clone()])
                } else {
                    args[0].clone()
                };
            }
            Expr::func(FuncKind::Abs, vec![rewrite_abs_tcb(&args[0], u, v, neg)])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rewrite_abs_tcb(x, u, v, neg)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rewrite_abs_tcb(x, u, v, neg)).collect()),
        Expr::Pow(b, e) => Expr::pow(rewrite_abs_tcb(b, u, v, neg), rewrite_abs_tcb(e, u, v, neg)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| rewrite_abs_tcb(x, u, v, neg)).collect(),
        ),
        other => other.clone(),
    }
}

fn eval_sym_poly_tcb(
    target: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    s_expr: &Expr,
    p_expr: &Expr,
) -> Option<Expr> {
    let (num, den) = extract_multivar_rational(target).ok()??;
    let (e1, e2) = (SymbolId::new("__tcb_e1"), SymbolId::new("__tcb_e2"));
    let sn = sym_reduce_tcb(&num, u, v, &e1, &e2)?;
    let sd = sym_reduce_tcb(&den, u, v, &e1, &e2)?;
    let map = BTreeMap::from([(e1, s_expr.clone()), (e2, p_expr.clone())]);
    let nv = eval_const_tcb(&sub_map_tcb(&sn.to_expr(), &map));
    let dv = eval_const_tcb(&sub_map_tcb(&sd.to_expr(), &map));
    if quad_surd_const_tcb(&dv).is_some_and(|z| z.is_zero()) {
        return None;
    }
    Some(eval_const_tcb(&Expr::mul(vec![
        nv,
        Expr::pow(dv, Expr::int(-1)),
    ])))
}

fn sym_reduce_tcb(
    poly: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
    e1: &SymbolId,
    e2: &SymbolId,
) -> Option<MultiPoly> {
    let s_poly = MultiPoly::var(u.clone())
        .checked_add(&MultiPoly::var(v.clone()))
        .ok()?;
    let p_poly = MultiPoly::var(u.clone())
        .checked_mul(&MultiPoly::var(v.clone()))
        .ok()?;
    let (e1p, e2p) = (MultiPoly::var(e1.clone()), MultiPoly::var(e2.clone()));
    let (mut rem, mut out) = (poly.clone(), MultiPoly::zero());
    for _ in 0..128 {
        if rem.is_zero() {
            return Some(out);
        }
        let (mono, coeff) = rem
            .terms()
            .iter()
            .max_by_key(|(m, _)| {
                (
                    m.get(u).copied().unwrap_or(0),
                    m.get(v).copied().unwrap_or(0),
                )
            })
            .map(|(m, c)| (m.clone(), c.clone()))?;
        let (i, j) = (
            mono.get(u).copied().unwrap_or(0),
            mono.get(v).copied().unwrap_or(0),
        );
        if i < j {
            return None;
        }
        let cp = mono_to_poly_tcb(&mono, u, v, &coeff)?;
        let sub = cp
            .checked_mul(&s_poly.checked_pow(i - j).ok()?)
            .ok()?
            .checked_mul(&p_poly.checked_pow(j).ok()?)
            .ok()?;
        let add = cp
            .checked_mul(&e1p.checked_pow(i - j).ok()?)
            .ok()?
            .checked_mul(&e2p.checked_pow(j).ok()?)
            .ok()?;
        rem = rem.checked_sub(&sub).ok()?;
        out = out.checked_add(&add).ok()?;
    }
    None
}
