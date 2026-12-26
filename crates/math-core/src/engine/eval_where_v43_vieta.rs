//! Case D: Vieta symmetric polynomial evaluation for `eval_where`.
//!
//! Handles both explicit `(u + v = s, u * v = p)` systems (including sign
//! resolution for `abs(u)` / `abs(v)` when `p > 0`) and quadratic-root
//! targets (`x_1^2 + x_2^2` given `a*x^2 + b*x + c = 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MethodId, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::{Monomial, MultiPoly};

use super::super::super::deriv_eval_v43::eval_closed_with_abs;
use super::super::super::eval_point::substitute_many;
use super::super::super::poly_extract::rat_expr;
use super::super::{
    eval_target_at, finalize_expr_solution, finalize_values, flatten_cond, guard_holds,
    push_unique_val,
};
use super::{eq_rational_diff, mono_to_poly, poly_rat};

/// Solves Vieta symmetric polynomial `eval_where` targets.
pub(crate) fn try_solve_vieta(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    let Some((u, v, s_expr, p_expr)) = extract_vieta_spec(target, &eqs)? else {
        return Ok(None);
    };
    if let (Some(sr), Some(pr)) = (
        QuadSurd::try_from_expr(&s_expr)?,
        QuadSurd::try_from_expr(&p_expr)?,
    ) && sr.b().is_zero()
        && pr.b().is_zero()
    {
        return solve_numeric_vieta(
            input,
            target,
            &u,
            &v,
            sr.a(),
            pr.a(),
            &s_expr,
            &p_expr,
            &guards,
        );
    }
    if guards.is_empty()
        && let Some(val) = eval_vieta_sym_poly(target, &u, &v, &s_expr, &p_expr)?
    {
        return Ok(finalize_expr_solution(
            input,
            MethodId::QuadraticVieta,
            val,
            None,
        ));
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn solve_numeric_vieta(
    input: &Expr,
    target: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    s: &Rat,
    p: &Rat,
    s_expr: &Expr,
    p_expr: &Expr,
    guards: &[Expr],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let disc = s
        .checked_mul(s)
        .and_then(|s2| {
            p.checked_mul(&Rat::from_i64(4))
                .and_then(|p4| s2.checked_sub(&p4))
        })
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    if disc.is_negative() {
        return Ok(None);
    }
    let resolved = resolve_vieta_abs(target, u, v, s, p);
    if guards.is_empty()
        && let Some(val) = eval_vieta_sym_poly(&resolved, u, v, s_expr, p_expr)?
    {
        return Ok(finalize_expr_solution(
            input,
            MethodId::QuadraticVieta,
            val,
            None,
        ));
    }
    let half = QuadSurd::from_rat(&Rat::from_i64(2));
    let sd = QuadSurd::from_sqrt_rat(&disc)?;
    let r1 = QuadSurd::from_rat(s)
        .checked_add(&sd)?
        .checked_div(&half)?
        .to_expr();
    let r2 = QuadSurd::from_rat(s)
        .checked_sub(&sd)?
        .checked_div(&half)?
        .to_expr();
    let mut vals = Vec::new();
    for (a, b) in [(&r1, &r2), (&r2, &r1)] {
        let env = BTreeMap::from([(u.clone(), a.clone()), (v.clone(), b.clone())]);
        if guards.iter().all(|g| guard_holds(g, &env) == Some(true))
            && let Some(val) = eval_target_at(&resolved, &env)?
        {
            push_unique_val(&mut vals, val);
        }
    }
    Ok(finalize_values(input, MethodId::QuadraticVieta, vals, None))
}

fn extract_vieta_spec(
    target: &Expr,
    eqs: &[Expr],
) -> Result<Option<(SymbolId, SymbolId, Expr, Expr)>, Unsupported> {
    if eqs.len() == 2 {
        return extract_vieta_pair(&eqs[0], &eqs[1]);
    }
    if eqs.len() != 1 {
        return Ok(None);
    }
    let t_syms: Vec<SymbolId> = target.free_symbols().into_iter().collect();
    let c_syms: Vec<SymbolId> = eqs[0].free_symbols().into_iter().collect();
    if t_syms.len() != 2 || c_syms.len() != 1 {
        return Ok(None);
    }
    let x = &c_syms[0];
    let x1 = SymbolId::new(format!("{}_1", x.as_str()));
    let x2 = SymbolId::new(format!("{}_2", x.as_str()));
    if !t_syms.contains(&x1) || !t_syms.contains(&x2) {
        return Ok(None);
    }
    let Some((num, den)) = eq_rational_diff(&eqs[0])? else {
        return Ok(None);
    };
    if den.as_constant().is_none() || num.degree_in(x) != 2 {
        return Ok(None);
    }
    let coeffs = num.coeffs_in(x);
    let a = poly_rat(coeffs.get(&2))?;
    let b = poly_rat(coeffs.get(&1))?;
    let c = poly_rat(coeffs.get(&0))?;
    if a.is_zero() {
        return Ok(None);
    }
    let (Ok(sv), Ok(pv)) = (b.neg_val().checked_div(&a), c.checked_div(&a)) else {
        return Ok(None);
    };
    Ok(Some((x1, x2, rat_expr(&sv), rat_expr(&pv))))
}

fn extract_vieta_pair(
    e1: &Expr,
    e2: &Expr,
) -> Result<Option<(SymbolId, SymbolId, Expr, Expr)>, Unsupported> {
    for (sum_eq, prod_eq) in [(e1, e2), (e2, e1)] {
        if let Some((u, v, s)) = match_sum_eq(sum_eq)?
            && let Some(p) = match_prod_eq(prod_eq, &u, &v)?
        {
            return Ok(Some((u, v, s, p)));
        }
    }
    Ok(None)
}

fn match_sum_eq(eq: &Expr) -> Result<Option<(SymbolId, SymbolId, Expr)>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    for (side, other) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Some(p) = MultiPoly::from_expr(side)? else {
            continue;
        };
        if p.terms().len() != 2 {
            continue;
        }
        let items: Vec<(&Monomial, &Rat)> = p.terms().iter().collect();
        let unit_vars = items
            .iter()
            .all(|(m, c)| m.len() == 1 && m.values().next() == Some(&1) && c.is_one());
        if unit_vars
            && let (Some(u), Some(v)) = (items[0].0.keys().next(), items[1].0.keys().next())
            && !other.free_symbols().contains(u)
            && !other.free_symbols().contains(v)
        {
            return Ok(Some((u.clone(), v.clone(), canon(other)?)));
        }
    }
    Ok(None)
}

fn match_prod_eq(eq: &Expr, u: &SymbolId, v: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return Ok(None);
    };
    let target_mono = BTreeMap::from([(u.clone(), 1u32), (v.clone(), 1u32)]);
    for (side, other) in [(l.as_ref(), r.as_ref()), (r.as_ref(), l.as_ref())] {
        let Some(p) = MultiPoly::from_expr(side)? else {
            continue;
        };
        if p.terms().len() == 1
            && p.terms().get(&target_mono).is_some_and(Rat::is_one)
            && !other.free_symbols().contains(u)
            && !other.free_symbols().contains(v)
        {
            return Ok(Some(canon(other)?));
        }
    }
    Ok(None)
}

fn resolve_vieta_abs(expr: &Expr, u: &SymbolId, v: &SymbolId, s: &Rat, p: &Rat) -> Expr {
    if !p.is_positive() || s.is_zero() {
        return expr.clone();
    }
    rewrite_abs_vars(expr, u, v, s.is_negative())
}

fn rewrite_abs_vars(expr: &Expr, u: &SymbolId, v: &SymbolId, neg: bool) -> Expr {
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
            Expr::func(FuncKind::Abs, vec![rewrite_abs_vars(&args[0], u, v, neg)])
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| rewrite_abs_vars(x, u, v, neg)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| rewrite_abs_vars(x, u, v, neg)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            rewrite_abs_vars(b, u, v, neg),
            rewrite_abs_vars(e, u, v, neg),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| rewrite_abs_vars(x, u, v, neg)).collect(),
        ),
        other => other.clone(),
    }
}

fn eval_vieta_sym_poly(
    target: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    s_expr: &Expr,
    p_expr: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let Some((num, den)) = extract_multivar_rational(target)? else {
        return Ok(None);
    };
    let e1 = SymbolId::new("__e1");
    let e2 = SymbolId::new("__e2");
    let (Some(sn), Some(sd)) = (
        sym_reduce_2var(&num, u, v, &e1, &e2)?,
        sym_reduce_2var(&den, u, v, &e1, &e2)?,
    ) else {
        return Ok(None);
    };
    let map = BTreeMap::from([(e1, s_expr.clone()), (e2, p_expr.clone())]);
    let n_val = eval_closed_with_abs(&substitute_many(&sn.to_expr(), &map))?;
    let d_val = eval_closed_with_abs(&substitute_many(&sd.to_expr(), &map))?;
    if QuadSurd::try_from_expr(&d_val)?.is_some_and(|z| z.is_zero()) {
        return Ok(None);
    }
    let raw = Expr::mul(vec![n_val, Expr::pow(d_val, Expr::int(-1))]);
    Ok(Some(eval_closed_with_abs(&raw)?))
}

fn sym_reduce_2var(
    poly: &MultiPoly,
    u: &SymbolId,
    v: &SymbolId,
    e1: &SymbolId,
    e2: &SymbolId,
) -> Result<Option<MultiPoly>, Unsupported> {
    let s_poly = MultiPoly::var(u.clone()).checked_add(&MultiPoly::var(v.clone()))?;
    let p_poly = MultiPoly::var(u.clone()).checked_mul(&MultiPoly::var(v.clone()))?;
    let e1_poly = MultiPoly::var(e1.clone());
    let e2_poly = MultiPoly::var(e2.clone());
    let mut rem = poly.clone();
    let mut out = MultiPoly::zero();
    for _ in 0..128 {
        if rem.is_zero() {
            return Ok(Some(out));
        }
        let Some((mono, coeff)) = rem
            .terms()
            .iter()
            .max_by_key(|(m, _)| {
                (
                    m.get(u).copied().unwrap_or(0),
                    m.get(v).copied().unwrap_or(0),
                )
            })
            .map(|(m, c)| (m.clone(), c.clone()))
        else {
            return Ok(None);
        };
        let i = mono.get(u).copied().unwrap_or(0);
        let j = mono.get(v).copied().unwrap_or(0);
        if i < j {
            return Ok(None);
        }
        let coeff_poly = mono_to_poly(&mono, u, v, &coeff)?;
        let sub = coeff_poly
            .checked_mul(&s_poly.checked_pow(i - j)?)?
            .checked_mul(&p_poly.checked_pow(j)?)?;
        let add = coeff_poly
            .checked_mul(&e1_poly.checked_pow(i - j)?)?
            .checked_mul(&e2_poly.checked_pow(j)?)?;
        rem = rem.checked_sub(&sub)?;
        out = out.checked_add(&add)?;
    }
    Ok(None)
}
