//! Algebraic `eval_where` routes:
//! - Case B: Homogeneous degree-0 dehomogenization (plus parametric linear via `ratio`).
//! - Case C: Underdetermined linear ratio combination (`ratio`).
//! - Case D: Vieta symmetric polynomial evaluation (`vieta`).

#![forbid(unsafe_code)]

#[path = "eval_where_v43_ratio.rs"]
mod ratio;
#[path = "eval_where_v43_vieta.rs"]
mod vieta;

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, MethodId, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::{Monomial, MultiPoly};

use super::super::deriv_eval_v43::eval_closed_with_abs;
use super::super::eval_point::substitute_many;
use super::super::poly_extract::rat_expr;
use super::{eval_target_at, finalize_values, flatten_cond, guard_holds, push_unique_val};

pub(super) use ratio::try_solve_linear_ratio;
pub(super) use vieta::try_solve_vieta;

/// Case B: Parametric linear ratio or homogeneous degree-0 ratio systems.
pub(super) fn try_solve_homogeneous(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    if eqs.is_empty() || eqs.len() > 4 {
        return Ok(None);
    }
    if let Some(res) = ratio::try_parametric_linear_2x2(input, target, &eqs, &guards)? {
        return Ok(Some(res));
    }
    try_dehomogenize(input, target, &eqs, &guards)
}

fn try_dehomogenize(
    input: &Expr,
    target: &Expr,
    eqs: &[Expr],
    guards: &[Expr],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let vars = collect_expr_vars(target, eqs, guards);
    if !(2..=4).contains(&vars.len()) || !target_is_homog_deg0(target, &vars)? {
        return Ok(None);
    }
    let Some(cleared) = clear_homog_eqs(eqs, &vars)? else {
        return Ok(None);
    };
    if !guards_are_homog(guards, &vars)? {
        return Ok(None);
    }
    let has_order = guards
        .iter()
        .any(|g| !matches!(g, Expr::Rel(RelOp::Neq, _, _)));
    let Some(pivot) = pick_homog_pivot(&vars, guards, has_order) else {
        return Ok(None);
    };
    let one = MultiPoly::one();
    let rem: Vec<SymbolId> = vars.iter().filter(|v| *v != &pivot).cloned().collect();
    let sub_eqs: Vec<(MultiPoly, MultiPoly)> = cleared
        .iter()
        .map(|(n, d)| {
            Ok((
                n.substitute_var(&pivot, &one)?,
                d.substitute_var(&pivot, &one)?,
            ))
        })
        .collect::<Result<Vec<_>, Unsupported>>()?;
    let Some(raw_envs) = solve_small_poly_system(&sub_eqs, &rem)? else {
        return Ok(None);
    };
    let mut vals = Vec::new();
    for mut env in raw_envs {
        env.insert(pivot.clone(), Expr::int(1));
        if all_denoms_nonzero(&cleared, &env)?
            && guards.iter().all(|g| guard_holds(g, &env) == Some(true))
            && let Some(val) = eval_target_at(target, &env)?
        {
            push_unique_val(&mut vals, val);
        }
    }
    Ok(finalize_values(input, MethodId::PolyStandard, vals, None))
}

fn clear_homog_eqs(
    eqs: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<Vec<(MultiPoly, MultiPoly)>>, Unsupported> {
    let mut out = Vec::with_capacity(eqs.len());
    for eq in eqs {
        let Some((num, den)) = eq_rational_diff(eq)? else {
            return Ok(None);
        };
        if homog_degree(&num, vars).is_none() || homog_degree(&den, vars).is_none() {
            return Ok(None);
        }
        out.push((num, den));
    }
    Ok(Some(out))
}

fn guards_are_homog(guards: &[Expr], vars: &[SymbolId]) -> Result<bool, Unsupported> {
    for g in guards {
        let Some((gn, gd)) = eq_rational_diff(g)? else {
            return Ok(false);
        };
        if homog_degree(&gn, vars).is_none() || homog_degree(&gd, vars).is_none() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn solve_small_poly_system(
    eqs: &[(MultiPoly, MultiPoly)],
    vars: &[SymbolId],
) -> Result<Option<Vec<BTreeMap<SymbolId, Expr>>>, Unsupported> {
    if vars.len() == 1 && eqs.len() == 1 {
        let roots = solve_univar_poly(&eqs[0].0, &vars[0])?;
        return Ok(roots.map(|rs| {
            rs.into_iter()
                .map(|r| BTreeMap::from([(vars[0].clone(), r)]))
                .collect()
        }));
    }
    if vars.len() == 2 && eqs.len() == 2 {
        return solve_2var_poly_pair(&eqs[0].0, &eqs[1].0, &vars[0], &vars[1]);
    }
    Ok(None)
}

fn solve_2var_poly_pair(
    p1: &MultiPoly,
    p2: &MultiPoly,
    v0: &SymbolId,
    v1: &SymbolId,
) -> Result<Option<Vec<BTreeMap<SymbolId, Expr>>>, Unsupported> {
    let pairs = [
        (p1, p2, v0, v1),
        (p1, p2, v1, v0),
        (p2, p1, v0, v1),
        (p2, p1, v1, v0),
    ];
    for (lin_p, other_p, elim, keep) in pairs {
        if lin_p.degree_in(elim) != 1 {
            continue;
        }
        let coeffs = lin_p.coeffs_in(elim);
        let Some(a_const) = coeffs.get(&1).and_then(MultiPoly::as_constant) else {
            continue;
        };
        if a_const.is_zero() {
            continue;
        }
        let b_poly = coeffs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
        let inv = a_const
            .neg_val()
            .checked_recip()
            .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
        let elim_expr = b_poly.checked_scale(&inv)?;
        let reduced = other_p.substitute_var(elim, &elim_expr)?;
        let Some(keep_roots) = solve_univar_poly(&reduced, keep)? else {
            continue;
        };
        let mut envs = Vec::new();
        for kr in keep_roots {
            let e_sub = substitute_many(
                &elim_expr.to_expr(),
                &BTreeMap::from([(keep.clone(), kr.clone())]),
            );
            let e_val = eval_closed_with_abs(&e_sub)?;
            envs.push(BTreeMap::from([(keep.clone(), kr), (elim.clone(), e_val)]));
        }
        return Ok(Some(envs));
    }
    Ok(None)
}

pub(super) fn mono_to_poly(
    mono: &Monomial,
    u: &SymbolId,
    v: &SymbolId,
    coeff: &Rat,
) -> Result<MultiPoly, Unsupported> {
    let mut p = MultiPoly::constant(coeff.clone());
    for (sym, &exp) in mono {
        if sym != u && sym != v {
            p = p.checked_mul(&MultiPoly::var(sym.clone()).checked_pow(exp)?)?;
        }
    }
    Ok(p)
}

pub(super) fn is_var_guarded_nonzero(var: &SymbolId, guards: &[Expr]) -> bool {
    guards.iter().any(|g| {
        let Expr::Rel(op, l, r) = g else {
            return false;
        };
        let z = |e: &Expr| matches!(e, Expr::Int(i) if i.is_zero());
        matches!(op, RelOp::Gt | RelOp::Lt | RelOp::Neq)
            && ((matches!(l.as_ref(), Expr::Symbol(s) if s == var) && z(r))
                || (matches!(r.as_ref(), Expr::Symbol(s) if s == var) && z(l)))
    })
}

fn is_var_guarded_positive(var: &SymbolId, guards: &[Expr]) -> bool {
    guards.iter().any(|g| {
        let Expr::Rel(op, l, r) = g else {
            return false;
        };
        let z = |e: &Expr| matches!(e, Expr::Int(i) if i.is_zero());
        (*op == RelOp::Gt && matches!(l.as_ref(), Expr::Symbol(s) if s == var) && z(r))
            || (*op == RelOp::Lt && z(l) && matches!(r.as_ref(), Expr::Symbol(s) if s == var))
    })
}

fn pick_homog_pivot(vars: &[SymbolId], guards: &[Expr], need_pos: bool) -> Option<SymbolId> {
    if need_pos {
        vars.iter()
            .find(|v| is_var_guarded_positive(v, guards))
            .cloned()
    } else {
        vars.iter()
            .find(|v| is_var_guarded_nonzero(v, guards))
            .cloned()
    }
}

fn collect_expr_vars(target: &Expr, eqs: &[Expr], guards: &[Expr]) -> Vec<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_non_tuple_syms(target, &mut syms);
    for e in eqs.iter().chain(guards) {
        syms.extend(e.free_symbols());
    }
    syms.into_iter().collect()
}

fn collect_non_tuple_syms(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "tuple_expr"
    {
        for a in args {
            collect_non_tuple_syms(a, out);
        }
    } else {
        out.extend(expr.free_symbols());
    }
}

fn target_is_homog_deg0(target: &Expr, vars: &[SymbolId]) -> Result<bool, Unsupported> {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
        && name.as_str() == "tuple_expr"
    {
        for a in args {
            if !target_is_homog_deg0(a, vars)? {
                return Ok(false);
            }
        }
        return Ok(!args.is_empty());
    }
    let Some((n, d)) = extract_multivar_rational(target)? else {
        return Ok(false);
    };
    Ok(matches!(
        (homog_degree(&n, vars), homog_degree(&d, vars)),
        (Some(dn), Some(dd)) if dn == dd
    ))
}

pub(super) fn homog_degree(poly: &MultiPoly, vars: &[SymbolId]) -> Option<u32> {
    if poly.is_zero() {
        return Some(0);
    }
    let mut deg = None;
    for mono in poly.terms().keys() {
        let mut sum = 0u32;
        for (s, &e) in mono {
            if !vars.contains(s) {
                return None;
            }
            sum = sum.checked_add(e)?;
        }
        match deg {
            None => deg = Some(sum),
            Some(prev) if prev != sum => return None,
            _ => {}
        }
    }
    deg
}

pub(super) fn eq_rational_diff(rel: &Expr) -> Result<Option<(MultiPoly, MultiPoly)>, Unsupported> {
    let Expr::Rel(_, l, r) = rel else {
        return Ok(None);
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    extract_multivar_rational(&diff)
}

fn all_denoms_nonzero(
    cleared: &[(MultiPoly, MultiPoly)],
    env: &BTreeMap<SymbolId, Expr>,
) -> Result<bool, Unsupported> {
    for (_, den) in cleared {
        let val = eval_closed_with_abs(&substitute_many(&den.to_expr(), env))?;
        if QuadSurd::try_from_expr(&val)?.is_none_or(|s| s.is_zero()) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn solve_univar_poly(poly: &MultiPoly, var: &SymbolId) -> Result<Option<Vec<Expr>>, Unsupported> {
    let deg = poly.degree_in(var);
    if deg == 0 || deg > 2 {
        return Ok(None);
    }
    let coeffs = poly.coeffs_in(var);
    let c0 = poly_rat(coeffs.get(&0))?;
    let c1 = poly_rat(coeffs.get(&1))?;
    if deg == 1 {
        let r = c0
            .neg_val()
            .checked_div(&c1)
            .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
        return Ok(Some(vec![rat_expr(&r)]));
    }
    let c2 = poly_rat(coeffs.get(&2))?;
    let disc = c1
        .checked_mul(&c1)
        .and_then(|b2| {
            c2.checked_mul(&c0)
                .and_then(|ac| ac.checked_mul(&Rat::from_i64(4)))
                .and_then(|ac4| b2.checked_sub(&ac4))
        })
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    if disc.is_negative() {
        return Ok(Some(Vec::new()));
    }
    let two_a = QuadSurd::from_rat(
        &c2.checked_mul(&Rat::from_i64(2))
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?,
    );
    let neg_b = QuadSurd::from_rat(&c1.neg_val());
    let sd = QuadSurd::from_sqrt_rat(&disc)?;
    if sd.is_zero() {
        return Ok(Some(vec![neg_b.checked_div(&two_a)?.to_expr()]));
    }
    Ok(Some(vec![
        neg_b.checked_sub(&sd)?.checked_div(&two_a)?.to_expr(),
        neg_b.checked_add(&sd)?.checked_div(&two_a)?.to_expr(),
    ]))
}

pub(super) fn poly_rat(p: Option<&MultiPoly>) -> Result<Rat, Unsupported> {
    match p {
        None => Ok(Rat::zero()),
        Some(poly) if poly.is_zero() => Ok(Rat::zero()),
        Some(poly) => poly
            .as_constant()
            .cloned()
            .ok_or(Unsupported::OutOfScope("non_constant_coeff")),
    }
}
