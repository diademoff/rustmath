//! Independent TCB verification for algebraic `eval_where` routes:
//! - Case B2: Homogeneous degree-0 dehomogenization.
//! - Case B1 & Case C: Parametric & underdetermined linear ratio (`ratio_verify`).
//! - Case D: Vieta symmetric polynomial evaluation (`vieta_verify`).

#![forbid(unsafe_code)]

#[path = "eval_where_v43_verify_ratio.rs"]
mod ratio_verify;
#[path = "eval_where_v43_verify_vieta.rs"]
mod vieta_verify;

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::{Monomial, MultiPoly};

use super::{
    ClaimedValues, claimed_matches_vals, eval_const_tcb, eval_target_tcb, flatten_cond_tcb,
    guard_holds_tcb, push_unique_tcb, quad_surd_const_tcb, rat_to_expr_tcb, sub_map_tcb,
};

/// Independently verifies Case B, Case C, or Case D `eval_where` claims.
pub(super) fn check(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    vieta_verify::check_vieta(target, cond, claimed)
        || ratio_verify::check_linear_ratio_tcb(target, cond, claimed)
        || ratio_verify::check_parametric_linear_tcb(target, cond, claimed)
        || check_homogeneous_tcb(target, cond, claimed)
}

fn check_homogeneous_tcb(target: &Expr, cond: &Expr, claimed: &ClaimedValues<'_>) -> bool {
    let (eqs, guards) = flatten_cond_tcb(cond);
    let vars = collect_vars_tcb(target, &eqs, &guards);
    if eqs.is_empty() || !(2..=4).contains(&vars.len()) || !target_homog0_tcb(target, &vars) {
        return false;
    }
    let Some(cleared) = clear_homog_tcb(&eqs, &vars) else {
        return false;
    };
    if !guards_homog_tcb(&guards, &vars) {
        return false;
    }
    let need_pos = guards
        .iter()
        .any(|g| !matches!(g, Expr::Rel(RelOp::Neq, _, _)));
    let Some(pivot) = pick_pivot_tcb(&vars, &guards, need_pos) else {
        return false;
    };
    let one = MultiPoly::one();
    let rem: Vec<SymbolId> = vars.iter().filter(|v| *v != &pivot).cloned().collect();
    let Ok(sub_eqs) = cleared
        .iter()
        .map(|(n, _)| n.substitute_var(&pivot, &one))
        .collect::<Result<Vec<_>, _>>()
    else {
        return false;
    };
    let Some(envs) = solve_small_poly_tcb(&sub_eqs, &rem) else {
        return false;
    };
    let mut expected = Vec::new();
    for mut env in envs {
        env.insert(pivot.clone(), Expr::int(1));
        if denoms_nonzero_tcb(&cleared, &env)
            && guards
                .iter()
                .all(|g| guard_holds_tcb(g, &env) == Some(true))
            && let Some(val) = eval_target_tcb(target, &env)
        {
            push_unique_tcb(&mut expected, val);
        }
    }
    claimed_matches_vals(claimed, &expected)
}

fn solve_small_poly_tcb(
    eqs: &[MultiPoly],
    vars: &[SymbolId],
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
    if vars.len() == 1 && eqs.len() == 1 {
        return solve_univar_poly_tcb(&eqs[0], &vars[0]).map(|rs| {
            rs.into_iter()
                .map(|r| BTreeMap::from([(vars[0].clone(), r)]))
                .collect()
        });
    }
    if vars.len() == 2 && eqs.len() == 2 {
        return solve_2var_poly_tcb(&eqs[0], &eqs[1], &vars[0], &vars[1]);
    }
    None
}

fn solve_2var_poly_tcb(
    p1: &MultiPoly,
    p2: &MultiPoly,
    v0: &SymbolId,
    v1: &SymbolId,
) -> Option<Vec<BTreeMap<SymbolId, Expr>>> {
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
        let elim_expr = b_poly
            .checked_scale(&a_const.neg_val().checked_recip().ok()?)
            .ok()?;
        let reduced = other_p.substitute_var(elim, &elim_expr).ok()?;
        let Some(keep_roots) = solve_univar_poly_tcb(&reduced, keep) else {
            continue;
        };
        let mut envs = Vec::new();
        for kr in keep_roots {
            let e_val = eval_const_tcb(&sub_map_tcb(
                &elim_expr.to_expr(),
                &BTreeMap::from([(keep.clone(), kr.clone())]),
            ));
            envs.push(BTreeMap::from([(keep.clone(), kr), (elim.clone(), e_val)]));
        }
        return Some(envs);
    }
    None
}

fn solve_univar_poly_tcb(poly: &MultiPoly, var: &SymbolId) -> Option<Vec<Expr>> {
    let deg = poly.degree_in(var);
    if deg == 0 || deg > 2 {
        return None;
    }
    let coeffs = poly.coeffs_in(var);
    let c0 = poly_rat_tcb(coeffs.get(&0))?;
    let c1 = poly_rat_tcb(coeffs.get(&1))?;
    if deg == 1 {
        return Some(vec![rat_to_expr_tcb(&c0.neg_val().checked_div(&c1).ok()?)]);
    }
    let c2 = poly_rat_tcb(coeffs.get(&2))?;
    let disc = c1
        .checked_mul(&c1)
        .ok()?
        .checked_sub(
            &c2.checked_mul(&c0)
                .ok()?
                .checked_mul(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    if disc.is_negative() {
        return Some(Vec::new());
    }
    let two_a = QuadSurd::from_rat(&c2.checked_mul(&Rat::from_i64(2)).ok()?);
    let neg_b = QuadSurd::from_rat(&c1.neg_val());
    let sd = QuadSurd::from_sqrt_rat(&disc).ok()?;
    if sd.is_zero() {
        return Some(vec![neg_b.checked_div(&two_a).ok()?.to_expr()]);
    }
    Some(vec![
        neg_b
            .checked_sub(&sd)
            .ok()?
            .checked_div(&two_a)
            .ok()?
            .to_expr(),
        neg_b
            .checked_add(&sd)
            .ok()?
            .checked_div(&two_a)
            .ok()?
            .to_expr(),
    ])
}

pub(super) fn eq_diff_rat_tcb(rel: &Expr) -> Option<(MultiPoly, MultiPoly)> {
    let Expr::Rel(_, l, r) = rel else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    extract_multivar_rational(&diff).ok()?
}

pub(super) fn poly_rat_tcb(p: Option<&MultiPoly>) -> Option<Rat> {
    match p {
        None => Some(Rat::zero()),
        Some(poly) if poly.is_zero() => Some(Rat::zero()),
        Some(poly) => poly.as_constant().cloned(),
    }
}

pub(super) fn mono_to_poly_tcb(
    mono: &Monomial,
    u: &SymbolId,
    v: &SymbolId,
    coeff: &Rat,
) -> Option<MultiPoly> {
    let mut p = MultiPoly::constant(coeff.clone());
    for (sym, &exp) in mono {
        if sym != u && sym != v {
            p = p
                .checked_mul(&MultiPoly::var(sym.clone()).checked_pow(exp).ok()?)
                .ok()?;
        }
    }
    Some(p)
}

pub(super) fn var_guarded_nonzero_tcb(var: &SymbolId, guards: &[Expr]) -> bool {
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

fn var_guarded_pos_tcb(var: &SymbolId, guards: &[Expr]) -> bool {
    guards.iter().any(|g| {
        let Expr::Rel(op, l, r) = g else {
            return false;
        };
        let z = |e: &Expr| matches!(e, Expr::Int(i) if i.is_zero());
        (*op == RelOp::Gt && matches!(l.as_ref(), Expr::Symbol(s) if s == var) && z(r))
            || (*op == RelOp::Lt && z(l) && matches!(r.as_ref(), Expr::Symbol(s) if s == var))
    })
}

fn pick_pivot_tcb(vars: &[SymbolId], guards: &[Expr], need_pos: bool) -> Option<SymbolId> {
    if need_pos {
        vars.iter()
            .find(|v| var_guarded_pos_tcb(v, guards))
            .cloned()
    } else {
        vars.iter()
            .find(|v| var_guarded_nonzero_tcb(v, guards))
            .cloned()
    }
}

fn collect_vars_tcb(target: &Expr, eqs: &[Expr], guards: &[Expr]) -> Vec<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_non_tuple_tcb(target, &mut syms);
    for e in eqs.iter().chain(guards) {
        syms.extend(e.free_symbols());
    }
    syms.into_iter().collect()
}

fn collect_non_tuple_tcb(expr: &Expr, out: &mut BTreeSet<SymbolId>) {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "tuple_expr"
    {
        args.iter().for_each(|a| collect_non_tuple_tcb(a, out));
    } else {
        out.extend(expr.free_symbols());
    }
}

fn target_homog0_tcb(target: &Expr, vars: &[SymbolId]) -> bool {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = target
        && name.as_str() == "tuple_expr"
    {
        return !args.is_empty() && args.iter().all(|a| target_homog0_tcb(a, vars));
    }
    let Ok(Some((n, d))) = extract_multivar_rational(target) else {
        return false;
    };
    matches!(
        (homog_deg_tcb(&n, vars), homog_deg_tcb(&d, vars)),
        (Some(dn), Some(dd)) if dn == dd
    )
}

pub(super) fn homog_deg_tcb(poly: &MultiPoly, vars: &[SymbolId]) -> Option<u32> {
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

fn clear_homog_tcb(eqs: &[Expr], vars: &[SymbolId]) -> Option<Vec<(MultiPoly, MultiPoly)>> {
    let mut out = Vec::with_capacity(eqs.len());
    for eq in eqs {
        let (n, d) = eq_diff_rat_tcb(eq)?;
        if homog_deg_tcb(&n, vars).is_none() || homog_deg_tcb(&d, vars).is_none() {
            return None;
        }
        out.push((n, d));
    }
    Some(out)
}

fn guards_homog_tcb(guards: &[Expr], vars: &[SymbolId]) -> bool {
    guards.iter().all(|g| {
        eq_diff_rat_tcb(g).is_some_and(|(n, d)| {
            homog_deg_tcb(&n, vars).is_some() && homog_deg_tcb(&d, vars).is_some()
        })
    })
}

fn denoms_nonzero_tcb(cleared: &[(MultiPoly, MultiPoly)], env: &BTreeMap<SymbolId, Expr>) -> bool {
    cleared.iter().all(|(_, d)| {
        quad_surd_const_tcb(&sub_map_tcb(&d.to_expr(), env)).is_some_and(|s| !s.is_zero())
    })
}
