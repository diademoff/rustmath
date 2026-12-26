//! Independent TCB verifiers for geometric-progression monomial target and
//! arithmetic-progression sum systems (`sys_v43_gp_monomial`, `sys_v43_ap_sum`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::super::{exact_eval, exact_nth_root_rat};
use super::eval_v::{diff_expr, rat_expr, sub_map};
use super::gp_chain_v::{parse_iso_var_tcb, parse_monomial_tcb};
use super::match_v::verify_expected_roots;

/// Verifies `sys_v43_gp_monomial`: `{c1 * prod v_i^{p_i} = val, target = c2 * prod v_i^{q_i}}`.
pub(super) fn verify_gp_monomial(ctx: &VerificationContext<'_>, items: &[Expr]) -> bool {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return false;
    }
    for (gi, ti) in [(0, 1), (1, 0)] {
        let Some((target, t_expr)) = parse_iso_var_tcb(&items[ti]) else {
            continue;
        };
        if ctx.target_vars != [target.clone()] || items[gi].free_symbols().contains(&target) {
            continue;
        }
        let Some((c1, p_exps, val)) = parse_monomial_eq_tcb(&items[gi]) else {
            continue;
        };
        let Some((c2, q_exps)) = parse_monomial_tcb(&t_expr) else {
            continue;
        };
        if p_exps.is_empty() || q_exps.is_empty() || c1.is_zero() {
            continue;
        }
        if val.is_zero() && (p_exps.values().any(|&e| e < 0) || q_exps.values().any(|&e| e < 0)) {
            continue;
        }
        let Some(alpha) = exp_ratio_tcb(&q_exps, &p_exps) else {
            continue;
        };
        let Some(roots) = eval_gp_roots_tcb(&c1, &val, &c2, &p_exps, &alpha) else {
            continue;
        };
        return verify_expected_roots(ctx, roots);
    }
    false
}

fn eval_gp_roots_tcb(
    c1: &Rat,
    val: &Rat,
    c2: &Rat,
    p_exps: &BTreeMap<SymbolId, i64>,
    alpha: &Rat,
) -> Option<Vec<Expr>> {
    let rhs = val.checked_div(c1).ok()?;
    let g = p_exps
        .values()
        .fold(0i64, |acc, &e| gcd_tcb(acc, e.unsigned_abs() as i64));
    if g <= 0 {
        return None;
    }
    let gk = alpha.checked_mul(&Rat::from_i64(g)).ok()?;
    let exp_k = i32::try_from(gk.is_integer().then(|| gk.numer().to_i64()).flatten()?).ok()?;
    if !(-16..=16).contains(&exp_k) {
        return None;
    }
    let Some(m) = exact_nth_root_rat(&rhs, u32::try_from(g).ok()?) else {
        return (g % 2 == 0 && rhs.is_negative()).then(Vec::new);
    };
    let v1 = c2.checked_mul(&m.checked_pow(exp_k).ok()?).ok()?;
    let mut out = vec![rat_expr(&v1)];
    if g % 2 == 0 && !m.is_zero() && exp_k % 2 != 0 {
        out.push(rat_expr(&v1.neg_val()));
    }
    Some(out)
}

/// Verifies `sys_v43_ap_sum`: expands bounded `Expr::Sum` and proves affine proportionality.
pub(super) fn verify_ap_sum(ctx: &VerificationContext<'_>, items: &[Expr]) -> bool {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return false;
    }
    for (gi, ti) in [(0, 1), (1, 0)] {
        let Some((target, t_expr)) = parse_iso_var_tcb(&items[ti]) else {
            continue;
        };
        if ctx.target_vars != [target.clone()] || items[gi].free_symbols().contains(&target) {
            continue;
        }
        let Some(expanded) = expand_sums_tcb(&t_expr, 0) else {
            continue;
        };
        let Ok(Some(t_poly)) = MultiPoly::from_expr(&expanded) else {
            continue;
        };
        let Expr::Rel(RelOp::Eq, gl, gr) = &items[gi] else {
            continue;
        };
        let Ok(Some(g_poly)) = MultiPoly::from_expr(&diff_expr(gl, gr)) else {
            continue;
        };
        let Some(val) = affine_eval_tcb(&t_poly, &g_poly) else {
            continue;
        };
        return verify_expected_roots(ctx, vec![rat_expr(&val)]);
    }
    false
}

fn affine_eval_tcb(target: &MultiPoly, given: &MultiPoly) -> Option<Rat> {
    let tc = target
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let gc = given
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let t_lin = target.checked_sub(&MultiPoly::constant(tc.clone())).ok()?;
    let g_lin = given.checked_sub(&MultiPoly::constant(gc.clone())).ok()?;
    if g_lin.is_zero() || t_lin.is_zero() {
        return None;
    }
    let (m0, gc0) = g_lin.terms().iter().next()?;
    let scale = t_lin.terms().get(m0)?.checked_div(gc0).ok()?;
    if g_lin.checked_scale(&scale).ok()? != t_lin {
        return None;
    }
    tc.checked_sub(&scale.checked_mul(&gc).ok()?).ok()
}

fn parse_monomial_eq_tcb(eq: &Expr) -> Option<(Rat, BTreeMap<SymbolId, i64>, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Some(rv) = exact_eval::constant_rational(r)
        && let Some((c, exps)) = parse_monomial_tcb(l)
    {
        return Some((c, exps, rv));
    }
    if let Some(lv) = exact_eval::constant_rational(l)
        && let Some((c, exps)) = parse_monomial_tcb(r)
    {
        return Some((c, exps, lv));
    }
    None
}

fn exp_ratio_tcb(num: &BTreeMap<SymbolId, i64>, den: &BTreeMap<SymbolId, i64>) -> Option<Rat> {
    let (s0, &d0) = den.iter().next()?;
    let ratio = Rat::new(Int::from_i64(*num.get(s0)?), Int::from_i64(d0)).ok()?;
    for s in num.keys().chain(den.keys()) {
        let nv = Rat::from_i64(*num.get(s).unwrap_or(&0));
        let dv = Rat::from_i64(*den.get(s).unwrap_or(&0));
        if dv.checked_mul(&ratio).ok()? != nv {
            return None;
        }
    }
    Some(ratio)
}

fn expand_sums_tcb(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 16 {
        return None;
    }
    match expr {
        Expr::Sum {
            body,
            var,
            lower,
            upper,
        } => {
            let lo_r = exact_eval::constant_rational(lower)?;
            let hi_r = exact_eval::constant_rational(upper)?;
            let lo = lo_r.is_integer().then(|| lo_r.numer().to_i64()).flatten()?;
            let hi = hi_r.is_integer().then(|| hi_r.numer().to_i64()).flatten()?;
            if hi < lo || hi - lo > 128 {
                return None;
            }
            let mut terms = Vec::with_capacity((hi - lo + 1) as usize);
            for k in lo..=hi {
                let m = BTreeMap::from([(var.clone(), Expr::int(k))]);
                terms.push(expand_sums_tcb(&sub_map(body, &m), depth + 1)?);
            }
            Some(if terms.len() == 1 {
                terms.remove(0)
            } else {
                Expr::add(terms)
            })
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| expand_sums_tcb(x, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| expand_sums_tcb(x, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            expand_sums_tcb(b, depth + 1)?,
            expand_sums_tcb(e, depth + 1)?,
        )),
        _ => Some(expr.clone()),
    }
}

fn gcd_tcb(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}
