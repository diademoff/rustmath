//! Exact geometric-progression monomial target and arithmetic-progression sum
//! system routes for v4.3.0.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, Opts, RelOp, Solution, SymbolId, Unsupported};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::verify::exact_nth_root_rat;

use super::eval::{expr_from_rat, rat_from_expr};
use super::gp_chain::{parse_isolated_var, parse_monomial_expr, try_gp_chain_pos};
use super::helpers::{build_root_solution, diff_expr, gcd_i64, sub_expr};

/// Attempts geometric-progression monomial, arithmetic-progression sum, and
/// positive GP chain system routes.
pub(super) fn try_solve_series_sys(
    input: &Expr,
    items: &[Expr],
    _opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if let Some(sol) = try_gp_monomial_target(input, items)? {
        return Ok(Some(sol));
    }
    if let Some(sol) = try_ap_sum_target(input, items)? {
        return Ok(Some(sol));
    }
    try_gp_chain_pos(input, items)
}

/// Solves `{c1 * prod v_i^{p_i} = val, target = c2 * prod v_i^{q_i}}` when `q = alpha * p`.
fn try_gp_monomial_target(input: &Expr, items: &[Expr]) -> Result<Option<Solution>, Unsupported> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return Ok(None);
    }
    for (given_idx, target_idx) in [(0, 1), (1, 0)] {
        let Some((target, t_expr)) = parse_isolated_var(&items[target_idx]) else {
            continue;
        };
        if items[given_idx].free_symbols().contains(&target) {
            continue;
        }
        let Some((c1, p_exps, val)) = parse_monomial_eq(&items[given_idx]) else {
            continue;
        };
        let Some((c2, q_exps)) = parse_monomial_expr(&t_expr) else {
            continue;
        };
        if p_exps.is_empty() || q_exps.is_empty() || c1.is_zero() {
            continue;
        }
        if val.is_zero() && (p_exps.values().any(|&e| e < 0) || q_exps.values().any(|&e| e < 0)) {
            continue;
        }
        let Some(alpha) = exponent_ratio(&q_exps, &p_exps) else {
            continue;
        };
        let Some(roots) = eval_gp_target_roots(&c1, &val, &c2, &p_exps, &alpha) else {
            continue;
        };
        return Ok(Some(build_root_solution(
            input,
            target,
            roots,
            Domain::real(),
            "sys_v43_gp_monomial",
            Vec::new(),
            None,
        )));
    }
    Ok(None)
}

fn eval_gp_target_roots(
    c1: &Rat,
    val: &Rat,
    c2: &Rat,
    p_exps: &BTreeMap<SymbolId, i64>,
    alpha: &Rat,
) -> Option<Vec<Expr>> {
    let rhs = val.checked_div(c1).ok()?;
    let g = gcd_exponents(p_exps)?;
    let gk = alpha.checked_mul(&Rat::from_i64(g)).ok()?;
    let exp_k = i32::try_from(gk.is_integer().then(|| gk.numer().to_i64()).flatten()?).ok()?;
    if !(-16..=16).contains(&exp_k) {
        return None;
    }
    let Some(m) = exact_nth_root_rat(&rhs, u32::try_from(g).ok()?) else {
        return (g % 2 == 0 && rhs.is_negative()).then(Vec::new);
    };
    let v1 = c2.checked_mul(&m.checked_pow(exp_k).ok()?).ok()?;
    let mut out = vec![expr_from_rat(&v1)];
    if g % 2 == 0 && !m.is_zero() && exp_k % 2 != 0 {
        out.push(expr_from_rat(&v1.neg_val()));
    }
    Some(out)
}

/// Solves `{L1(vars) = c, target = sigma_def(k, lo, hi, linear(vars, k))}`.
fn try_ap_sum_target(input: &Expr, items: &[Expr]) -> Result<Option<Solution>, Unsupported> {
    if items.len() != 2
        || !items
            .iter()
            .all(|e| matches!(e, Expr::Rel(RelOp::Eq, _, _)))
    {
        return Ok(None);
    }
    for (given_idx, target_idx) in [(0, 1), (1, 0)] {
        let Some((target, t_expr)) = parse_isolated_var(&items[target_idx]) else {
            continue;
        };
        if items[given_idx].free_symbols().contains(&target) {
            continue;
        }
        let Some(expanded) = expand_bounded_sums(&t_expr, 0) else {
            continue;
        };
        let Some(t_poly) = MultiPoly::from_expr(&expanded)? else {
            continue;
        };
        let Expr::Rel(RelOp::Eq, gl, gr) = &items[given_idx] else {
            continue;
        };
        let Some(g_poly) = MultiPoly::from_expr(&diff_expr(gl, gr))? else {
            continue;
        };
        let Some(val) = affine_poly_eval(&t_poly, &g_poly) else {
            continue;
        };
        return Ok(Some(build_root_solution(
            input,
            target,
            vec![expr_from_rat(&val)],
            Domain::real(),
            "sys_v43_ap_sum",
            Vec::new(),
            None,
        )));
    }
    Ok(None)
}

fn affine_poly_eval(target: &MultiPoly, given_zero: &MultiPoly) -> Option<Rat> {
    let t_const = target
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let g_const = given_zero
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let t_lin = target
        .checked_sub(&MultiPoly::constant(t_const.clone()))
        .ok()?;
    let g_lin = given_zero
        .checked_sub(&MultiPoly::constant(g_const.clone()))
        .ok()?;
    if g_lin.is_zero() || t_lin.is_zero() {
        return None;
    }
    let (m0, gc0) = g_lin.terms().iter().next()?;
    let scale = t_lin.terms().get(m0)?.checked_div(gc0).ok()?;
    if g_lin.checked_scale(&scale).ok()? != t_lin {
        return None;
    }
    t_const.checked_sub(&scale.checked_mul(&g_const).ok()?).ok()
}

fn parse_monomial_eq(eq: &Expr) -> Option<(Rat, BTreeMap<SymbolId, i64>, Rat)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Some(rv) = rat_from_expr(r)
        && let Some((c, exps)) = parse_monomial_expr(l)
    {
        return Some((c, exps, rv));
    }
    if let Some(lv) = rat_from_expr(l)
        && let Some((c, exps)) = parse_monomial_expr(r)
    {
        return Some((c, exps, lv));
    }
    None
}

fn exponent_ratio(num: &BTreeMap<SymbolId, i64>, den: &BTreeMap<SymbolId, i64>) -> Option<Rat> {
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

fn gcd_exponents(exps: &BTreeMap<SymbolId, i64>) -> Option<i64> {
    let acc = exps
        .values()
        .fold(0i64, |acc, &e| gcd_i64(acc, e.unsigned_abs() as i64));
    (acc > 0).then_some(acc)
}

fn expand_bounded_sums(expr: &Expr, depth: usize) -> Option<Expr> {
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
            let lo = rat_from_expr(lower)?.numer().to_i64()?;
            let hi = rat_from_expr(upper)?.numer().to_i64()?;
            if hi < lo || hi - lo > 128 {
                return None;
            }
            let mut terms = Vec::with_capacity((hi - lo + 1) as usize);
            for k in lo..=hi {
                let m = BTreeMap::from([(var.clone(), Expr::int(k))]);
                terms.push(expand_bounded_sums(&sub_expr(body, &m), depth + 1)?);
            }
            Some(if terms.len() == 1 {
                terms.remove(0)
            } else {
                Expr::add(terms)
            })
        }
        Expr::Add(xs) => xs
            .iter()
            .map(|x| expand_bounded_sums(x, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(xs) => xs
            .iter()
            .map(|x| expand_bounded_sums(x, depth + 1))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            expand_bounded_sums(b, depth + 1)?,
            expand_bounded_sums(e, depth + 1)?,
        )),
        _ => Some(expr.clone()),
    }
}
