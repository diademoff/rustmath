//! Composite 2-atom log/exp systems (LE2c: `[121]`, `[139]`, `[202]`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, FuncKind, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::build_tuple_sol;
use super::common::{Tuple, clean, const_rat, dedup_tuples, diff_expr, rat_expr, tuple_ok};
use super::logexp::prime_base_power;
use super::logexp_poly::solve_2var_linear_elim;

/// LE2c: Composite 2-atom systems (`[121]`, `[139]`, `[202]`).
pub(super) fn try_solve_composite_2atom(
    input: &Expr,
    items: &[Expr],
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if items.len() != 2 || opts.target_var().is_some() {
        return Ok(None);
    }
    let vars: Vec<SymbolId> = items
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if vars.len() != 2 {
        return Ok(None);
    }
    if let Some(res) = try_solve_log_plus_y_exp(input, items, &vars)? {
        return Ok(Some(res));
    }
    if let Some(res) = try_solve_pow_log_uv(input, items, &vars)? {
        return Ok(Some(res));
    }
    super::logexp_comp2::try_solve_homog_abs_log(input, items, &vars)
}

fn try_solve_log_plus_y_exp(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (vx, vy) = (&vars[0], &vars[1]);
    let (u, v) = (SymbolId::new("__u_ly"), SymbolId::new("__v_ly"));
    for (x, y) in [(vx, vy), (vy, vx)] {
        let Some(b_log) = super::logexp::find_first_const_log_base(&items[0])
            .or_else(|| super::logexp::find_first_const_log_base(&items[1]))
        else {
            continue;
        };
        let Some(b_exp) = find_exp_base_of(&items[0], y).or_else(|| find_exp_base_of(&items[1], y))
        else {
            continue;
        };
        let (Some(m1), Some(m2)) = (
            rw_log_plus_y_eq(&items[0], x, y, &b_log, &b_exp, &u, &v),
            rw_log_plus_y_eq(&items[1], x, y, &b_log, &b_exp, &u, &v),
        ) else {
            continue;
        };
        let Some(uv_ts) = solve_2var_linear_elim(&m1, &m2, &u, &v)? else {
            continue;
        };
        let tuples = lift_log_plus_y_tuples(items, x, y, &u, &v, &b_log, &b_exp, uv_ts);
        return Ok(build_tuple_sol(
            input,
            vars.to_vec(),
            dedup_tuples(vars, tuples),
            "sys_v43_log_exp_elim",
            Vec::new(),
        ));
    }
    Ok(None)
}

fn rw_log_plus_y_eq(
    e: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    b_log: &Rat,
    b_exp: &Rat,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return None;
    };
    let log_atom = Expr::log(Expr::Symbol(x.clone()), rat_expr(b_log));
    let exp_atom = Expr::pow(rat_expr(b_exp), Expr::Symbol(y.clone()));
    let d = replace_exact_expr(
        &replace_exact_expr(
            &diff_expr(l, r),
            &log_atom,
            &diff_expr(&Expr::Symbol(u.clone()), &Expr::Symbol(y.clone())),
        ),
        &exp_atom,
        &Expr::Symbol(v.clone()),
    );
    let mp = MultiPoly::from_expr(&d).ok()??;
    (mp.degree_in(x) == 0 && mp.degree_in(y) == 0).then_some(mp)
}

#[allow(clippy::too_many_arguments)]
fn lift_log_plus_y_tuples(
    items: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    u: &SymbolId,
    v: &SymbolId,
    b_log: &Rat,
    b_exp: &Rat,
    uv_ts: Vec<Tuple>,
) -> Vec<Tuple> {
    let mut tuples = Vec::new();
    for t in uv_ts {
        let (Some(ue), Some(ve)) = (t.get(u), t.get(v)) else {
            continue;
        };
        let Some(vr) = const_rat(ve).filter(Rat::is_positive) else {
            continue;
        };
        let yv = super::logexp_exp::exact_log_expr(&vr, b_exp);
        let xv = clean(&Expr::pow(rat_expr(b_log), clean(&diff_expr(ue, &yv))));
        let cand = BTreeMap::from([(x.clone(), xv), (y.clone(), yv)]);
        if tuple_ok(items, &cand) {
            tuples.push(cand);
        }
    }
    tuples
}

fn find_exp_base_of(e: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Expr::Pow(b, ex) = e
        && ex.as_ref() == &Expr::Symbol(var.clone())
        && let Some(br) = const_rat(b)
        && br.is_positive()
        && !br.is_one()
    {
        return Some(br);
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(|x| find_exp_base_of(x, var))
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            find_exp_base_of(b, var).or_else(|| find_exp_base_of(ex, var))
        }
        _ => None,
    }
}

pub(super) fn replace_exact_expr(e: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if e == target {
        return repl.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|x| replace_exact_expr(x, target, repl))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|x| replace_exact_expr(x, target, repl))
                .collect(),
        ),
        Expr::Pow(b, ex) => Expr::pow(
            replace_exact_expr(b, target, repl),
            replace_exact_expr(ex, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|x| replace_exact_expr(x, target, repl))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_exact_expr(l, target, repl),
            replace_exact_expr(r, target, repl),
        ),
        _ => e.clone(),
    }
}

fn try_solve_pow_log_uv(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    for (eq_p, eq_l) in [(&items[0], &items[1]), (&items[1], &items[0])] {
        let Expr::Rel(RelOp::Eq, lp, rp) = eq_p else {
            continue;
        };
        let (Expr::Pow(base_e, exp_e), Some(rhs_r)) = (lp.as_ref(), const_rat(rp)) else {
            continue;
        };
        let Some(log_b) = super::logexp::find_first_const_log_base(eq_l) else {
            continue;
        };
        let Some((pb, k_rhs)) = prime_base_power(&rhs_r) else {
            continue;
        };
        if pb != log_b {
            continue;
        }
        let (u, v) = (SymbolId::new("__u_pl"), SymbolId::new("__v_pl"));
        let Expr::Rel(RelOp::Eq, ll, rl) = eq_l else {
            continue;
        };
        let log_atom = Expr::log(base_e.as_ref().clone(), rat_expr(&log_b));
        let rw = replace_exact_expr(
            &replace_exact_expr(&diff_expr(ll, rl), &log_atom, &Expr::Symbol(u.clone())),
            exp_e,
            &Expr::Symbol(v.clone()),
        );
        let Some(m_lin) = MultiPoly::from_expr(&rw)? else {
            continue;
        };
        if m_lin.degree_in(&vars[0]) > 0 || m_lin.degree_in(&vars[1]) > 0 {
            continue;
        }
        let m_prod = MultiPoly::var(u.clone())
            .checked_mul(&MultiPoly::var(v.clone()))?
            .checked_sub(&MultiPoly::constant(Rat::from_i64(k_rhs)))?;
        let Some(uv_ts) = solve_2var_linear_elim(&m_lin, &m_prod, &u, &v)? else {
            continue;
        };
        let tuples = lift_pow_log_uv(items, vars, base_e, exp_e, &log_b, &u, &v, uv_ts)?;
        return Ok(build_tuple_sol(
            input,
            vars.to_vec(),
            dedup_tuples(vars, tuples),
            "sys_v43_log_exp_elim",
            Vec::new(),
        ));
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn lift_pow_log_uv(
    items: &[Expr],
    vars: &[SymbolId],
    base_e: &Expr,
    exp_e: &Expr,
    log_b: &Rat,
    u: &SymbolId,
    v: &SymbolId,
    uv_ts: Vec<Tuple>,
) -> Result<Vec<Tuple>, Unsupported> {
    let mut tuples = Vec::new();
    for t in uv_ts {
        let (Some(ue), Some(ve)) = (t.get(u), t.get(v)) else {
            continue;
        };
        let (Some(ur), Some(vr)) = (const_rat(ue), const_rat(ve)) else {
            continue;
        };
        if !ur.is_integer() {
            continue;
        }
        let Ok(bu) =
            log_b.checked_pow(i32::try_from(ur.numer().to_i64().unwrap_or(0)).unwrap_or(0))
        else {
            continue;
        };
        let (Some(m1), Some(m2)) = (
            MultiPoly::from_expr(&diff_expr(base_e, &rat_expr(&bu)))?,
            MultiPoly::from_expr(&diff_expr(exp_e, &rat_expr(&vr)))?,
        ) else {
            continue;
        };
        if let Some(xy_ts) = solve_2var_linear_elim(&m1, &m2, &vars[0], &vars[1])? {
            tuples.extend(xy_ts.into_iter().filter(|cand| tuple_ok(items, cand)));
        }
    }
    Ok(tuples)
}

pub(super) fn find_first_log_node(e: &Expr) -> Option<Expr> {
    if matches!(e, Expr::Func(FuncKind::Log, a) if a.len() == 2) {
        return Some(e.clone());
    }
    match e {
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => {
            xs.iter().find_map(find_first_log_node)
        }
        Expr::Pow(b, ex) | Expr::Rel(_, b, ex) => {
            find_first_log_node(b).or_else(|| find_first_log_node(ex))
        }
        _ => None,
    }
}
