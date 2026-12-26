//! 2-variable trigonometric system solver entrypoint, tuple validator, and
//! fixed Pythagorean / Cramer-Pythagorean elimination routes.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Confidence, Constraint, Expr, FuncKind, MathConst, RelOp, Solution, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};

use super::common::{
    EVAL_TOL, Family, POLE_TOL, PeriodUnit, compute_period, diff_expr, flatten_add, flatten_mul,
    fold_trig_consts, fresh_params, has_var_trig, lcm_period, neg_expr, period_expr, period_f64,
    prod_expr, sub_var, sum_expr,
};
use super::eval::{
    build_sys_no_sol, build_sys_sol, eval_f64_env, guards_hold_env, holds_f64, intrinsic_domain,
};
use super::ms::{Ms, ms_add, ms_mul, ms_sub, ms_to_expr};
use super::poly::{solve_periodic_eq, split_ms_coeff};
use super::sys_extra::{
    try_angle_rel_sys, try_mixed_atom_elim, try_prod_to_sum_sys, try_triangular_sys,
    try_zero_prod_sys,
};
use super::sys_uv::try_separable_uv_sys;

pub(super) type SysTuple = BTreeMap<SymbolId, Expr>;

pub(super) enum SysOutcome {
    Tuples(Vec<SysTuple>, &'static str),
    NoSolution,
}

/// Solves a 2-variable trigonometric system over `R`.
pub(super) fn try_solve_sys2(input: &Expr, vars: &[SymbolId]) -> Option<Solution> {
    let Expr::System(raw_items) = input else {
        return None;
    };
    if vars.len() != 2
        || !(2..=6).contains(&raw_items.len())
        || !raw_items.iter().all(|e| matches!(e, Expr::Rel(..)))
        || !vars.iter().any(|v| has_var_trig(input, v))
    {
        return None;
    }
    let (mut eqs, mut ineqs) = (Vec::new(), Vec::new());
    for item in raw_items.iter().map(fold_trig_consts) {
        match &item {
            Expr::Rel(RelOp::Eq, _, _) => eqs.push(item),
            Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge | RelOp::Neq, _, _) => {
                ineqs.push(item);
            }
            _ => return None,
        }
    }
    if eqs.len() < 2 {
        return None;
    }
    let outcome = try_pythagorean_sys(&eqs, vars, input)
        .or_else(|| try_cramer_pythagorean_sys(&eqs, vars, input))
        .or_else(|| try_separable_uv_sys(&eqs, vars, input))
        .or_else(|| try_angle_rel_sys(&eqs, vars, input))
        .or_else(|| try_prod_to_sum_sys(&eqs, vars, input))
        .or_else(|| try_zero_prod_sys(&eqs, vars, input))
        .or_else(|| try_mixed_atom_elim(&eqs, vars, input))
        .or_else(|| try_triangular_sys(&eqs, vars, input))?;
    match outcome {
        SysOutcome::NoSolution => Some(build_sys_no_sol(input, vars.to_vec(), Confidence::Proved)),
        SysOutcome::Tuples(tuples, rule) => {
            let kept = filter_sys_tuples(input, vars, &eqs, &ineqs, tuples)?;
            if kept.is_empty() {
                return Some(build_sys_no_sol(input, vars.to_vec(), Confidence::Numeric));
            }
            Some(build_sys_sol(
                input,
                vars.to_vec(),
                kept,
                rule,
                Confidence::Numeric,
            ))
        }
    }
}

fn filter_sys_tuples(
    input: &Expr,
    vars: &[SymbolId],
    eqs: &[Expr],
    ineqs: &[Expr],
    tuples: Vec<SysTuple>,
) -> Option<Vec<SysTuple>> {
    let dom = intrinsic_domain(input);
    let mut kept: Vec<SysTuple> = Vec::new();
    for tup in tuples {
        if vars.iter().any(|v| !tup.contains_key(v)) {
            continue;
        }
        let canon_tup: SysTuple = tup
            .into_iter()
            .map(|(k, v)| (k, canon(&v).unwrap_or(v)))
            .collect();
        if tuple_satisfies_samples(&canon_tup, vars, eqs, ineqs, &dom.constraints)
            && !kept.contains(&canon_tup)
        {
            kept.push(canon_tup);
        }
    }
    (kept.len() <= 64).then_some(kept)
}

fn tuple_satisfies_samples(
    tup: &SysTuple,
    vars: &[SymbolId],
    eqs: &[Expr],
    ineqs: &[Expr],
    guards: &BTreeSet<Constraint>,
) -> bool {
    let params: Vec<SymbolId> = tup
        .values()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if params.iter().any(|p| vars.contains(p)) || params.len() > 2 {
        return false;
    }
    let samples: Vec<Vec<f64>> = match params.len() {
        0 => vec![vec![]],
        1 => vec![vec![-1.0], vec![0.0], vec![1.0], vec![2.0]],
        _ => vec![
            vec![0.0, 0.0],
            vec![1.0, 0.0],
            vec![0.0, 1.0],
            vec![-1.0, 1.0],
        ],
    };
    samples
        .iter()
        .all(|vals| check_one_sample(tup, vars, &params, vals, eqs, ineqs, guards))
}

fn check_one_sample(
    tup: &SysTuple,
    vars: &[SymbolId],
    params: &[SymbolId],
    vals: &[f64],
    eqs: &[Expr],
    ineqs: &[Expr],
    guards: &BTreeSet<Constraint>,
) -> bool {
    let p_env: BTreeMap<SymbolId, f64> = params.iter().cloned().zip(vals.iter().copied()).collect();
    let mut v_env = BTreeMap::new();
    for v in vars {
        let Some(expr) = tup.get(v) else { return false };
        let Some(val) = eval_f64_env(expr, &p_env, 0) else {
            return false;
        };
        v_env.insert(v.clone(), val);
    }
    if !guards_hold_env(guards, &v_env) {
        return false;
    }
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (eval_f64_env(l, &v_env, 0), eval_f64_env(r, &v_env, 0)) else {
            return false;
        };
        if (lv - rv).abs() > EVAL_TOL * (1.0 + lv.abs().max(rv.abs())) {
            return false;
        }
    }
    for ineq in ineqs {
        let Expr::Rel(op, l, r) = ineq else {
            return false;
        };
        let (Some(lv), Some(rv)) = (eval_f64_env(l, &v_env, 0), eval_f64_env(r, &v_env, 0)) else {
            return false;
        };
        let tol = if matches!(op, RelOp::Lt | RelOp::Gt | RelOp::Neq) {
            POLE_TOL
        } else {
            EVAL_TOL
        };
        if !holds_f64(*op, lv, rv, tol) {
            return false;
        }
    }
    true
}

pub(super) fn family_expr(f: &Family, param: &SymbolId) -> Expr {
    let shift = Expr::mul(vec![period_expr(&f.period), Expr::Symbol(param.clone())]);
    canon(&Expr::add(vec![f.base.clone(), shift])).unwrap_or_else(|_| f.base.clone())
}

pub(super) fn diff_expr_from_eq(eq: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    Some(diff_expr(l, r))
}

fn try_pythagorean_sys(eqs: &[Expr], vars: &[SymbolId], input: &Expr) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    for (xi, yi) in [(0, 1), (1, 0)] {
        if let Some(res) = solve_pythagorean_pair(&eqs[0], &eqs[1], &vars[xi], &vars[yi], input) {
            return Some(res);
        }
    }
    None
}

fn solve_pythagorean_pair(
    eq1: &Expr,
    eq2: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    input: &Expr,
) -> Option<SysOutcome> {
    let ((k1, a1, rhs1), (k2, a2, rhs2)) =
        (isolate_single_trig(eq1, x)?, isolate_single_trig(eq2, x)?);
    if a1 != a2
        || !matches!(
            (k1, k2),
            (FuncKind::Sin, FuncKind::Cos) | (FuncKind::Cos, FuncKind::Sin)
        )
    {
        return None;
    }
    if rhs1.free_symbols().contains(x) || rhs2.free_symbols().contains(x) {
        return None;
    }
    let (s_rhs, c_rhs) = if k1 == FuncKind::Sin {
        (rhs1, rhs2)
    } else {
        (rhs2, rhs1)
    };
    let pyth = canon_expand(&diff_expr(
        &Expr::add(vec![
            Expr::pow(s_rhs.clone(), Expr::int(2)),
            Expr::pow(c_rhs.clone(), Expr::int(2)),
        ]),
        &Expr::int(1),
    ))
    .ok()?;
    let y_fams = solve_periodic_eq(&Expr::rel(RelOp::Eq, pyth, Expr::int(0)), y)?;
    if y_fams.is_empty() {
        return Some(SysOutcome::NoSolution);
    }
    let params = fresh_params(input, 2);
    let tuples = lift_pyth_y_fams(&y_fams, &a1, &s_rhs, &c_rhs, x, y, &params[0], &params[1]);
    (!tuples.is_empty()).then_some(SysOutcome::Tuples(tuples, "trig_sys_pythagorean"))
}

#[allow(clippy::too_many_arguments)]
fn lift_pyth_y_fams(
    y_fams: &[Family],
    a1: &Expr,
    s_rhs: &Expr,
    c_rhs: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    pk: &SymbolId,
    pm: &SymbolId,
) -> Vec<SysTuple> {
    let rhs_per = match (compute_period(s_rhs, y), compute_period(c_rhs, y)) {
        (Some(p1), Some(p2)) => lcm_period(&p1, &p2),
        (p1, p2) => p1.or(p2),
    };
    let mut tuples = Vec::new();
    for yf in y_fams
        .iter()
        .flat_map(|f| expand_fam_to_period(f, &rhs_per))
    {
        let sv = fold_trig_consts(&sub_var(s_rhs, y, &yf.base));
        let cv = fold_trig_consts(&sub_var(c_rhs, y, &yf.base));
        let (Some(sq), Some(cq)) = (
            QuadSurd::try_from_expr(&sv).ok().flatten(),
            QuadSurd::try_from_expr(&cv).ok().flatten(),
        ) else {
            continue;
        };
        let Some(angle_val) = super::ms_poly::atan2_exact(&sq, &cq) else {
            continue;
        };
        let rhs = Expr::add(vec![
            angle_val,
            Expr::mul(vec![
                Expr::int(2),
                Expr::constant(MathConst::Pi),
                Expr::Symbol(pk.clone()),
            ]),
        ]);
        let Some(x_expr) = super::bounded::solve_linear_in_var(&diff_expr(a1, &rhs), x) else {
            continue;
        };
        tuples.push(BTreeMap::from([
            (x.clone(), x_expr),
            (y.clone(), family_expr(&yf, pm)),
        ]));
    }
    tuples
}

fn expand_fam_to_period(yf: &Family, rhs_per: &Option<PeriodUnit>) -> Vec<Family> {
    let Some(m_per) = rhs_per.as_ref().and_then(|rp| lcm_period(rp, &yf.period)) else {
        return vec![yf.clone()];
    };
    let (Some(mf), Some(pf)) = (period_f64(&m_per), period_f64(&yf.period)) else {
        return vec![yf.clone()];
    };
    let reps = (mf / pf).round() as i64;
    if !(2..=16).contains(&reps) || (reps as f64 * pf - mf).abs() > 1e-6 {
        return vec![yf.clone()];
    }
    let p_expr = period_expr(&yf.period);
    (0..reps)
        .filter_map(|r| {
            let step = Expr::mul(vec![Expr::int(r), p_expr.clone()]);
            let base = canon(&Expr::add(vec![yf.base.clone(), step])).ok()?;
            Some(Family {
                base,
                period: m_per.clone(),
            })
        })
        .collect()
}

fn isolate_single_trig(eq: &Expr, x: &SymbolId) -> Option<(FuncKind, Expr, Expr)> {
    let exp = canon_expand(&diff_expr_from_eq(eq)?).ok()?;
    let mut terms = Vec::new();
    flatten_add(&exp, &mut terms);
    let (mut x_terms, mut y_terms) = (Vec::new(), Vec::new());
    for t in terms {
        if t.free_symbols().contains(x) {
            x_terms.push(t)
        } else {
            y_terms.push(t)
        }
    }
    let [xt] = x_terms.as_slice() else {
        return None;
    };
    let mut facs = Vec::new();
    flatten_mul(xt, &mut facs);
    let (mut coef, mut call) = (Vec::new(), None);
    for f in facs {
        if !f.free_symbols().contains(x) {
            coef.push(f);
        } else if call.is_none()
            && let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), ref a) = f
            && a.len() == 1
        {
            call = Some((k, a[0].clone()));
        } else {
            return None;
        }
    }
    let (k, arg) = call?;
    let rhs = canon(&Expr::mul(vec![
        neg_expr(sum_expr(y_terms)),
        Expr::pow(prod_expr(coef), Expr::int(-1)),
    ]))
    .ok()?;
    Some((k, arg, rhs))
}

fn try_cramer_pythagorean_sys(eqs: &[Expr], vars: &[SymbolId], input: &Expr) -> Option<SysOutcome> {
    if eqs.len() != 2 {
        return None;
    }
    for (xi, yi) in [(0, 1), (1, 0)] {
        let (x, y) = (&vars[xi], &vars[yi]);
        let Some((u1, a1, b1, g1)) = split_lin_sc_in(&eqs[0], x) else {
            continue;
        };
        let Some((u2, a2, b2, g2)) = split_lin_sc_in(&eqs[1], x) else {
            continue;
        };
        if u1 != u2 {
            continue;
        }
        let det = ms_sub(&ms_mul(&a1, &b2)?, &ms_mul(&a2, &b1)?)?;
        if det.is_empty() {
            continue;
        }
        let inv = Expr::pow(ms_to_expr(&det), Expr::int(-1));
        let s_rhs = canon(&Expr::mul(vec![
            diff_expr(
                &Expr::mul(vec![ms_to_expr(&b2), g1.clone()]),
                &Expr::mul(vec![ms_to_expr(&b1), g2.clone()]),
            ),
            inv.clone(),
        ]))
        .ok()?;
        let c_rhs = canon(&Expr::mul(vec![
            diff_expr(
                &Expr::mul(vec![ms_to_expr(&a1), g2]),
                &Expr::mul(vec![ms_to_expr(&a2), g1]),
            ),
            inv,
        ]))
        .ok()?;
        let eq_s = Expr::rel(
            RelOp::Eq,
            Expr::func(FuncKind::Sin, vec![u1.clone()]),
            s_rhs,
        );
        let eq_c = Expr::rel(RelOp::Eq, Expr::func(FuncKind::Cos, vec![u1]), c_rhs);
        if let Some(res) = solve_pythagorean_pair(&eq_s, &eq_c, x, y, input) {
            return Some(res);
        }
    }
    None
}

fn split_lin_sc_in(eq: &Expr, x: &SymbolId) -> Option<(Expr, Ms, Ms, Expr)> {
    let mut terms = Vec::new();
    flatten_add(&canon_expand(&diff_expr_from_eq(eq)?).ok()?, &mut terms);
    let (mut u_opt, mut ca, mut cb, mut rest) =
        (None, BTreeMap::new(), BTreeMap::new(), Vec::new());
    for t in terms {
        if !t.free_symbols().contains(x) {
            rest.push(t);
            continue;
        }
        let (mc, core) = split_ms_coeff(&t)?;
        let Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos), a) = core else {
            return None;
        };
        if a.len() != 1 || u_opt.as_ref().is_some_and(|u| u != &a[0]) {
            return None;
        }
        u_opt.get_or_insert_with(|| a[0].clone());
        if k == FuncKind::Sin {
            ca = ms_add(&ca, &mc)?
        } else {
            cb = ms_add(&cb, &mc)?
        }
    }
    Some((u_opt?, ca, cb, canon(&neg_expr(sum_expr(rest))).ok()?))
}
