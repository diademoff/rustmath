//! Independent TCB verifier for quadratic and algebraic multivariable extrema:
//! Cauchy-Schwarz, positive-definite ellipsoids, half-plane+disk QP, and 2D Rayleigh.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::{eval, exact_eval, rat_interval, trig_v43_interval_verify};
use super::multivar_ext::verify_multivar_ext;
use super::parse::MultivarOpt;
use super::parse_mv::{
    eval_closed_matches, parse_witness_map, rat_to_expr, rel_holds_at_env, subst_many,
};

/// Dispatches all direct algebraic/geometric multivariable optimization certificates.
pub(super) fn verify_multivar_direct(mv: &MultivarOpt, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Some((val, env)) = decode_multivar_claim(mv, claimed, step_args) else {
        return false;
    };
    if !witness_feasible(mv, &env, &val) {
        return false;
    }
    verify_cauchy_schwarz_min(mv, &val, &env)
        || verify_ellipsoid_linear(mv, &val, &env)
        || verify_disk_halfplane_qp(mv, &val, &env)
        || verify_rayleigh_2d(mv, &val)
        || verify_multivar_ext(mv, &val, &env, step_args)
}

/// Extracts `(optimal_value, witness_env)` for both value (`opt_min`/`opt_max`) and
/// arg-extremum (`opt_argmin`/`opt_argmax`) multivariable claims.
pub(super) fn decode_multivar_claim(
    mv: &MultivarOpt,
    claimed: &Expr,
    step_args: &[Expr],
) -> Option<(Expr, BTreeMap<SymbolId, Expr>)> {
    if mv.kind.is_arg() {
        let val = step_args.first()?.clone();
        let env = match claimed {
            Expr::FuncCall {
                name,
                order: 0,
                args,
            } if name.as_str() == "tuple_expr" && args.len() == mv.vars.len() => {
                let mut m = BTreeMap::new();
                for (v, a) in mv.vars.iter().zip(args) {
                    if !a.free_symbols().is_empty() {
                        return None;
                    }
                    m.insert(v.clone(), a.clone());
                }
                m
            }
            pt if mv.vars.len() == 1 && pt.free_symbols().is_empty() => {
                let mut m = BTreeMap::new();
                m.insert(mv.vars[0].clone(), pt.clone());
                m
            }
            _ => return None,
        };
        Some((val, env))
    } else {
        let w = step_args.first()?;
        let env = parse_witness_map(w)?;
        Some((claimed.clone(), env))
    }
}

/// Checks witness satisfies every constraint of `mv` and achieves `val`.
pub(super) fn witness_feasible(
    mv: &MultivarOpt,
    env: &BTreeMap<SymbolId, Expr>,
    val: &Expr,
) -> bool {
    if !mv.vars.iter().all(|v| env.contains_key(v)) {
        return false;
    }
    if !mv.eqs.iter().all(|r| rel_holds_at_env(r, env))
        || !mv.ineqs.iter().all(|r| rel_holds_at_env(r, env))
        || !mv.neqs.iter().all(|r| rel_holds_at_env(r, env))
    {
        return false;
    }
    let obj_at = subst_many(&mv.obj, env);
    eval_closed_matches(&obj_at, val)
}

/// Proves `min sum w_i x_i^2` (or `sqrt(...)`) subject to one linear equation `sum a_i x_i = d`.
fn verify_cauchy_schwarz_min(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    if !mv.kind.is_min() || mv.eqs.len() != 1 || !mv.ineqs.is_empty() || !mv.neqs.is_empty() {
        return false;
    }
    let Some((inner_obj, v_sq)) = unwrap_nonneg_sqrt_obj(&mv.obj, val) else {
        return false;
    };
    let Expr::Rel(RelOp::Eq, l, r) = &mv.eqs[0] else {
        return false;
    };
    let lin = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (Ok(Some(lin_p)), Ok(Some(obj_p))) =
        (MultiPoly::from_expr(&lin), MultiPoly::from_expr(inner_obj))
    else {
        return false;
    };
    let Some((sos, lam)) = build_cs_sos(&mv.vars, &obj_p, &lin_p, env) else {
        return false;
    };
    let rhs = Expr::add(vec![sos, Expr::mul(vec![lam, lin]), v_sq]);
    eval::eval_diff_is_zero(inner_obj, &rhs)
}

fn unwrap_nonneg_sqrt_obj<'a>(obj: &'a Expr, val: &Expr) -> Option<(&'a Expr, Expr)> {
    match obj {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let nonneg = rat_interval::is_interval_positive(val)
                || trig_v43_interval_verify::const_eq(val, &Expr::int(0));
            nonneg.then(|| (&a[0], Expr::pow(val.clone(), Expr::int(2))))
        }
        other => Some((other, val.clone())),
    }
}

fn build_cs_sos(
    vars: &[SymbolId],
    obj_p: &MultiPoly,
    lin_p: &MultiPoly,
    env: &BTreeMap<SymbolId, Expr>,
) -> Option<(Expr, Expr)> {
    let mut sos_terms = Vec::with_capacity(vars.len());
    let mut lambda: Option<Expr> = None;
    for v in vars {
        let w = poly_quad_coeff(obj_p, v).filter(Rat::is_positive)?;
        let a = poly_lin_coeff(lin_p, v);
        let xs = env.get(v)?;
        let diff = Expr::add(vec![
            Expr::Symbol(v.clone()),
            Expr::mul(vec![Expr::int(-1), xs.clone()]),
        ]);
        sos_terms.push(Expr::mul(vec![
            rat_to_expr(&w),
            Expr::pow(diff, Expr::int(2)),
        ]));
        if !a.is_zero() && lambda.is_none() {
            lambda = Some(Expr::mul(vec![
                Expr::int(2),
                rat_to_expr(&w),
                xs.clone(),
                Expr::pow(rat_to_expr(&a), Expr::int(-1)),
            ]));
        }
    }
    Some((Expr::add(sos_terms), lambda?))
}

/// Proves `max/min linear(x)` subject to positive-definite quadratic `Q(x) = R` or `Q(x) <= R`.
fn verify_ellipsoid_linear(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    if !mv.neqs.is_empty() || mv.eqs.len() + mv.ineqs.len() != 1 {
        return false;
    }
    let (q_expr, r_expr) = if let [Expr::Rel(RelOp::Eq, l, r)] = mv.eqs.as_slice() {
        (l.as_ref(), r.as_ref())
    } else if let [Expr::Rel(RelOp::Le, l, r)] = mv.ineqs.as_slice() {
        (l.as_ref(), r.as_ref())
    } else if let [Expr::Rel(RelOp::Ge, l, r)] = mv.ineqs.as_slice() {
        (r.as_ref(), l.as_ref())
    } else {
        return false;
    };
    let Some(r_val) = exact_eval::constant_rational(r_expr).filter(Rat::is_positive) else {
        return false;
    };
    if !is_pos_def_homog_quad(q_expr, &mv.vars) {
        return false;
    }
    let mut shift_env = BTreeMap::new();
    for v in &mv.vars {
        let Some(xs) = env.get(v) else {
            return false;
        };
        shift_env.insert(
            v.clone(),
            Expr::add(vec![
                Expr::Symbol(v.clone()),
                Expr::mul(vec![Expr::int(-1), xs.clone()]),
            ]),
        );
    }
    let lhs = Expr::add(vec![
        subst_many(q_expr, &shift_env),
        rat_to_expr(&r_val),
        Expr::mul(vec![Expr::int(-1), q_expr.clone()]),
    ]);
    let gap = if mv.kind.is_min() {
        Expr::add(vec![
            mv.obj.clone(),
            Expr::mul(vec![Expr::int(-1), val.clone()]),
        ])
    } else {
        Expr::add(vec![
            val.clone(),
            Expr::mul(vec![Expr::int(-1), mv.obj.clone()]),
        ])
    };
    let Some(alpha) = positive_const_ratio(&lhs, &gap, &mv.vars) else {
        return false;
    };
    eval::eval_diff_is_zero(&lhs, &Expr::mul(vec![alpha, gap]))
}

fn is_pos_def_homog_quad(expr: &Expr, vars: &[SymbolId]) -> bool {
    let Ok(Some(p)) = MultiPoly::from_expr(expr) else {
        return false;
    };
    if p.is_zero() || !p.terms().keys().all(|m| m.values().sum::<u32>() == 2) {
        return false;
    }
    if vars.len() == 2 {
        let (x, y) = (&vars[0], &vars[1]);
        let a = poly_quad_coeff(&p, x).unwrap_or_else(Rat::zero);
        let c = poly_quad_coeff(&p, y).unwrap_or_else(Rat::zero);
        let b = poly_cross_coeff(&p, x, y);
        let Ok(disc) = Rat::from_i64(4)
            .checked_mul(&a)
            .and_then(|v| v.checked_mul(&c))
            .and_then(|v| v.checked_sub(&b.checked_mul(&b)?))
        else {
            return false;
        };
        return a.is_positive() && disc.is_positive();
    }
    p.terms()
        .iter()
        .all(|(m, coeff)| m.len() == 1 && m.values().next() == Some(&2) && coeff.is_positive())
        && vars
            .iter()
            .all(|v| poly_quad_coeff(&p, v).is_some_and(|w| w.is_positive()))
}

/// Proves `opt_argmin` of `(x-p)^2+(y-q)^2` over `{L(x,y) <= 0, D(x,y) <= 0}` via KKT SoS identity.
fn verify_disk_halfplane_qp(mv: &MultivarOpt, val: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    if !mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() || mv.ineqs.len() != 2 {
        return false;
    }
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let (Some(xs), Some(ys)) = (env.get(x), env.get(y)) else {
        return false;
    };
    let dx = Expr::add(vec![
        Expr::Symbol(x.clone()),
        Expr::mul(vec![Expr::int(-1), xs.clone()]),
    ]);
    let dy = Expr::add(vec![
        Expr::Symbol(y.clone()),
        Expr::mul(vec![Expr::int(-1), ys.clone()]),
    ]);
    let sos = Expr::add(vec![
        Expr::pow(dx, Expr::int(2)),
        Expr::pow(dy, Expr::int(2)),
    ]);
    let rem = Expr::add(vec![
        mv.obj.clone(),
        Expr::mul(vec![Expr::int(-1), val.clone()]),
        Expr::mul(vec![Expr::int(-1), sos]),
    ]);
    for ineq in &mv.ineqs {
        let Some(slack) = nonneg_slack_expr(ineq) else {
            continue;
        };
        let Ok(Some(sp)) = MultiPoly::from_expr(&slack) else {
            continue;
        };
        if !sp.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            continue;
        }
        if let Some(lam) = positive_const_ratio(&rem, &slack, &mv.vars)
            && eval::eval_diff_is_zero(&rem, &Expr::mul(vec![lam, slack]))
        {
            return true;
        }
    }
    false
}

/// Proves 2D Rayleigh quotient `max/min Q1(x,y)` subject to `Q2(x,y) = R` via PSD form.
fn verify_rayleigh_2d(mv: &MultivarOpt, val: &Expr) -> bool {
    let Some((q1, q2, ratio)) = parse_rayleigh_2d(mv, val) else {
        return false;
    };
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let combine = |cx: u32, cy: u32| -> Option<QuadSurd> {
        let a1 = homog_coeff(&q1, x, y, cx, cy);
        let scaled = ratio.checked_mul(&homog_coeff(&q2, x, y, cx, cy)).ok()?;
        if mv.kind.is_min() {
            a1.checked_sub(&scaled).ok()
        } else {
            scaled.checked_sub(&a1).ok()
        }
    };
    let (Some(a), Some(b), Some(c)) = (combine(2, 0), combine(1, 1), combine(0, 2)) else {
        return false;
    };
    let (Ok(sa), Ok(sc)) = (a.sign_real(), c.sign_real()) else {
        return false;
    };
    let Ok(disc) = QuadSurd::from_rat(&Rat::from_i64(4))
        .checked_mul(&a)
        .and_then(|t| t.checked_mul(&c))
        .and_then(|t| t.checked_sub(&b.checked_mul(&b)?))
    else {
        return false;
    };
    sa != Ordering::Less
        && sc != Ordering::Less
        && disc.sign_real().is_ok_and(|s| s != Ordering::Less)
}

fn parse_rayleigh_2d(mv: &MultivarOpt, val: &Expr) -> Option<(MultiPoly, MultiPoly, QuadSurd)> {
    if mv.vars.len() != 2 || mv.eqs.len() != 1 || !mv.ineqs.is_empty() || !mv.neqs.is_empty() {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &mv.eqs[0] else {
        return None;
    };
    let r_val = exact_eval::constant_rational(r).filter(Rat::is_positive)?;
    if !is_pos_def_homog_quad(l, &mv.vars) {
        return None;
    }
    let v_surd = exact_eval::constant_expr_value(val)?;
    let (q1, q2) = (
        MultiPoly::from_expr(&mv.obj).ok()??,
        MultiPoly::from_expr(l).ok()??,
    );
    if !q1.terms().keys().all(|m| m.values().sum::<u32>() == 2) {
        return None;
    }
    Some((
        q1,
        q2,
        v_surd.checked_div(&QuadSurd::from_rat(&r_val)).ok()?,
    ))
}

fn homog_coeff(p: &MultiPoly, x: &SymbolId, y: &SymbolId, cx: u32, cy: u32) -> QuadSurd {
    let mut m = BTreeMap::new();
    if cx > 0 {
        m.insert(x.clone(), cx);
    }
    if cy > 0 {
        m.insert(y.clone(), cy);
    }
    QuadSurd::from_rat(p.terms().get(&m).unwrap_or(&Rat::zero()))
}

pub(super) fn poly_quad_coeff(p: &MultiPoly, v: &SymbolId) -> Option<Rat> {
    let mut m = BTreeMap::new();
    m.insert(v.clone(), 2);
    p.terms().get(&m).cloned()
}

pub(super) fn poly_lin_coeff(p: &MultiPoly, v: &SymbolId) -> Rat {
    let mut m = BTreeMap::new();
    m.insert(v.clone(), 1);
    p.terms().get(&m).cloned().unwrap_or_else(Rat::zero)
}

pub(super) fn poly_cross_coeff(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> Rat {
    let mut m = BTreeMap::new();
    m.insert(x.clone(), 1);
    m.insert(y.clone(), 1);
    p.terms().get(&m).cloned().unwrap_or_else(Rat::zero)
}

fn nonneg_slack_expr(rel: &Expr) -> Option<Expr> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    match op {
        RelOp::Le | RelOp::Lt => Some(Expr::add(vec![
            r.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), l.as_ref().clone()]),
        ])),
        RelOp::Ge | RelOp::Gt => Some(Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ])),
        _ => None,
    }
}

fn positive_const_ratio(lhs: &Expr, rhs: &Expr, vars: &[SymbolId]) -> Option<Expr> {
    for k in 0..=4i64 {
        let mut env = BTreeMap::new();
        for (i, v) in vars.iter().enumerate() {
            env.insert(v.clone(), Expr::int(k + (i as i64) * 3 + 1));
        }
        let lv = exact_eval::constant_expr_value(&subst_many(lhs, &env))?;
        let rv = exact_eval::constant_expr_value(&subst_many(rhs, &env))?;
        if rv.is_zero() {
            continue;
        }
        let ratio = lv.checked_div(&rv).ok()?;
        if ratio.sign_real().ok() == Some(Ordering::Greater) {
            return Some(ratio.to_expr());
        }
        return None;
    }
    None
}
