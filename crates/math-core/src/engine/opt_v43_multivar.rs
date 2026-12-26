//! Direct quadratic and algebraic multivariable optimization solvers:
//! Cauchy-Schwarz, positive-definite ellipsoids, disk+halfplane QP, and 2D Rayleigh.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::trig_v43_interval_verify;

use super::super::eval_point::substitute_many;
use super::helpers::{
    const_rat, eval_clean, poly_const, poly_cross_coeff, poly_lin_coeff, poly_quad_coeff,
    rat_to_expr,
};
use super::multivar_ext::solve_multivar_ext;
use super::parse::MultivarOpt;
use super::parse_mv::encode_mv_result;

/// Dispatches all direct algebraic and geometric multivariable solvers.
pub(super) fn solve_multivar(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    solve_cauchy_schwarz(mv)
        .or_else(|| solve_ellipsoid_linear(mv))
        .or_else(|| solve_disk_halfplane_qp(mv))
        .or_else(|| solve_rayleigh_2d(mv))
        .or_else(|| solve_multivar_ext(mv))
}

/// Solves `min sum w_i x_i^2` (or `sqrt(...)`) subject to `sum a_i x_i = d`.
fn solve_cauchy_schwarz(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if !mv.kind.is_min() || mv.eqs.len() != 1 || !mv.ineqs.is_empty() || !mv.neqs.is_empty() {
        return None;
    }
    let (is_sqrt, inner_obj) = match &mv.obj {
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => (true, &a[0]),
        other => (false, other),
    };
    let Expr::Rel(RelOp::Eq, l, r) = &mv.eqs[0] else {
        return None;
    };
    let lin = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (lin_p, obj_p) = (
        MultiPoly::from_expr(&lin).ok()??,
        MultiPoly::from_expr(inner_obj).ok()??,
    );
    if !lin_p.terms().keys().all(|m| m.values().sum::<u32>() <= 1)
        || !obj_p
            .terms()
            .keys()
            .all(|m| m.len() == 1 && m.values().next() == Some(&2))
    {
        return None;
    }
    let d = poly_const(&lin_p).neg_val();
    let mut denom = Rat::zero();
    let mut ratios = Vec::with_capacity(mv.vars.len());
    for v in &mv.vars {
        let w = poly_quad_coeff(&obj_p, v).filter(Rat::is_positive)?;
        let a = poly_lin_coeff(&lin_p, v);
        let a_over_w = a.checked_div(&w).ok()?;
        denom = denom.checked_add(&a.checked_mul(&a_over_w).ok()?).ok()?;
        ratios.push((v.clone(), a_over_w));
    }
    if !denom.is_positive() {
        return None;
    }
    let mut env = BTreeMap::new();
    for (v, r_v) in ratios {
        let xs = d.checked_mul(&r_v).ok()?.checked_div(&denom).ok()?;
        env.insert(v, eval_clean(&rat_to_expr(&xs)));
    }
    let val_sq = d.checked_mul(&d).ok()?.checked_div(&denom).ok()?;
    let val = if is_sqrt {
        eval_clean(&Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&val_sq)]))
    } else {
        eval_clean(&rat_to_expr(&val_sq))
    };
    encode_mv_result(mv, val, &env, Vec::new())
}

/// Solves `max/min linear(x)` subject to positive-definite `Q(x) = R` or `Q(x) <= R`.
fn solve_ellipsoid_linear(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if !mv.neqs.is_empty() || mv.eqs.len() + mv.ineqs.len() != 1 {
        return None;
    }
    let (q_expr, r_expr) = match (mv.eqs.as_slice(), mv.ineqs.as_slice()) {
        ([Expr::Rel(RelOp::Eq, l, r)], []) => (l.as_ref(), r.as_ref()),
        ([], [Expr::Rel(RelOp::Le, l, r)]) => (l.as_ref(), r.as_ref()),
        ([], [Expr::Rel(RelOp::Ge, l, r)]) => (r.as_ref(), l.as_ref()),
        _ => return None,
    };
    let r_val = const_rat(r_expr).filter(Rat::is_positive)?;
    let (qp, lp) = (
        MultiPoly::from_expr(q_expr).ok()??,
        MultiPoly::from_expr(&mv.obj).ok()??,
    );
    if !qp.terms().keys().all(|m| m.values().sum::<u32>() == 2)
        || !lp.terms().keys().all(|m| m.values().sum::<u32>() <= 1)
    {
        return None;
    }
    let c0 = poly_const(&lp);
    let (u_vec, c_dot_u) = solve_pos_def_grad(&qp, &lp, &mv.vars)?;
    if !c_dot_u.is_positive() {
        return None;
    }
    let v_sq = r_val.checked_mul(&c_dot_u).ok()?;
    let amp = QuadSurd::from_sqrt_rat(&v_sq).ok()?;
    let sign = if mv.kind.is_min() {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    let signed_amp = amp.checked_mul(&QuadSurd::from_rat(&sign)).ok()?;
    let val_surd = QuadSurd::from_rat(&c0).checked_add(&signed_amp).ok()?;
    let mut env = BTreeMap::new();
    for (v, u_i) in mv.vars.iter().zip(u_vec) {
        let num = QuadSurd::from_rat(&r_val.checked_mul(&u_i).ok()?.checked_mul(&sign).ok()?);
        let coord = num.checked_div(&amp).ok()?;
        env.insert(v.clone(), eval_clean(&coord.to_expr()));
    }
    encode_mv_result(mv, eval_clean(&val_surd.to_expr()), &env, Vec::new())
}

fn solve_pos_def_grad(
    qp: &MultiPoly,
    lp: &MultiPoly,
    vars: &[SymbolId],
) -> Option<(Vec<Rat>, Rat)> {
    if vars.len() == 2 {
        return solve_pos_def_grad_2d(qp, lp, &vars[0], &vars[1]);
    }
    if !qp
        .terms()
        .keys()
        .all(|m| m.len() == 1 && m.values().next() == Some(&2))
    {
        return None;
    }
    let (mut u, mut dot) = (Vec::with_capacity(vars.len()), Rat::zero());
    for v in vars {
        let w = poly_quad_coeff(qp, v).filter(Rat::is_positive)?;
        let ci = poly_lin_coeff(lp, v);
        let ui = ci.checked_div(&w).ok()?;
        dot = dot.checked_add(&ci.checked_mul(&ui).ok()?).ok()?;
        u.push(ui);
    }
    Some((u, dot))
}

fn solve_pos_def_grad_2d(
    qp: &MultiPoly,
    lp: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Vec<Rat>, Rat)> {
    let (a, c) = (poly_quad_coeff(qp, x)?, poly_quad_coeff(qp, y)?);
    let hb = poly_cross_coeff(qp, x, y)
        .checked_div(&Rat::from_i64(2))
        .ok()?;
    let det = a
        .checked_mul(&c)
        .ok()?
        .checked_sub(&hb.checked_mul(&hb).ok()?)
        .ok()?;
    if !a.is_positive() || !det.is_positive() {
        return None;
    }
    let (c1, c2) = (poly_lin_coeff(lp, x), poly_lin_coeff(lp, y));
    let u1 = c
        .checked_mul(&c1)
        .ok()?
        .checked_sub(&hb.checked_mul(&c2).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let u2 = a
        .checked_mul(&c2)
        .ok()?
        .checked_sub(&hb.checked_mul(&c1).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let dot = c1
        .checked_mul(&u1)
        .ok()?
        .checked_add(&c2.checked_mul(&u2).ok()?)
        .ok()?;
    Some((vec![u1, u2], dot))
}

/// Solves `opt_argmin` of `(x-p)^2 + (y-q)^2 + c0` over `{L(x,y) <= 0, D(x,y) <= 0}`.
fn solve_disk_halfplane_qp(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if !mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() || mv.ineqs.len() != 2 {
        return None;
    }
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let obj_p = MultiPoly::from_expr(&mv.obj).ok()??;
    if poly_quad_coeff(&obj_p, x)? != Rat::one()
        || poly_quad_coeff(&obj_p, y)? != Rat::one()
        || !poly_cross_coeff(&obj_p, x, y).is_zero()
    {
        return None;
    }
    let two = Rat::from_i64(2);
    let px = poly_lin_coeff(&obj_p, x).neg_val().checked_div(&two).ok()?;
    let py = poly_lin_coeff(&obj_p, y).neg_val().checked_div(&two).ok()?;
    for (idx, ineq) in mv.ineqs.iter().enumerate() {
        let Some((a, b, c)) = linear_le_zero(ineq, x, y) else {
            continue;
        };
        let eval_c = a
            .checked_mul(&px)
            .ok()?
            .checked_add(&b.checked_mul(&py).ok()?)
            .ok()?
            .checked_add(&c)
            .ok()?;
        if !eval_c.is_positive() {
            continue;
        }
        let norm_sq = a
            .checked_mul(&a)
            .ok()?
            .checked_add(&b.checked_mul(&b).ok()?)
            .ok()?;
        let t = eval_c.checked_div(&norm_sq).ok()?;
        let xs = px.checked_sub(&t.checked_mul(&a).ok()?).ok()?;
        let ys = py.checked_sub(&t.checked_mul(&b).ok()?).ok()?;
        let mut env = BTreeMap::new();
        env.insert(x.clone(), eval_clean(&rat_to_expr(&xs)));
        env.insert(y.clone(), eval_clean(&rat_to_expr(&ys)));
        if rel_holds_simple(&mv.ineqs[1 - idx], &env) {
            let val = eval_clean(&substitute_many(&mv.obj, &env));
            return encode_mv_result(mv, val, &env, Vec::new());
        }
    }
    None
}

fn linear_le_zero(rel: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let diff = match op {
        RelOp::Le | RelOp::Lt => Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]),
        RelOp::Ge | RelOp::Gt => Expr::add(vec![
            r.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), l.as_ref().clone()]),
        ]),
        _ => return None,
    };
    let p = MultiPoly::from_expr(&diff).ok()??;
    if !p.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
        return None;
    }
    let (a, b, c) = (poly_lin_coeff(&p, x), poly_lin_coeff(&p, y), poly_const(&p));
    (!(a.is_zero() && b.is_zero())).then_some((a, b, c))
}

fn rel_holds_simple(rel: &Expr, env: &BTreeMap<SymbolId, Expr>) -> bool {
    let Expr::Rel(op, l, r) = rel else {
        return false;
    };
    let sl = eval_clean(&substitute_many(l, env));
    let sr = eval_clean(&substitute_many(r, env));
    let Some(ord) = trig_v43_interval_verify::cmp_const_real(&sl, &sr) else {
        return false;
    };
    match op {
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Ge => ord != Ordering::Less,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
    }
}

/// Solves 2D Rayleigh quotient `max/min Q1(x, y)` subject to `Q2(x, y) = R`.
fn solve_rayleigh_2d(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if mv.vars.len() != 2 || mv.eqs.len() != 1 || !mv.ineqs.is_empty() || !mv.neqs.is_empty() {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &mv.eqs[0] else {
        return None;
    };
    let r_val = const_rat(r).filter(Rat::is_positive)?;
    let (q1, q2) = (
        MultiPoly::from_expr(&mv.obj).ok()??,
        MultiPoly::from_expr(l).ok()??,
    );
    if !q1.terms().keys().all(|m| m.values().sum::<u32>() == 2)
        || !q2.terms().keys().all(|m| m.values().sum::<u32>() == 2)
    {
        return None;
    }
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let (a1, b1, c1) = quad2d_triple(&q1, x, y);
    let (a2, b2, c2) = quad2d_triple(&q2, x, y);
    let det2 = a2
        .checked_mul(&c2)
        .ok()?
        .checked_sub(&b2.checked_mul(&b2).ok()?)
        .ok()?;
    if !a2.is_positive() || !det2.is_positive() {
        return None;
    }
    let (lam, ux, uy) = solve_rayleigh_eigen(a1, b1, c1, a2, b2, c2, det2, mv.kind.is_min())?;
    let val = eval_clean(&lam.checked_mul(&QuadSurd::from_rat(&r_val)).ok()?.to_expr());
    let mut raw_env = BTreeMap::new();
    raw_env.insert(x.clone(), ux.to_expr());
    raw_env.insert(y.clone(), uy.to_expr());
    let q2_u = eval_clean(&substitute_many(l, &raw_env));
    let scale = Expr::func(
        FuncKind::Sqrt,
        vec![eval_clean(&Expr::mul(vec![
            rat_to_expr(&r_val),
            Expr::pow(q2_u, Expr::int(-1)),
        ]))],
    );
    let mut env = BTreeMap::new();
    env.insert(
        x.clone(),
        eval_clean(&Expr::mul(vec![ux.to_expr(), scale.clone()])),
    );
    env.insert(y.clone(), eval_clean(&Expr::mul(vec![uy.to_expr(), scale])));
    encode_mv_result(mv, val, &env, Vec::new())
}

#[allow(clippy::too_many_arguments)]
fn solve_rayleigh_eigen(
    a1: Rat,
    b1: Rat,
    c1: Rat,
    a2: Rat,
    b2: Rat,
    c2: Rat,
    det2: Rat,
    is_min: bool,
) -> Option<(QuadSurd, QuadSurd, QuadSurd)> {
    let two = Rat::from_i64(2);
    let b12 = two.checked_mul(&b1).ok()?.checked_mul(&b2).ok()?;
    let mid = a1
        .checked_mul(&c2)
        .ok()?
        .checked_add(&c1.checked_mul(&a2).ok()?)
        .ok()?
        .checked_sub(&b12)
        .ok()?
        .neg_val();
    let det1 = a1
        .checked_mul(&c1)
        .ok()?
        .checked_sub(&b1.checked_mul(&b1).ok()?)
        .ok()?;
    let four_d = Rat::from_i64(4)
        .checked_mul(&det2)
        .ok()?
        .checked_mul(&det1)
        .ok()?;
    let disc = mid.checked_mul(&mid).ok()?.checked_sub(&four_d).ok()?;
    if disc.is_negative() {
        return None;
    }
    let sqrt_d = QuadSurd::from_sqrt_rat(&disc).ok()?;
    let denom = QuadSurd::from_rat(&two.checked_mul(&det2).ok()?);
    let neg_m = QuadSurd::from_rat(&mid.neg_val());
    let lam = if is_min {
        neg_m.checked_sub(&sqrt_d).ok()?.checked_div(&denom).ok()?
    } else {
        neg_m.checked_add(&sqrt_d).ok()?.checked_div(&denom).ok()?
    };
    let (ux, uy) = rayleigh_eigenvector(&lam, &a1, &b1, &a2, &b2)?;
    Some((lam, ux, uy))
}

fn rayleigh_eigenvector(
    lam: &QuadSurd,
    a1: &Rat,
    b1: &Rat,
    a2: &Rat,
    b2: &Rat,
) -> Option<(QuadSurd, QuadSurd)> {
    let r11 = QuadSurd::from_rat(a1)
        .checked_sub(&lam.checked_mul(&QuadSurd::from_rat(a2)).ok()?)
        .ok()?;
    let r12 = QuadSurd::from_rat(b1)
        .checked_sub(&lam.checked_mul(&QuadSurd::from_rat(b2)).ok()?)
        .ok()?;
    if !r11.is_zero() || !r12.is_zero() {
        let neg_r12 = QuadSurd::from_rat(&Rat::zero()).checked_sub(&r12).ok()?;
        Some((neg_r12, r11))
    } else {
        Some((
            QuadSurd::from_rat(&Rat::one()),
            QuadSurd::from_rat(&Rat::zero()),
        ))
    }
}

fn quad2d_triple(p: &MultiPoly, x: &SymbolId, y: &SymbolId) -> (Rat, Rat, Rat) {
    let a = poly_quad_coeff(p, x).unwrap_or_else(Rat::zero);
    let c = poly_quad_coeff(p, y).unwrap_or_else(Rat::zero);
    let b = poly_cross_coeff(p, x, y)
        .checked_div(&Rat::from_i64(2))
        .unwrap_or_else(|_| Rat::zero());
    (a, b, c)
}
