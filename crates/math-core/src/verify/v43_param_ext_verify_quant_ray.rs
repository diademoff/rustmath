//! Independent verifier for Family D3 Part 1b: parabola `R^2` elimination,
//! `forall x, y` order implication, and exact quadratic ray-existence tests.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant::{v_split_eq_ineq, v_unique_param};
use super::v43_param_ext_verify_util::{
    v_certified_roots, v_diff_expr, v_flip_op, v_func_args, v_mp_to_uni, v_rat_cell_samples,
    v_rel_holds,
};

pub(super) fn verify_exists_r2_parabola(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, iop, a, b, c) = parse_r2_parabola(ctx)?;
    let disc = v_quad_disc_uni(&a, &b, &c)?;
    let crit_polys = vec![a.clone(), b.clone(), c.clone(), disc];
    let zero_s = QuadSurd::from_rat(&Rat::zero());
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| {
            v_quad_exists_ray(
                &a.eval_surd(pv).ok()?,
                &b.eval_surd(pv).ok()?,
                &c.eval_surd(pv).ok()?,
                iop,
                &zero_s,
                true,
            )
        },
    ))
}

fn parse_r2_parabola(
    ctx: &VerificationContext<'_>,
) -> Option<(SymbolId, RelOp, UniPoly, UniPoly, UniPoly)> {
    let [binder, Expr::System(items)] = v_func_args(ctx.original_problem, "exists_rel", 2)? else {
        return None;
    };
    let [tup, sr2] = v_func_args(binder, "set_in", 2)? else {
        return None;
    };
    v_func_args(sr2, "set_R2", 1)?;
    let [Expr::Symbol(x), Expr::Symbol(y)] = v_func_args(tup, "tuple_expr", 2)? else {
        return None;
    };
    let param = v_unique_param(&Expr::System(items.clone()), &[x, y], ctx.target_var)?;
    let (eq_mp, ineq_mp, iop) = v_split_eq_ineq(items)?;
    if eq_mp.degree_in(y) != 1 || eq_mp.coeffs_in(y).get(&1)?.as_constant().is_none() {
        return None;
    }
    let cy = eq_mp.coeffs_in(y).get(&1)?.as_constant()?.clone();
    let y_e = eq_mp
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_scale(&cy.neg_val().checked_recip().ok()?)
        .ok()?;
    let sub = ineq_mp.substitute_var(y, &y_e).ok()?;
    let cs = sub.coeffs_in(x);
    if sub.degree_in(x) != 4
        || !cs.get(&3).is_none_or(MultiPoly::is_zero)
        || !cs.get(&1).is_none_or(MultiPoly::is_zero)
    {
        return None;
    }
    Some((
        param.clone(),
        iop,
        v_mp_to_uni(cs.get(&4)?, &param)?,
        v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &param)?,
        v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?,
    ))
}

pub(super) fn verify_forall_xy_order(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, qop, x_inf, a, b, c) = parse_forall_xy_order(ctx)?;
    let disc = v_quad_disc_uni(&a, &b, &c)?;
    let at_lo = a
        .checked_scale(&x_inf.checked_mul(&x_inf).ok()?)
        .ok()?
        .checked_add(&b.checked_scale(&x_inf).ok()?)
        .ok()?
        .checked_add(&c)
        .ok()?;
    let vlo = a
        .checked_scale(&x_inf.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?
        .checked_add(&b)
        .ok()?;
    let crit_polys = vec![a.clone(), b.clone(), c.clone(), disc, at_lo, vlo];
    let lo_s = QuadSurd::from_rat(&x_inf);
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| {
            Some(!v_quad_exists_ray(
                &a.eval_surd(pv).ok()?,
                &b.eval_surd(pv).ok()?,
                &c.eval_surd(pv).ok()?,
                qop,
                &lo_s,
                false,
            )?)
        },
    ))
}

fn parse_forall_xy_order(
    ctx: &VerificationContext<'_>,
) -> Option<(SymbolId, RelOp, Rat, UniPoly, UniPoly, UniPoly)> {
    let [bx, inner] = v_func_args(ctx.original_problem, "forall_rel", 2)? else {
        return None;
    };
    let [by, imp] = v_func_args(inner, "forall_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sx] = v_func_args(bx, "set_in", 2)? else {
        return None;
    };
    let [Expr::Symbol(y), sy] = v_func_args(by, "set_in", 2)? else {
        return None;
    };
    v_func_args(sx, "set_R", 1)?;
    v_func_args(sy, "set_R", 1)?;
    let [ant, Expr::Rel(RelOp::Gt, cl, cr)] = v_func_args(imp, "implies_rel", 2)? else {
        return None;
    };
    if cl.as_ref() != &Expr::Symbol(x.clone()) || cr.as_ref() != &Expr::Symbol(y.clone()) {
        return None;
    }
    let [Expr::Rel(pxop, pxl, pxr), Expr::Rel(qop, ql, qr)] = v_func_args(ant, "and_rel", 2)?
    else {
        return None;
    };
    let x_inf = v_inf_poly_rel(&UniPoly::from_expr(&v_diff_expr(pxl, pxr), x).ok()??, *pxop)?;
    let param = v_unique_param(
        &Expr::rel(*qop, ql.as_ref().clone(), qr.as_ref().clone()),
        &[y],
        ctx.target_var,
    )?;
    let qmp = MultiPoly::from_expr(&v_diff_expr(ql, qr)).ok()??;
    if qmp.degree_in(y) > 2 {
        return None;
    }
    let cs = qmp.coeffs_in(y);
    Some((
        param.clone(),
        *qop,
        x_inf,
        v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &param)?,
        v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?,
        v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?,
    ))
}

fn v_quad_disc_uni(a: &UniPoly, b: &UniPoly, c: &UniPoly) -> Option<UniPoly> {
    b.checked_mul(b)
        .ok()?
        .checked_sub(
            &a.checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()
}

fn v_inf_poly_rel(u: &UniPoly, op: RelOp) -> Option<Rat> {
    let crit = v_certified_roots(u)?;
    let probes = v_rat_cell_samples(&crit)?;
    if v_rel_holds(op, u.eval_surd(&probes[0]).ok()?.sign_real().ok()?) {
        return None;
    }
    for (i, r) in crit.iter().enumerate() {
        if v_rel_holds(op, u.eval_surd(r).ok()?.sign_real().ok()?)
            || v_rel_holds(op, u.eval_surd(&probes[i + 1]).ok()?.sign_real().ok()?)
        {
            return r.b().is_zero().then(|| r.a().clone());
        }
    }
    None
}

fn v_quad_exists_ray(
    a: &QuadSurd,
    b: &QuadSurd,
    c: &QuadSurd,
    op: RelOp,
    lo: &QuadSurd,
    incl: bool,
) -> Option<bool> {
    let z = QuadSurd::from_rat(&Rat::zero());
    let neg_s = |s: &QuadSurd| z.checked_sub(s).ok();
    match a.sign_real().ok()? {
        Ordering::Less => {
            v_quad_exists_ray(&neg_s(a)?, &neg_s(b)?, &neg_s(c)?, v_flip_op(op), lo, incl)
        }
        Ordering::Greater => {
            if matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
                return Some(true);
            }
            let v = neg_s(b)?
                .checked_div(&a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?)
                .ok()?;
            let (inf_pt, att) = if compare_surds(&v, lo)? == Ordering::Greater {
                (v, true)
            } else {
                (lo.clone(), incl)
            };
            let ord = a
                .checked_mul(&inf_pt.checked_mul(&inf_pt).ok()?)
                .ok()?
                .checked_add(&b.checked_mul(&inf_pt).ok()?)
                .ok()?
                .checked_add(c)
                .ok()?
                .sign_real()
                .ok()?;
            Some(match op {
                RelOp::Lt => ord == Ordering::Less,
                RelOp::Le | RelOp::Eq => ord == Ordering::Less || (ord == Ordering::Equal && att),
                _ => false,
            })
        }
        Ordering::Equal => v_lin_exists_ray(b, c, op, lo, incl),
    }
}

fn v_lin_exists_ray(
    b: &QuadSurd,
    c: &QuadSurd,
    op: RelOp,
    lo: &QuadSurd,
    incl: bool,
) -> Option<bool> {
    let z = QuadSurd::from_rat(&Rat::zero());
    match b.sign_real().ok()? {
        Ordering::Equal => Some(v_rel_holds(op, c.sign_real().ok()?)),
        Ordering::Less => v_lin_exists_ray(
            &z.checked_sub(b).ok()?,
            &z.checked_sub(c).ok()?,
            v_flip_op(op),
            lo,
            incl,
        ),
        Ordering::Greater => {
            if matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
                return Some(true);
            }
            let ord = b
                .checked_mul(lo)
                .ok()?
                .checked_add(c)
                .ok()?
                .sign_real()
                .ok()?;
            Some(match op {
                RelOp::Lt => ord == Ordering::Less,
                RelOp::Le | RelOp::Eq => ord == Ordering::Less || (ord == Ordering::Equal && incl),
                _ => false,
            })
        }
    }
}
