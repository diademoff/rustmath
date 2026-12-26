//! Family D3 (ray quantifiers): Parabola elimination and `forall x, y` order implications.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Endpoint, Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_quant::{split_eq_and_ineq_pair, unique_param};
use super::v43_param_ext_util::{
    certified_uni_roots, diff_expr, flip_op, func_call_args, mp_to_uni, rel_holds, sort_surds,
    surd_cell_samples,
};

pub(super) fn try_r2_ray_quant(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_exists_r2_parabola_elim(input, tv).or_else(|| try_forall_xy_order_implies(input, tv))
}

fn try_exists_r2_parabola_elim(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [binder, Expr::System(items)] = func_call_args(input, "exists_rel", 2)? else {
        return None;
    };
    let [tup, sr2] = func_call_args(binder, "set_in", 2)? else {
        return None;
    };
    func_call_args(sr2, "set_R2", 1)?;
    let [Expr::Symbol(x), Expr::Symbol(y)] = func_call_args(tup, "tuple_expr", 2)? else {
        return None;
    };
    let param = unique_param(&Expr::System(items.clone()), &[x, y], tv)?;
    let (eq_mp, ineq_mp, iop) = split_eq_and_ineq_pair(items)?;
    if eq_mp.degree_in(y) != 1 || eq_mp.coeffs_in(y).get(&1)?.as_constant().is_none() {
        return None;
    }
    let c_y = eq_mp.coeffs_in(y).get(&1)?.as_constant()?.clone();
    let y_expr = eq_mp
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_scale(&c_y.neg_val().checked_recip().ok()?)
        .ok()?;
    let ineq_sub = ineq_mp.substitute_var(y, &y_expr).ok()?;
    let cs = ineq_sub.coeffs_in(x);
    if ineq_sub.degree_in(x) != 4
        || !cs.get(&3).is_none_or(MultiPoly::is_zero)
        || !cs.get(&1).is_none_or(MultiPoly::is_zero)
    {
        return None;
    }
    let a = mp_to_uni(cs.get(&4)?, &param)?;
    let b = mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &param)?;
    let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    Some((
        param,
        solve_quad_exists_on_ray(&a, &b, &c, iop, &Rat::zero(), true)?,
    ))
}

fn solve_quad_exists_on_ray(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    op: RelOp,
    lo: &Rat,
    lo_incl: bool,
) -> Option<Vec<Interval>> {
    let disc = b
        .checked_mul(b)
        .ok()?
        .checked_sub(
            &a.checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let at_lo = a
        .checked_scale(&lo.checked_mul(lo).ok()?)
        .ok()?
        .checked_add(&b.checked_scale(lo).ok()?)
        .ok()?
        .checked_add(c)
        .ok()?;
    let vert_at_lo = a
        .checked_scale(&lo.checked_mul(&Rat::from_i64(2)).ok()?)
        .ok()?
        .checked_add(b)
        .ok()?;
    let mut crit = Vec::new();
    for cp in [a, b, c, &disc, &at_lo, &vert_at_lo] {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let lo_s = QuadSurd::from_rat(lo);
    let check = |pv: &QuadSurd| -> Option<bool> {
        quad_holds_on_ray(
            &a.eval_surd(pv).ok()?,
            &b.eval_surd(pv).ok()?,
            &c.eval_surd(pv).ok()?,
            op,
            &lo_s,
            lo_incl,
        )
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn quad_holds_on_ray(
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
            quad_holds_on_ray(&neg_s(a)?, &neg_s(b)?, &neg_s(c)?, flip_op(op), lo, incl)
        }
        Ordering::Greater => {
            if matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
                return Some(true);
            }
            let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
            let v = neg_s(b)?.checked_div(&two_a).ok()?;
            let (inf_pt, att) = if v.cmp_real(lo).ok()? == Ordering::Greater {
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
        Ordering::Equal => lin_holds_on_ray(b, c, op, lo, incl),
    }
}

fn lin_holds_on_ray(
    b: &QuadSurd,
    c: &QuadSurd,
    op: RelOp,
    lo: &QuadSurd,
    incl: bool,
) -> Option<bool> {
    let z = QuadSurd::from_rat(&Rat::zero());
    match b.sign_real().ok()? {
        Ordering::Equal => Some(rel_holds(op, c.sign_real().ok()?)),
        Ordering::Less => lin_holds_on_ray(
            &z.checked_sub(b).ok()?,
            &z.checked_sub(c).ok()?,
            flip_op(op),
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

fn try_forall_xy_order_implies(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [bx, inner] = func_call_args(input, "forall_rel", 2)? else {
        return None;
    };
    let [by, imp] = func_call_args(inner, "forall_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sx] = func_call_args(bx, "set_in", 2)? else {
        return None;
    };
    let [Expr::Symbol(y), sy] = func_call_args(by, "set_in", 2)? else {
        return None;
    };
    func_call_args(sx, "set_R", 1)?;
    func_call_args(sy, "set_R", 1)?;
    let [ant, Expr::Rel(RelOp::Gt, cl, cr)] = func_call_args(imp, "implies_rel", 2)? else {
        return None;
    };
    if cl.as_ref() != &Expr::Symbol(x.clone()) || cr.as_ref() != &Expr::Symbol(y.clone()) {
        return None;
    }
    let [Expr::Rel(px_op, pxl, pxr), Expr::Rel(q_op, ql, qr)] = func_call_args(ant, "and_rel", 2)?
    else {
        return None;
    };
    let x_inf = inf_of_poly_rel(&UniPoly::from_expr(&diff_expr(pxl, pxr), x).ok()??, *px_op)?;
    let param = unique_param(
        &Expr::rel(*q_op, ql.as_ref().clone(), qr.as_ref().clone()),
        &[y],
        tv,
    )?;
    let q_mp = MultiPoly::from_expr(&diff_expr(ql, qr)).ok()??;
    if q_mp.degree_in(y) > 2 {
        return None;
    }
    let cs = q_mp.coeffs_in(y);
    let a = mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), &param)?;
    let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    let not_hold = solve_quad_exists_on_ray(&a, &b, &c, *q_op, &x_inf, false)?;
    Some((param, complement_intervals(&not_hold)?))
}

fn inf_of_poly_rel(u: &UniPoly, op: RelOp) -> Option<Rat> {
    let crit = certified_uni_roots(u)?;
    let probes = surd_cell_samples(&crit)?;
    if rel_holds(op, u.eval_surd(&probes[0]).ok()?.sign_real().ok()?) {
        return None;
    }
    for (i, r) in crit.iter().enumerate() {
        if rel_holds(op, u.eval_surd(r).ok()?.sign_real().ok()?)
            || rel_holds(op, u.eval_surd(&probes[i + 1]).ok()?.sign_real().ok()?)
        {
            return r.b().is_zero().then(|| r.a().clone());
        }
    }
    None
}

fn complement_intervals(ivs: &[Interval]) -> Option<Vec<Interval>> {
    let mut crit = Vec::new();
    for iv in ivs {
        if let Endpoint::Finite(e) = iv.lower().endpoint() {
            crit.push(QuadSurd::try_from_expr(e).ok()??);
        }
        if let Endpoint::Finite(e) = iv.upper().endpoint() {
            crit.push(QuadSurd::try_from_expr(e).ok()??);
        }
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let open_h = probes
        .iter()
        .map(|p| Some(!pt_in_intervals(ivs, p)?))
        .collect::<Option<Vec<_>>>()?;
    let pt_h = crit
        .iter()
        .map(|p| Some(!pt_in_intervals(ivs, p)?))
        .collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn pt_in_intervals(ivs: &[Interval], pt: &QuadSurd) -> Option<bool> {
    for iv in ivs {
        let above = match iv.lower().endpoint() {
            Endpoint::NegInf => true,
            Endpoint::PosInf => false,
            Endpoint::Finite(e) => match pt.cmp_real(&QuadSurd::try_from_expr(e).ok()??).ok()? {
                Ordering::Greater => true,
                Ordering::Equal => iv.lower().is_inclusive(),
                Ordering::Less => false,
            },
        };
        let below = match iv.upper().endpoint() {
            Endpoint::PosInf => true,
            Endpoint::NegInf => false,
            Endpoint::Finite(e) => match pt.cmp_real(&QuadSurd::try_from_expr(e).ok()??).ok()? {
                Ordering::Less => true,
                Ordering::Equal => iv.upper().is_inclusive(),
                Ordering::Greater => false,
            },
        };
        if above && below {
            return Some(true);
        }
    }
    Some(false)
}
