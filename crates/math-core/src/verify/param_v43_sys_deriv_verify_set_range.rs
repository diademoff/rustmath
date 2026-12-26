//! Independent TCB verifier helper for range inclusion and integer-parameter filters.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::{VPred1D, VQuery1D};
use super::num::{VBiPoly, v_const_rat, v_flip_op, v_int_to_rat};
use super::parse::{VVarDom, v_func_args, v_parse_binder, v_parse_var_dom, v_pick_param};
use super::pred::v_parse_rat_pred;
use super::trans::{v_log_base_int, v_rewrite_trig_poly};

pub(super) fn parse_v_range_incl(
    lhs: &Expr,
    rhs: &Expr,
    exp_p: Option<&SymbolId>,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    let [val_e, binder] = v_func_args(rhs, "set_builder", 2)? else {
        return None;
    };
    let (x, x_dom) = v_parse_binder(binder, exp_p)?;
    if x_dom.is_int || !x_dom.excl.is_empty() || x_dom.ivs.len() != 1 {
        return None;
    }
    let param = v_pick_param(val_e, &x, exp_p, target)?;
    let target_dom = v_parse_var_dom(lhs, Some(&param))?;
    if let Some(q) = parse_v_quad_range(val_e, &x, &param, &target_dom) {
        return Some((param, q));
    }
    parse_v_mobius_range(val_e, &x, &param, target_dom)
}

fn parse_v_quad_range(
    val_e: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    target_dom: &VVarDom,
) -> Option<VQuery1D> {
    let mp = MultiPoly::from_expr(val_e).ok()??;
    let bp = VBiPoly::from_multi(&mp, x, param)?;
    if bp.deg_x() != Some(2) {
        return None;
    }
    let (a_u, b_u, c_u) = (bp.coeff(2), bp.coeff(1), bp.coeff(0));
    let disc_y = VBiPoly::from_coeffs(vec![
        b_u.checked_mul(&b_u)
            .ok()?
            .checked_sub(
                &a_u.checked_mul(&c_u)
                    .ok()?
                    .checked_scale(&Rat::from_i64(4))
                    .ok()?,
            )
            .ok()?,
        a_u.checked_scale(&Rat::from_i64(4)).ok()?,
    ]);
    let rr = |op, num| VPred1D::RatRel {
        op,
        num,
        den: VBiPoly::one(),
    };
    let a_bp = VBiPoly::from_coeffs(vec![a_u]);
    Some(VQuery1D::ForAll {
        dom: target_dom.clone(),
        pred: VPred1D::Or(vec![
            VPred1D::And(vec![
                rr(RelOp::Eq, a_bp.clone()),
                rr(RelOp::Neq, VBiPoly::from_coeffs(vec![b_u])),
            ]),
            VPred1D::And(vec![rr(RelOp::Neq, a_bp), rr(RelOp::Ge, disc_y)]),
        ]),
    })
}

fn parse_v_mobius_range(
    val_e: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    target_dom: VVarDom,
) -> Option<(SymbolId, VQuery1D)> {
    let (t_sym, y_sym) = (SymbolId::new("__vrt"), SymbolId::new("__vry"));
    for use_cos in [false, true] {
        let Some(rw) = v_rewrite_trig_poly(val_e, x, &t_sym, use_cos) else {
            continue;
        };
        let Ok(Some((nm, dm))) = extract_multivar_rational(&rw) else {
            continue;
        };
        let (nb, db) = (
            VBiPoly::from_multi(&nm, &t_sym, param)?,
            VBiPoly::from_multi(&dm, &t_sym, param)?,
        );
        if nb.deg_x().unwrap_or(0) > 1 || db.deg_x().unwrap_or(0) > 1 {
            continue;
        }
        let pred = build_v_mobius_pred(&nb, &db, &y_sym, param)?;
        return Some((
            param.clone(),
            VQuery1D::ForAll {
                dom: target_dom,
                pred,
            },
        ));
    }
    None
}

fn build_v_mobius_pred(
    nb: &VBiPoly,
    db: &VBiPoly,
    y_sym: &SymbolId,
    param: &SymbolId,
) -> Option<VPred1D> {
    let (p1, p0, q1, q0) = (nb.coeff(1), nb.coeff(0), db.coeff(1), db.coeff(0));
    let det = p1
        .checked_mul(&q0)
        .ok()?
        .checked_sub(&p0.checked_mul(&q1).ok()?)
        .ok()?;
    let y = Expr::Symbol(y_sym.clone());
    let (p1e, p0e, q1e, q0e) = (
        p1.to_expr(param),
        p0.to_expr(param),
        q1.to_expr(param),
        q0.to_expr(param),
    );
    let e_lo = Expr::add(vec![
        Expr::mul(vec![Expr::int(-1), p1e.clone()]),
        p0e.clone(),
        Expr::mul(vec![y.clone(), q1e.clone()]),
        Expr::mul(vec![Expr::int(-1), y.clone(), q0e.clone()]),
    ]);
    let e_hi = Expr::add(vec![
        p1e,
        p0e,
        Expr::mul(vec![Expr::int(-1), y.clone(), q1e]),
        Expr::mul(vec![Expr::int(-1), y, q0e]),
    ]);
    Some(VPred1D::And(vec![
        VPred1D::RatRel {
            op: RelOp::Neq,
            num: VBiPoly::from_coeffs(vec![det]),
            den: VBiPoly::one(),
        },
        v_parse_rat_pred(
            RelOp::Le,
            &Expr::mul(vec![e_lo, e_hi]),
            &Expr::int(0),
            y_sym,
            param,
        )?,
    ]))
}

pub(super) fn parse_int_param_query(
    input: &Expr,
    target: Option<&SymbolId>,
) -> Option<(SymbolId, VQuery1D)> {
    let (p_opt, inner) = extract_v_int_guard(input)?;
    if let Some([b, body]) = v_func_args(inner, "forall_rel", 2) {
        let (x, dom) = v_parse_binder(b, p_opt.as_ref())?;
        let param = v_pick_param(body, &x, p_opt.as_ref(), target)?;
        let Expr::Rel(op, l, r) = body else {
            return None;
        };
        let Expr::Pow(base, exp) = l.as_ref() else {
            return None;
        };
        let (bv, rv) = (v_const_rat(base)?, v_const_rat(r)?);
        if !bv.is_positive() || bv.is_one() || !rv.is_positive() {
            return None;
        }
        let eff_op = if bv > Rat::one() { *op } else { v_flip_op(*op) };
        let pred = v_parse_rat_pred(
            eff_op,
            exp,
            &Expr::int(v_log_rat_base(&rv, &bv)?),
            &x,
            &param,
        )?;
        return Some((param, VQuery1D::ForAll { dom, pred }));
    }
    let [b, body] = v_func_args(inner, "exists_rel", 2)? else {
        return None;
    };
    let (x, dom) = v_parse_binder(b, p_opt.as_ref())?;
    let (ibody, p2) = strip_inner_v_int_guard(body, p_opt.as_ref())?;
    let param = v_pick_param(ibody, &x, p2.as_ref(), target)?;
    if let Some(pred) = parse_v_exp_iv_in(ibody, &x, &param) {
        return Some((param, VQuery1D::Exists { dom, pred }));
    }
    let (t_dom, pred) = parse_v_trig_exists(ibody, &x, &param)?;
    Some((param, VQuery1D::Exists { dom: t_dom, pred }))
}

fn extract_v_int_guard(expr: &Expr) -> Option<(Option<SymbolId>, &Expr)> {
    if let Some([l, r]) = v_func_args(expr, "and_rel", 2) {
        if let Some((p, d)) = v_parse_binder(r, None)
            && d.is_int
        {
            return Some((Some(p), l));
        }
        if let Some((p, d)) = v_parse_binder(l, None)
            && d.is_int
        {
            return Some((Some(p), r));
        }
    }
    if let Expr::System(it) = expr
        && it.len() == 2
    {
        if let Some((p, d)) = v_parse_binder(&it[0], None)
            && d.is_int
        {
            return Some((Some(p), &it[1]));
        }
        if let Some((p, d)) = v_parse_binder(&it[1], None)
            && d.is_int
        {
            return Some((Some(p), &it[0]));
        }
    }
    v_func_args(expr, "exists_rel", 2).map(|_| (None, expr))
}

fn strip_inner_v_int_guard<'a>(
    body: &'a Expr,
    outer: Option<&SymbolId>,
) -> Option<(&'a Expr, Option<SymbolId>)> {
    if let Some(p) = outer {
        return Some((body, Some(p.clone())));
    }
    let Expr::System(it) = body else { return None };
    if it.len() != 2 {
        return None;
    }
    if let Some((p, d)) = v_parse_binder(&it[1], None)
        && d.is_int
    {
        return Some((&it[0], Some(p)));
    }
    if let Some((p, d)) = v_parse_binder(&it[0], None)
        && d.is_int
    {
        return Some((&it[1], Some(p)));
    }
    None
}

fn parse_v_exp_iv_in(body: &Expr, x: &SymbolId, param: &SymbolId) -> Option<VPred1D> {
    let [val, iv_e] = v_func_args(body, "set_in", 2)? else {
        return None;
    };
    let Expr::Pow(base, exp) = val else {
        return None;
    };
    let b = v_const_rat(base)?;
    if !b.is_positive() || b.is_one() {
        return None;
    }
    let [lo_e, hi_e] = v_func_args(iv_e, "interval_cc", 2)? else {
        return None;
    };
    let (lo_r, hi_r) = (v_const_rat(lo_e)?, v_const_rat(hi_e)?);
    if !hi_r.is_positive() {
        return None;
    }
    let mut ps = Vec::new();
    if lo_r.is_positive() {
        ps.push(v_parse_rat_pred(
            if b > Rat::one() { RelOp::Ge } else { RelOp::Le },
            exp,
            &Expr::int(v_log_rat_base(&lo_r, &b)?),
            x,
            param,
        )?);
    }
    ps.push(v_parse_rat_pred(
        if b > Rat::one() { RelOp::Le } else { RelOp::Ge },
        exp,
        &Expr::int(v_log_rat_base(&hi_r, &b)?),
        x,
        param,
    )?);
    Some(VPred1D::And(ps))
}

fn v_log_rat_base(val: &Rat, base: &Rat) -> Option<i64> {
    if val.is_one() {
        return Some(0);
    }
    if base.is_integer() {
        return v_log_base_int(val, base.numer().to_i64()?);
    }
    let inv = base.checked_recip().ok()?;
    inv.is_integer()
        .then(|| v_log_base_int(val, inv.numer().to_i64()?).map(|k| -k))
        .flatten()
}

fn parse_v_trig_exists(body: &Expr, x: &SymbolId, param: &SymbolId) -> Option<(VVarDom, VPred1D)> {
    let Expr::Rel(RelOp::Eq, l, r) = body else {
        return None;
    };
    let diff = v_replace_cos_half(
        &Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]),
        x,
    );
    let t_sym = SymbolId::new("__vtc");
    for use_cos in [true, false] {
        if let Some(rw) = v_rewrite_trig_poly(&diff, x, &t_sym, use_cos)
            && let Some(p) = v_parse_rat_pred(RelOp::Eq, &rw, &Expr::int(0), &t_sym, param)
        {
            return Some((
                VVarDom::const_iv(Some((v_int_to_rat(-1), true)), Some((Rat::one(), true))),
                p,
            ));
        }
    }
    None
}

fn v_replace_cos_half(expr: &Expr, x: &SymbolId) -> Expr {
    match expr {
        Expr::Pow(b, e) if v_const_rat(e) == Some(Rat::from_i64(2)) => {
            if let Expr::Func(FuncKind::Cos, a) = b.as_ref()
                && a.len() == 1
                && let Ok(Some(u)) = UniPoly::from_expr(&a[0], x)
                && u.degree() == Some(1)
                && u.coeff(0).is_zero()
                && Rat::new(Int::one(), Int::from_i64(2)).ok() == Some(u.coeff(1))
            {
                return Expr::mul(vec![
                    Expr::rat(1, 2),
                    Expr::add(vec![
                        Expr::int(1),
                        Expr::func(FuncKind::Cos, vec![Expr::Symbol(x.clone())]),
                    ]),
                ]);
            }
            Expr::pow(v_replace_cos_half(b, x), v_replace_cos_half(e, x))
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| v_replace_cos_half(i, x)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| v_replace_cos_half(i, x)).collect()),
        _ => expr.clone(),
    }
}
