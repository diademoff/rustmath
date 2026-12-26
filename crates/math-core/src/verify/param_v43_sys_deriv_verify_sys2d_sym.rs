//! Independent TCB verifier for even-in-`x` 2D uniqueness systems:
//! conjugate-radical linear systems and bounded trigonometric `tan^2(x) + y^2 = 1`.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::cad::{VPred1D, VQuery1D, v_verify_query_1d};
use super::claim::verify_oracle_against_claimed;
use super::num::{push_crit, v_const_rat, v_int_to_rat, v_rat_to_expr};
use super::parse::VVarDom;
use super::pred::v_parse_rat_pred;
use super::subst::{v_eq_multipoly, v_replace_exact, v_solve_linear_var, v_subst};
use super::sys2d::{v_find_param, v_parse_2d_card};

pub(super) fn try_v_even_x_uniq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (tuple, sys, op, target, _) = v_parse_2d_card(ctx.original_problem)?;
    let Expr::System(eqs) = sys else { return None };
    if tuple.len() != 2 || eqs.len() != 2 || op != RelOp::Eq || target != 1 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let param = v_find_param(sys, &tuple, &SymbolId::new("__vn"), None, ctx.target_var)?;
    try_v_conj_rad(ctx, step, eqs, x, y, &param)
        .or_else(|| try_v_even_trig(ctx, step, eqs, x, y, &param))
}

fn try_v_conj_rad(
    ctx: &VerificationContext<'_>,
    step: &Step,
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let r_sym = SymbolId::new("__vr");
    let mps = v_extract_conj_polys(eqs, x, y, &r_sym)?;
    let (ye, _) = v_solve_linear_var(&mps[1], y)?;
    let (r_num, _) =
        crate::poly::rational::extract_multivar_rational(&v_subst(&mps[0].to_expr(), y, &ye))
            .ok()??;
    let (re, rden) = v_solve_linear_var(&r_num, &r_sym)?;
    let dx = SymbolId::new("__vdr");
    let q = VQuery1D::ForAll {
        dom: VVarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: VPred1D::And(vec![
            v_parse_rat_pred(RelOp::Eq, &re, &Expr::int(1), &dx, param)?,
            v_parse_rat_pred(RelOp::Neq, &rden.to_expr(), &Expr::int(0), &dx, param)?,
        ]),
    };
    Some(v_verify_query_1d(
        ctx,
        step,
        param,
        &VVarDom::all_reals(),
        &q,
    ))
}

fn v_extract_conj_polys(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    r_sym: &SymbolId,
) -> Option<Vec<MultiPoly>> {
    let rad_x = Expr::func(
        FuncKind::Sqrt,
        vec![Expr::add(vec![
            Expr::pow(Expr::Symbol(x.clone()), Expr::int(2)),
            Expr::int(1),
        ])],
    );
    let recip = Expr::pow(
        Expr::add(vec![Expr::Symbol(x.clone()), rad_x.clone()]),
        Expr::int(-1),
    );
    let conj = Expr::add(vec![
        rad_x.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(x.clone())]),
    ]);
    let mut mps = Vec::with_capacity(2);
    for eq in eqs {
        let Expr::Rel(RelOp::Eq, l, r) = eq else {
            return None;
        };
        let d = Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]);
        let mp = MultiPoly::from_expr(&v_replace_exact(
            &v_replace_exact(&d, &recip, &conj),
            &rad_x,
            &Expr::Symbol(r_sym.clone()),
        ))
        .ok()??;
        if mp.degree_in(x) != 0 || mp.degree_in(y) > 1 || mp.degree_in(r_sym) > 1 {
            return None;
        }
        mps.push(mp);
    }
    Some(mps)
}

fn try_v_even_trig(
    ctx: &VerificationContext<'_>,
    step: &Step,
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (tan_eq, other) = if has_tan_sq(&eqs[1], x) {
        (&eqs[1], &eqs[0])
    } else if has_tan_sq(&eqs[0], x) {
        (&eqs[0], &eqs[1])
    } else {
        return None;
    };
    let tan_mp = v_eq_multipoly(&clean_trig0(&v_subst(tan_eq, x, &Expr::int(0)))?)?;
    let y2m1 = MultiPoly::var(y.clone())
        .checked_pow(2)
        .ok()?
        .checked_sub(&MultiPoly::one())
        .ok()?;
    if tan_mp != y2m1 {
        return None;
    }
    let omp0 = v_eq_multipoly(&clean_trig0(&v_subst(other, x, &Expr::int(0)))?)?;
    let mut crit_p = Vec::new();
    for yv in [1i64, -1] {
        let pa = omp0
            .substitute_var(y, &MultiPoly::constant(v_int_to_rat(yv)))
            .ok()?;
        push_crit(&mut crit_p, UniPoly::from_expr(&pa.to_expr(), param).ok()??);
    }
    let u1 = UniPoly::from_expr(
        &omp0.substitute_var(y, &MultiPoly::one()).ok()?.to_expr(),
        param,
    )
    .ok()??;
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        param,
        false,
        &crit_p,
        |pv| {
            Some(
                pv.b().is_zero()
                    && u1.eval_rat(pv.a()).ok()?.is_zero()
                    && pv.a().is_positive()
                    && check_v_pos_x2_bound(other, x, y, param, pv.a()),
            )
        },
    ))
}

fn has_tan_sq(expr: &Expr, x: &SymbolId) -> bool {
    matches!(expr, Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Func(FuncKind::Tan, a) if a.len() == 1 && a[0] == Expr::Symbol(x.clone())) && v_const_rat(e) == Some(Rat::from_i64(2)))
        || expr.any_child(|c| has_tan_sq(c, x))
}

fn clean_trig0(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sin | FuncKind::Tan, a)
            if a.len() == 1 && v_const_rat(&a[0]) == Some(Rat::zero()) =>
        {
            Some(Expr::int(0))
        }
        Expr::Func(FuncKind::Abs, a) if a.len() == 1 => {
            let inn = clean_trig0(&a[0])?;
            Some(if v_const_rat(&inn) == Some(Rat::zero()) {
                Expr::int(0)
            } else {
                Expr::func(FuncKind::Abs, vec![inn])
            })
        }
        Expr::Add(xs) => Some(Expr::add(
            xs.iter().map(clean_trig0).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Mul(xs) => Some(Expr::mul(
            xs.iter().map(clean_trig0).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Pow(a, b) => Some(Expr::pow(clean_trig0(a)?, clean_trig0(b)?)),
        Expr::Rel(op, a, b) => Some(Expr::rel(*op, clean_trig0(a)?, clean_trig0(b)?)),
        other => Some(other.clone()),
    }
}

fn check_v_pos_x2_bound(
    other: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    a: &Rat,
) -> bool {
    let s_sym = SymbolId::new("__vabssin");
    let tgt = Expr::func(
        FuncKind::Abs,
        vec![Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())])],
    );
    let Some(mp) = v_eq_multipoly(&v_replace_exact(
        &v_subst(other, param, &v_rat_to_expr(a)),
        &tgt,
        &Expr::Symbol(s_sym.clone()),
    )) else {
        return false;
    };
    let ycs = mp.coeffs_in(y);
    let Some(cy) = ycs.get(&1).and_then(|m| m.as_constant()) else {
        return false;
    };
    let Ok(inv) = cy.neg_val().checked_recip() else {
        return false;
    };
    let Ok(ymp) = mp
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_scale(&inv)
    else {
        return false;
    };
    let c0 = ymp
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let get_c = |sym: &SymbolId, deg: u32| {
        ymp.coeffs_in(sym)
            .get(&deg)
            .and_then(|m| m.as_constant().cloned())
            .unwrap_or_else(Rat::zero)
    };
    c0 == Rat::one()
        && get_c(x, 2).is_positive()
        && !get_c(&s_sym, 1).is_negative()
        && ymp.terms().len() <= 3
}
