//! Independent TCB verifier for 2D `iff_rel` equivalences: circle-sin equivalence
//! (`(-inf, pi^2/2)`) and 2x2-linear vs even-in-`y` polynomial systems.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::claim::{
    is_claimed_neg_ray_pi_sq_half, mismatch_failure, verify_oracle_against_claimed,
};
use super::num::{certified_tcb_roots, push_crit, v_const_rat};
use super::parse::v_collect_syms;
use super::subst::{v_eq_multipoly, v_solve_2x2_rat};

pub(super) fn try_verify_2d(
    ctx: &VerificationContext<'_>,
    step: &Step,
    lhs: &Expr,
    rhs: &Expr,
) -> Option<Result<Confidence, VerifyFailure>> {
    try_verify_circle_sin(ctx, step, lhs, rhs)
        .or_else(|| try_verify_lin_vs_poly(ctx, step, lhs, rhs))
}

/// Verifies `{sin(x+y) = 0, x^2+y^2 = a} <=> {x+y = 0, x^2+y^2 = a}` iff `a < pi^2/2`.
fn try_verify_circle_sin(
    ctx: &VerificationContext<'_>,
    step: &Step,
    lhs: &Expr,
    rhs: &Expr,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (Expr::System(l_eqs), Expr::System(r_eqs)) = (lhs, rhs) else {
        return None;
    };
    if l_eqs.len() != 2 || r_eqs.len() != 2 {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let param = detect_v_2d_param(lhs, rhs, &x, &y, ctx.target_var)?;
    let has_c = |eqs: &[Expr]| eqs.iter().any(|e| is_v_circle(e, &x, &y, &param));
    let has_s = |eqs: &[Expr]| eqs.iter().any(|e| is_v_sin_sum(e, &x, &y));
    let has_l = |eqs: &[Expr]| eqs.iter().any(|e| is_v_lin_sum(e, &x, &y));
    if !(has_c(l_eqs)
        && has_c(r_eqs)
        && ((has_s(l_eqs) && has_l(r_eqs)) || (has_l(l_eqs) && has_s(r_eqs))))
    {
        return None;
    }
    let fail = mismatch_failure(&step.obligation);
    if super::super::param_claim::query_frame(ctx, step, &param, "param_v43_sys_deriv_solve")
        && is_claimed_neg_ray_pi_sq_half(ctx.answer, &step.obligation, &param)
    {
        Some(Ok(Confidence::Proved))
    } else {
        Some(Err(fail))
    }
}

fn is_v_circle(expr: &Expr, x: &SymbolId, y: &SymbolId, param: &SymbolId) -> bool {
    let Some(mp) = v_eq_multipoly(expr) else {
        return false;
    };
    let exp = MultiPoly::var(x.clone())
        .checked_pow(2)
        .and_then(|x2| {
            MultiPoly::var(y.clone())
                .checked_pow(2)
                .and_then(|y2| x2.checked_add(&y2))
        })
        .and_then(|s| s.checked_sub(&MultiPoly::var(param.clone())));
    exp.ok()
        .is_some_and(|e| mp == e || mp.checked_neg().ok() == Some(e))
}

fn is_v_lin_sum(expr: &Expr, x: &SymbolId, y: &SymbolId) -> bool {
    let Some(mp) = v_eq_multipoly(expr) else {
        return false;
    };
    MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::var(y.clone()))
        .ok()
        .is_some_and(|e| mp == e || mp.checked_neg().ok() == Some(e))
}

fn is_v_sin_sum(expr: &Expr, x: &SymbolId, y: &SymbolId) -> bool {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return false;
    };
    let sin_side = if v_const_rat(r) == Some(Rat::zero()) {
        l.as_ref()
    } else if v_const_rat(l) == Some(Rat::zero()) {
        r.as_ref()
    } else {
        return false;
    };
    let Expr::Func(FuncKind::Sin, args) = sin_side else {
        return false;
    };
    if args.len() != 1 {
        return false;
    }
    let Ok(Some(mp)) = MultiPoly::from_expr(&args[0]) else {
        return false;
    };
    MultiPoly::var(x.clone())
        .checked_add(&MultiPoly::var(y.clone()))
        .ok()
        .is_some_and(|e| mp == e || mp.checked_neg().ok() == Some(e))
}

fn detect_v_2d_param(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    v_collect_syms(lhs, &mut syms);
    v_collect_syms(rhs, &mut syms);
    syms.remove(x);
    syms.remove(y);
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    target.is_none_or(|t| t == &p).then_some(p)
}

fn try_verify_lin_vs_poly(
    ctx: &VerificationContext<'_>,
    step: &Step,
    lhs: &Expr,
    rhs: &Expr,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (Expr::System(l_eqs), Expr::System(r_eqs)) = (lhs, rhs) else {
        return None;
    };
    if l_eqs.len() != 2 || r_eqs.len() != 2 {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let param = detect_v_2d_param(lhs, rhs, &x, &y, ctx.target_var)?;
    let (lin_eqs, poly_eqs) = if is_v_2x2_lin(l_eqs, &x, &y) {
        (l_eqs, r_eqs)
    } else if is_v_2x2_lin(r_eqs, &x, &y) {
        (r_eqs, l_eqs)
    } else {
        return None;
    };
    let (lin_m, lin_b) = extract_v_2x2_lin(lin_eqs, &x, &y, &param)?;
    let (p1, p2) = (v_eq_multipoly(&poly_eqs[0])?, v_eq_multipoly(&poly_eqs[1])?);
    let crit_polys = build_v_lin_poly_crit(&lin_m, &lin_b, &p1, &p2, &x, &y, &param)?;
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        |pv| {
            if !pv.b().is_zero() {
                return Some(false);
            }
            check_v_lin_poly_equiv(&lin_m, &lin_b, &p1, &p2, &x, &y, &param, pv.a())
        },
    ))
}

fn is_v_2x2_lin(eqs: &[Expr], x: &SymbolId, y: &SymbolId) -> bool {
    eqs.iter().all(|e| {
        v_eq_multipoly(e).is_some_and(|mp| {
            mp.terms()
                .keys()
                .all(|m| m.get(x).copied().unwrap_or(0) + m.get(y).copied().unwrap_or(0) <= 1)
        })
    })
}

fn extract_v_2x2_lin(
    eqs: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<([[UniPoly; 2]; 2], [UniPoly; 2])> {
    let (mut rows, mut rhs) = (Vec::with_capacity(2), Vec::with_capacity(2));
    for e in eqs {
        let mp = v_eq_multipoly(e)?;
        let cx = mp
            .coeffs_in(x)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let cy = mp
            .coeffs_in(y)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let c0 = mp
            .coeffs_in(x)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(y)
            .get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .checked_neg()
            .ok()?;
        rows.push([
            UniPoly::from_expr(&cx.to_expr(), param).ok()??,
            UniPoly::from_expr(&cy.to_expr(), param).ok()??,
        ]);
        rhs.push(UniPoly::from_expr(&c0.to_expr(), param).ok()??);
    }
    Some((
        [rows.remove(0), rows.remove(0)],
        [rhs.remove(0), rhs.remove(0)],
    ))
}

fn build_v_lin_poly_crit(
    lin_m: &[[UniPoly; 2]; 2],
    lin_b: &[UniPoly; 2],
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<UniPoly>> {
    let det = lin_m[0][0]
        .checked_mul(&lin_m[1][1])
        .ok()?
        .checked_sub(&lin_m[0][1].checked_mul(&lin_m[1][0]).ok()?)
        .ok()?;
    let dx = lin_b[0]
        .checked_mul(&lin_m[1][1])
        .ok()?
        .checked_sub(&lin_m[0][1].checked_mul(&lin_b[1]).ok()?)
        .ok()?;
    let dy = lin_m[0][0]
        .checked_mul(&lin_b[1])
        .ok()?
        .checked_sub(&lin_b[0].checked_mul(&lin_m[1][0]).ok()?)
        .ok()?;
    let mut out = Vec::new();
    push_crit(&mut out, det.clone());
    for poly in [p1, p2] {
        if let Some(u) = eval_v_mp_rat(
            poly,
            x,
            y,
            &dx,
            &dy,
            &det,
            poly.degree_in(x) + poly.degree_in(y),
            param,
        ) {
            push_crit(&mut out, u);
        }
    }
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn eval_v_mp_rat(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    dx: &UniPoly,
    dy: &UniPoly,
    det: &UniPoly,
    sp: u32,
    param: &SymbolId,
) -> Option<UniPoly> {
    if sp > 6 {
        return None;
    }
    let va = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    let mut acc = UniPoly::zero();
    for (mon, c) in poly.terms() {
        let (ex, ey, ea) = (
            mon.get(x).copied().unwrap_or(0),
            mon.get(y).copied().unwrap_or(0),
            mon.get(param).copied().unwrap_or(0),
        );
        if mon.keys().any(|k| k != x && k != y && k != param) {
            return None;
        }
        let mut t = UniPoly::constant(c.clone());
        for _ in 0..ea {
            t = t.checked_mul(&va).ok()?;
        }
        for _ in 0..ex {
            t = t.checked_mul(dx).ok()?;
        }
        for _ in 0..ey {
            t = t.checked_mul(dy).ok()?;
        }
        for _ in 0..sp.checked_sub(ex + ey)? {
            t = t.checked_mul(det).ok()?;
        }
        acc = acc.checked_add(&t).ok()?;
    }
    Some(acc)
}

#[allow(clippy::too_many_arguments)]
fn check_v_lin_poly_equiv(
    lin_m: &[[UniPoly; 2]; 2],
    lin_b: &[UniPoly; 2],
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    a: &Rat,
) -> Option<bool> {
    let m = [
        [lin_m[0][0].eval_rat(a).ok()?, lin_m[0][1].eval_rat(a).ok()?],
        [lin_m[1][0].eval_rat(a).ok()?, lin_m[1][1].eval_rat(a).ok()?],
    ];
    let b = [lin_b[0].eval_rat(a).ok()?, lin_b[1].eval_rat(a).ok()?];
    let Some([xv, yv]) = v_solve_2x2_rat(m.clone(), b.clone()) else {
        let cons = if m[0][0].is_zero() && m[0][1].is_zero() {
            b[0].is_zero() && b[1].is_zero()
        } else {
            let k = if !m[0][0].is_zero() {
                m[1][0].checked_div(&m[0][0]).ok()?
            } else {
                m[1][1].checked_div(&m[0][1]).ok()?
            };
            b[0].checked_mul(&k).ok()? == b[1]
        };
        return Some(!cons && count_v_y_even(p1, p2, x, y, param, a)? == 0);
    };
    let env = BTreeMap::from([(x.clone(), xv), (y.clone(), yv), (param.clone(), a.clone())]);
    if !p1.eval(&env).ok()?.is_zero() || !p2.eval(&env).ok()?.is_zero() {
        return Some(false);
    }
    Some(count_v_y_even(p1, p2, x, y, param, a)? == 1)
}

fn count_v_y_even(
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    a: &Rat,
) -> Option<usize> {
    let ca = MultiPoly::constant(a.clone());
    let (q1, q2) = (
        p1.substitute_var(param, &ca).ok()?,
        p2.substitute_var(param, &ca).ok()?,
    );
    if !v_is_even_in(&q1, y) || !v_is_even_in(&q2, y) {
        return None;
    }
    let (lin, other) = match (q2.degree_in(y), q1.degree_in(y)) {
        (2, _) => (&q2, &q1),
        (_, 2) => (&q1, &q2),
        _ => return None,
    };
    let cy2 = lin.coeffs_in(y).get(&2)?.as_constant()?.clone();
    let y2x = lin
        .coeffs_in(y)
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_neg()
        .ok()?
        .checked_scale(&cy2.checked_recip().ok()?)
        .ok()?;
    let mut elim = MultiPoly::zero();
    for (ey, cx) in other.coeffs_in(y) {
        elim = elim
            .checked_add(&cx.checked_mul(&y2x.checked_pow(ey / 2).ok()?).ok()?)
            .ok()?;
    }
    let (u_elim, u_y2) = (
        UniPoly::from_expr(&elim.to_expr(), x).ok()??,
        UniPoly::from_expr(&y2x.to_expr(), x).ok()??,
    );
    let mut cnt = 0usize;
    for xr in certified_tcb_roots(&u_elim)? {
        cnt += match u_y2.eval_surd(&xr).ok()?.sign_real().ok()? {
            core::cmp::Ordering::Greater => 2,
            core::cmp::Ordering::Equal => 1,
            core::cmp::Ordering::Less => 0,
        };
    }
    Some(cnt)
}

fn v_is_even_in(p: &MultiPoly, y: &SymbolId) -> bool {
    p.terms()
        .keys()
        .all(|m| m.get(y).copied().unwrap_or(0) % 2 == 0)
}
