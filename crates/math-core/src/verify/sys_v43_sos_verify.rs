//! Independent TCB verifiers for positive-definite 2D quadratic SOS equality
//! and inequality point systems (`sys_v43_sym_sos`, `sys_v43_sos_ineq`).
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, RelOp, Step, StepDetail, SubProof, SubProofRole, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::obligations::VerificationContext;
use super::eval_v::{diff_expr, rat_expr, real_vars_tcb, sub_map, sub_one, tuple_valid};
use super::match_v::{
    eq_rows_equiv, extract_answer_tuples, simplify_const_trans, verify_expected_tuples,
};
use super::sym_v::{all_linear_isolations, eq_to_multipoly_tcb};

/// Verifies `sys_v43_sym_sos`: positive-definite 2D quadratic zero (direct or linear-eliminated).
pub(super) fn verify_sym_sos(ctx: &VerificationContext<'_>, step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2 || vars.len() != 3 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    let (Some(p0), Some(p1)) = (
        eq_to_multipoly_tcb(&items[0]),
        eq_to_multipoly_tcb(&items[1]),
    ) else {
        return false;
    };
    if let Some(StepDetail::SubProof(proof)) = &step.detail {
        return verify_direct_sos(ctx, items, &vars, (&p0, &p1), proof);
    }
    for (lin_p, quad_p) in [(&p0, &p1), (&p1, &p0)] {
        for (z_var, z_expr) in all_linear_isolations(lin_p, &vars) {
            let rem: Vec<SymbolId> = vars.iter().filter(|v| *v != &z_var).cloned().collect();
            let Ok(Some(q2)) = MultiPoly::from_expr(&sub_one(&quad_p.to_expr(), &z_var, &z_expr))
            else {
                continue;
            };
            if let Some((x0, y0)) = unique_pd_quad_zero_tcb(&q2, &rem[0], &rem[1], true) {
                let mut m = BTreeMap::from([
                    (rem[0].clone(), rat_expr(&x0)),
                    (rem[1].clone(), rat_expr(&y0)),
                ]);
                m.insert(z_var, simplify_const_trans(&sub_map(&z_expr, &m), 0));
                if tuple_valid(ctx.original_problem, items, &m) {
                    return verify_expected_tuples(ctx, &vars, vec![m]);
                }
            }
        }
    }
    false
}

fn verify_direct_sos(
    ctx: &VerificationContext<'_>,
    items: &[Expr],
    vars: &[SymbolId],
    polys: (&MultiPoly, &MultiPoly),
    proof: &SubProof,
) -> bool {
    if proof.role != SubProofRole::SystemEliminated || proof.confidence != Confidence::Proved {
        return false;
    }
    for (sos_p, other) in [(polys.0, &items[1]), (polys.1, &items[0])] {
        let pv: Vec<SymbolId> = sos_p.to_expr().free_symbols().into_iter().collect();
        if pv.len() != 2 {
            continue;
        }
        let Some((x0, y0)) = unique_pd_quad_zero_tcb(sos_p, &pv[0], &pv[1], true) else {
            continue;
        };
        let Some(z_var) = vars.iter().find(|v| !pv.contains(v)) else {
            continue;
        };
        let partial = BTreeMap::from([
            (pv[0].clone(), rat_expr(&x0)),
            (pv[1].clone(), rat_expr(&y0)),
        ]);
        if !eq_rows_equiv(&sub_map(other, &partial), &proof.problem) {
            continue;
        }
        let Some(z_ts) = extract_answer_tuples(&proof.answer, std::slice::from_ref(z_var)) else {
            return false;
        };
        let mut expected = Vec::new();
        for zt in z_ts {
            if let Some(zv) = zt.get(z_var) {
                let mut full = partial.clone();
                full.insert(z_var.clone(), zv.clone());
                if tuple_valid(ctx.original_problem, items, &full) {
                    expected.push(full);
                }
            }
        }
        return verify_expected_tuples(ctx, vars, expected);
    }
    false
}

/// Verifies `sys_v43_sos_ineq`: linear elimination into strictly positive-definite `Q(x,y) <= 0`.
pub(super) fn verify_sos_ineq(ctx: &VerificationContext<'_>, _step: &Step, items: &[Expr]) -> bool {
    let vars = real_vars_tcb(items);
    if items.len() != 2 || vars.len() != 3 || ctx.target_vars != vars.as_slice() {
        return false;
    }
    for (eq_idx, ineq_idx) in [(0, 1), (1, 0)] {
        let (Expr::Rel(RelOp::Eq, el, er), Expr::Rel(op, il, ir)) =
            (&items[eq_idx], &items[ineq_idx])
        else {
            continue;
        };
        if !matches!(op, RelOp::Le | RelOp::Ge) {
            continue;
        }
        let Ok(Some(ep)) = MultiPoly::from_expr(&diff_expr(el, er)) else {
            continue;
        };
        let raw_i = if *op == RelOp::Le {
            diff_expr(il, ir)
        } else {
            diff_expr(ir, il)
        };
        for (z, z_expr) in all_linear_isolations(&ep, &vars) {
            let rem: Vec<SymbolId> = vars.iter().filter(|v| *v != &z).cloned().collect();
            let Ok(Some(q2)) = MultiPoly::from_expr(&sub_one(&raw_i, &z, &z_expr)) else {
                continue;
            };
            if let Some((x0, y0)) = unique_pd_quad_zero_tcb(&q2, &rem[0], &rem[1], false) {
                let mut m = BTreeMap::from([
                    (rem[0].clone(), rat_expr(&x0)),
                    (rem[1].clone(), rat_expr(&y0)),
                ]);
                m.insert(z, simplify_const_trans(&sub_map(&z_expr, &m), 0));
                if tuple_valid(ctx.original_problem, items, &m) {
                    return verify_expected_tuples(ctx, &vars, vec![m]);
                }
            }
        }
    }
    false
}

fn unique_pd_quad_zero_tcb(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    allow_neg: bool,
) -> Option<(Rat, Rat)> {
    let (a, b, c, d, e, _) = quad2_coeffs_tcb(poly, x, y)?;
    let (a, b, c, d, e) = if allow_neg && a.is_negative() {
        (
            a.neg_val(),
            b.neg_val(),
            c.neg_val(),
            d.neg_val(),
            e.neg_val(),
        )
    } else {
        (a, b, c, d, e)
    };
    if !a.is_positive() {
        return None;
    }
    let det = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?
        .checked_sub(&b.checked_mul(&b).ok()?)
        .ok()?;
    if !det.is_positive() {
        return None;
    }
    let (x0, y0) = quad2_center_tcb(&a, &b, &c, &d, &e, &det)?;
    let vals = BTreeMap::from([(x.clone(), x0.clone()), (y.clone(), y0.clone())]);
    poly.eval(&vals).ok()?.is_zero().then_some((x0, y0))
}

pub(super) fn quad2_center_tcb(
    a: &Rat,
    b: &Rat,
    c: &Rat,
    d: &Rat,
    e: &Rat,
    det: &Rat,
) -> Option<(Rat, Rat)> {
    let two = Rat::from_i64(2);
    let x0 = b
        .checked_mul(e)
        .ok()?
        .checked_sub(&two.checked_mul(c).ok()?.checked_mul(d).ok()?)
        .ok()?
        .checked_div(det)
        .ok()?;
    let y0 = b
        .checked_mul(d)
        .ok()?
        .checked_sub(&two.checked_mul(a).ok()?.checked_mul(e).ok()?)
        .ok()?
        .checked_div(det)
        .ok()?;
    Some((x0, y0))
}

pub(super) fn quad2_coeffs_tcb(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Rat, Rat, Rat, Rat, Rat, Rat)> {
    let (mut a, mut b, mut c, mut d, mut e, mut f) = (
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    );
    for (mono, coeff) in poly.terms() {
        let dx = mono.get(x).copied().unwrap_or(0);
        let dy = mono.get(y).copied().unwrap_or(0);
        if mono.len() > usize::from(dx > 0) + usize::from(dy > 0) {
            return None;
        }
        match (dx, dy) {
            (2, 0) => a = a.checked_add(coeff).ok()?,
            (1, 1) => b = b.checked_add(coeff).ok()?,
            (0, 2) => c = c.checked_add(coeff).ok()?,
            (1, 0) => d = d.checked_add(coeff).ok()?,
            (0, 1) => e = e.checked_add(coeff).ok()?,
            (0, 0) => f = f.checked_add(coeff).ok()?,
            _ => return None,
        }
    }
    Some((a, b, c, d, e, f))
}
