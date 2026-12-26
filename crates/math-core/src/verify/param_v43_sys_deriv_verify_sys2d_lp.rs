//! Independent TCB verifier for 2D linear-programming half-plane uniqueness
//! and factorable homogeneous-quadratic `Z^2` Diophantine systems.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::claim::verify_oracle_against_claimed;
use super::num::{push_crit, v_int_to_rat, v_rel_holds};
use super::parse::{v_func_args, v_parse_tuple_vars};
use super::subst::{v_eq_multipoly, v_solve_2x2_rat, v_subst};
use super::sys2d::{v_find_param, v_parse_2d_card};

pub(super) fn try_verify_lp_or_z2(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    try_v_2d_lp_uniq(ctx, step).or_else(|| try_v_z2_dioph(ctx, step))
}

fn try_v_2d_lp_uniq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (tuple, sys, op, target, _) = v_parse_2d_card(ctx.original_problem)?;
    let Expr::System(rels) = sys else { return None };
    if tuple.len() != 2 || op != RelOp::Eq || target != 1 || !(3..=8).contains(&rels.len()) {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let param = v_find_param(sys, &tuple, &SymbolId::new("__vn"), None, ctx.target_var)?;
    let halfs = v_parse_halfs(rels, x, y, &param)?;
    let crit_p = v_lp_crit_polys(&halfs)?;
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        &param,
        false,
        &crit_p,
        |pv| {
            pv.b()
                .is_zero()
                .then(|| v_lp_unique_at(&halfs, pv.a()))
                .flatten()
        },
    ))
}

fn v_parse_halfs(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<(Rat, Rat, UniPoly)>> {
    let mut out = Vec::with_capacity(rels.len());
    for rel in rels {
        let mp = v_ineq_to_le_zero(rel)?;
        if mp
            .terms()
            .keys()
            .any(|m| m.get(x).copied().unwrap_or(0) + m.get(y).copied().unwrap_or(0) > 1)
        {
            return None;
        }
        let cx = mp
            .coeffs_in(x)
            .get(&1)
            .and_then(|m| m.as_constant().cloned())
            .unwrap_or_else(Rat::zero);
        let cy = mp
            .coeffs_in(y)
            .get(&1)
            .and_then(|m| m.as_constant().cloned())
            .unwrap_or_else(Rat::zero);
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
        out.push((cx, cy, UniPoly::from_expr(&c0.to_expr(), param).ok()??));
    }
    Some(out)
}

fn v_lp_crit_polys(halfs: &[(Rat, Rat, UniPoly)]) -> Option<Vec<UniPoly>> {
    let mut out = Vec::new();
    for i in 0..halfs.len() {
        for j in (i + 1)..halfs.len() {
            let det = halfs[i]
                .0
                .checked_mul(&halfs[j].1)
                .ok()?
                .checked_sub(&halfs[i].1.checked_mul(&halfs[j].0).ok()?)
                .ok()?;
            if det.is_zero() {
                continue;
            }
            let inv = det.checked_recip().ok()?;
            let vx = halfs[i]
                .2
                .checked_scale(&halfs[j].1)
                .ok()?
                .checked_sub(&halfs[j].2.checked_scale(&halfs[i].1).ok()?)
                .ok()?
                .checked_scale(&inv)
                .ok()?;
            let vy = halfs[j]
                .2
                .checked_scale(&halfs[i].0)
                .ok()?
                .checked_sub(&halfs[i].2.checked_scale(&halfs[j].0).ok()?)
                .ok()?
                .checked_scale(&inv)
                .ok()?;
            for (k, h) in halfs.iter().enumerate() {
                if k != i && k != j {
                    push_crit(
                        &mut out,
                        vx.checked_scale(&h.0)
                            .ok()?
                            .checked_add(&vy.checked_scale(&h.1).ok()?)
                            .ok()?
                            .checked_sub(&h.2)
                            .ok()?,
                    );
                }
            }
        }
    }
    Some(out)
}

fn v_lp_unique_at(halfs: &[(Rat, Rat, UniPoly)], a: &Rat) -> Option<bool> {
    let rhs: Vec<Rat> = halfs
        .iter()
        .map(|h| h.2.eval_rat(a).ok())
        .collect::<Option<Vec<_>>>()?;
    let mut verts: Vec<[Rat; 2]> = Vec::new();
    for i in 0..halfs.len() {
        for j in (i + 1)..halfs.len() {
            let m = [
                [halfs[i].0.clone(), halfs[i].1.clone()],
                [halfs[j].0.clone(), halfs[j].1.clone()],
            ];
            let Some([vx, vy]) = v_solve_2x2_rat(m, [rhs[i].clone(), rhs[j].clone()]) else {
                continue;
            };
            if v_pt_feas(halfs, &rhs, &vx, &vy) && !verts.contains(&[vx.clone(), vy.clone()]) {
                verts.push([vx, vy]);
            }
        }
    }
    if verts.len() != 1 {
        return Some(false);
    }
    Some(!v_has_ray(halfs, &rhs, &verts[0])?)
}

fn v_pt_feas(halfs: &[(Rat, Rat, UniPoly)], rhs: &[Rat], vx: &Rat, vy: &Rat) -> bool {
    halfs.iter().enumerate().all(|(k, h)| {
        h.0.checked_mul(vx)
            .and_then(|p1| h.1.checked_mul(vy).and_then(|p2| p1.checked_add(&p2)))
            .is_ok_and(|l| l <= rhs[k])
    })
}

fn v_has_ray(halfs: &[(Rat, Rat, UniPoly)], rhs: &[Rat], v0: &[Rat; 2]) -> Option<bool> {
    for (dx, dy) in [
        (1, 0),
        (-1, 0),
        (0, 1),
        (0, -1),
        (1, 1),
        (1, -1),
        (-1, 1),
        (-1, -1),
    ] {
        if v_pt_feas(
            halfs,
            rhs,
            &v0[0].checked_add(&v_int_to_rat(dx)).ok()?,
            &v0[1].checked_add(&v_int_to_rat(dy)).ok()?,
        ) {
            return Some(true);
        }
    }
    for h in halfs {
        for s in [1i64, -1] {
            let sr = v_int_to_rat(s);
            let (dx, dy) = (
                h.1.neg_val().checked_mul(&sr).ok()?,
                h.0.checked_mul(&sr).ok()?,
            );
            if !(dx.is_zero() && dy.is_zero())
                && v_pt_feas(
                    halfs,
                    rhs,
                    &v0[0].checked_add(&dx).ok()?,
                    &v0[1].checked_add(&dy).ok()?,
                )
            {
                return Some(true);
            }
        }
    }
    Some(false)
}

fn try_v_z2_dioph(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [binder, sys] = v_func_args(ctx.original_problem, "exists_uniq_rel", 2)? else {
        return None;
    };
    let [tup, dom_e] = v_func_args(binder, "set_in", 2)? else {
        return None;
    };
    v_func_args(dom_e, "set_Z2", 1)?;
    let vars = v_parse_tuple_vars(tup)?;
    let Expr::System(items) = sys else {
        return None;
    };
    if vars.len() != 2 || items.len() != 3 {
        return None;
    }
    let (x, y) = (&vars[0], &vars[1]);
    let param = v_find_param(sys, &vars, &SymbolId::new("__vn"), None, ctx.target_var)?;
    let pts: Vec<(i64, i64)> = v_factor_homog_z2(&items[0], x, y)?
        .into_iter()
        .filter(|&(xv, yv)| v_eval_rel_z2(&items[1], x, y, xv, yv) == Some(true))
        .collect();
    let (op_p, crit_p, preds) = v_z2_param_preds(&items[2], x, y, &param, &pts)?;
    Some(verify_oracle_against_claimed(
        ctx,
        step,
        &param,
        false,
        &crit_p,
        |pv| {
            let mut cnt = 0usize;
            for u in &preds {
                if v_rel_holds(op_p, u.eval_surd(pv).ok()?.sign_real().ok()?) {
                    cnt += 1;
                }
            }
            Some(cnt == 1)
        },
    ))
}

fn v_z2_param_preds(
    rel: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
    pts: &[(i64, i64)],
) -> Option<(RelOp, Vec<UniPoly>, Vec<UniPoly>)> {
    let Expr::Rel(op_p, lp, rp) = rel else {
        return None;
    };
    let diff = Expr::add(vec![
        lp.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rp.as_ref().clone()]),
    ]);
    let (mut crit_p, mut preds) = (Vec::new(), Vec::with_capacity(pts.len()));
    for &(xv, yv) in pts {
        let u = UniPoly::from_expr(
            &v_subst(&v_subst(&diff, x, &Expr::int(xv)), y, &Expr::int(yv)),
            param,
        )
        .ok()??;
        push_crit(&mut crit_p, u.clone());
        preds.push(u);
    }
    Some((*op_p, crit_p, preds))
}

fn v_factor_homog_z2(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Vec<(i64, i64)>> {
    let mp = v_eq_multipoly(eq)?;
    let get_i = |ex: u32, ey: u32| -> Option<i64> {
        let r = mp
            .coeffs_in(x)
            .get(&ex)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(y)
            .get(&ey)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .as_constant()
            .cloned()
            .unwrap_or_else(Rat::zero);
        r.is_integer().then(|| r.numer().to_i64()).flatten()
    };
    let (a, b, c, dn) = (get_i(2, 0)?, get_i(1, 1)?, get_i(0, 2)?, get_i(0, 0)?);
    let d = dn.checked_neg()?;
    if a == 0 || d == 0 || d.unsigned_abs() > 10_000 {
        return None;
    }
    let disc = b
        .checked_mul(b)?
        .checked_sub(4i64.checked_mul(a)?.checked_mul(c)?)?;
    let k = Int::from_i64(disc).checked_exact_sqrt().ok()??.to_i64()?;
    let two_a = 2i64.checked_mul(a)?;
    v_z2_divisor_pts(
        [two_a, b.checked_add(k)?, two_a, b.checked_sub(k)?],
        4i64.checked_mul(a)?.checked_mul(d)?,
    )
}

fn v_z2_divisor_pts(lin: [i64; 4], target: i64) -> Option<Vec<(i64, i64)>> {
    let [p1, q1, p2, q2] = lin;
    let det = p1.checked_mul(q2)?.checked_sub(p2.checked_mul(q1)?)?;
    if det == 0 {
        return None;
    }
    let (mut out, mut f) = (Vec::new(), 1u64);
    while f * f <= target.unsigned_abs() {
        if target.unsigned_abs().is_multiple_of(f) {
            let f1 = i64::try_from(f).ok()?;
            let f2 = target / f1;
            for (u, v) in [(f1, f2), (-f1, -f2), (f2, f1), (-f2, -f1)] {
                let (nx, ny) = (
                    u.checked_mul(q2)?.checked_sub(v.checked_mul(q1)?)?,
                    p1.checked_mul(v)?.checked_sub(p2.checked_mul(u)?)?,
                );
                if nx % det == 0 && ny % det == 0 {
                    let pt = (nx / det, ny / det);
                    if !out.contains(&pt) {
                        out.push(pt);
                    }
                }
            }
        }
        f += 1;
    }
    Some(out)
}

fn v_eval_rel_z2(rel: &Expr, x: &SymbolId, y: &SymbolId, xv: i64, yv: i64) -> Option<bool> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let mp = MultiPoly::from_expr(&Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]))
    .ok()??;
    let val = mp
        .eval(&BTreeMap::from([
            (x.clone(), v_int_to_rat(xv)),
            (y.clone(), v_int_to_rat(yv)),
        ]))
        .ok()?;
    Some(v_rel_holds(*op, val.cmp(&Rat::zero())))
}

pub(super) fn v_ineq_to_le_zero(expr: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(op @ (RelOp::Le | RelOp::Ge), l, r) = expr else {
        return None;
    };
    let diff = if *op == RelOp::Le {
        Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ])
    } else {
        Expr::add(vec![
            r.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), l.as_ref().clone()]),
        ])
    };
    MultiPoly::from_expr(&diff).ok()?
}
