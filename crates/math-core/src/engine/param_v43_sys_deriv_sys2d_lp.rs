//! Part C1 helper: 2D linear-programming half-plane uniqueness and
//! factorable homogeneous-quadratic `Z^2` Diophantine systems.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::iff2d::eq_multipoly;
use super::num::{int_to_rat, rel_holds};
use super::parse::{collect_math_symbols, func_call_args, parse_tuple_vars};
use super::roots::{assemble_intervals, certified_roots, outer_samples, push_crit_poly};
use super::subst::{solve_2x2_rat, substitute_expr};
use super::sys2d::parse_2d_card_or_exists;

/// Solves 2D linear-programming half-plane uniqueness `exists_uniq_rel / card_set = 1`.
pub(super) fn try_2d_lp_unique(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (tuple, sys, op, target, _) = parse_2d_card_or_exists(input)?;
    if tuple.len() != 2 || op != RelOp::Eq || target != 1 {
        return None;
    }
    let (x, y) = (&tuple[0], &tuple[1]);
    let Expr::System(rels) = sys else { return None };
    if rels.len() < 3 || rels.len() > 8 {
        return None;
    }
    let param = detect_param_2d(sys, x, y, opt_target)?;
    let halfs = parse_lp_halfplanes(rels, x, y, &param)?;
    let crit = lp_critical_values(&halfs)?;
    let eval_at = |pv: &QuadSurd| -> Option<bool> {
        pv.b()
            .is_zero()
            .then(|| lp_has_unique_point(&halfs, pv.a()))
            .flatten()
    };
    let samples = outer_samples(&crit)?;
    let open_h = samples.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    Some((param, assemble_intervals(&crit, &open_h, &pt_h)?))
}

fn parse_lp_halfplanes(
    rels: &[Expr],
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<(Rat, Rat, UniPoly)>> {
    let mut halfs = Vec::with_capacity(rels.len());
    for rel in rels {
        let mp = ineq_to_le_zero(rel)?;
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
        let rhs = UniPoly::from_expr(&c0.to_expr(), param).ok()??;
        halfs.push((cx, cy, rhs));
    }
    Some(halfs)
}

fn lp_critical_values(halfs: &[(Rat, Rat, UniPoly)]) -> Option<Vec<QuadSurd>> {
    let mut crit_polys = Vec::new();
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
                    let slack = vx
                        .checked_scale(&h.0)
                        .ok()?
                        .checked_add(&vy.checked_scale(&h.1).ok()?)
                        .ok()?
                        .checked_sub(&h.2)
                        .ok()?;
                    push_crit_poly(&mut crit_polys, slack);
                }
            }
        }
    }
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_roots(cp)?);
    }
    super::super::ineq_extra::sorted_roots(crit).ok()
}

fn lp_has_unique_point(halfs: &[(Rat, Rat, UniPoly)], a: &Rat) -> Option<bool> {
    let eval_rhs: Vec<Rat> = halfs
        .iter()
        .map(|h| h.2.eval_rat(a).ok())
        .collect::<Option<Vec<_>>>()?;
    let mut feas_verts: Vec<[Rat; 2]> = Vec::new();
    for i in 0..halfs.len() {
        for j in (i + 1)..halfs.len() {
            let m = [
                [halfs[i].0.clone(), halfs[i].1.clone()],
                [halfs[j].0.clone(), halfs[j].1.clone()],
            ];
            let Some([vx, vy]) = solve_2x2_rat(m, [eval_rhs[i].clone(), eval_rhs[j].clone()])
            else {
                continue;
            };
            if point_feasible(halfs, &eval_rhs, &vx, &vy)
                && !feas_verts.contains(&[vx.clone(), vy.clone()])
            {
                feas_verts.push([vx, vy]);
            }
        }
    }
    if feas_verts.len() != 1 {
        return Some(false);
    }
    let v0 = &feas_verts[0];
    Some(!has_feasible_ray(halfs, &eval_rhs, v0)?)
}

fn point_feasible(halfs: &[(Rat, Rat, UniPoly)], rhs: &[Rat], vx: &Rat, vy: &Rat) -> bool {
    halfs.iter().enumerate().all(|(k, h)| {
        h.0.checked_mul(vx)
            .and_then(|p1| h.1.checked_mul(vy).and_then(|p2| p1.checked_add(&p2)))
            .is_ok_and(|lhs| lhs <= rhs[k])
    })
}

fn has_feasible_ray(halfs: &[(Rat, Rat, UniPoly)], rhs: &[Rat], v0: &[Rat; 2]) -> Option<bool> {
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
        let (rx, ry) = (
            v0[0].checked_add(&int_to_rat(dx)).ok()?,
            v0[1].checked_add(&int_to_rat(dy)).ok()?,
        );
        if point_feasible(halfs, rhs, &rx, &ry) {
            return Some(true);
        }
    }
    for h in halfs {
        for s in [1i64, -1] {
            let sr = int_to_rat(s);
            let (dx, dy) = (
                h.1.neg_val().checked_mul(&sr).ok()?,
                h.0.checked_mul(&sr).ok()?,
            );
            if dx.is_zero() && dy.is_zero() {
                continue;
            }
            let (rx, ry) = (v0[0].checked_add(&dx).ok()?, v0[1].checked_add(&dy).ok()?);
            if point_feasible(halfs, rhs, &rx, &ry) {
                return Some(true);
            }
        }
    }
    Some(false)
}

/// Solves factorable homogeneous-quadratic `Z^2` Diophantine systems (`A*x^2 + B*xy + C*y^2 = D` + 2 ineqs).
pub(super) fn try_factorable_z2_diophantine(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [binder, sys] = func_call_args(input, "exists_uniq_rel", 2)? else {
        return None;
    };
    let [tup, dom_e] = func_call_args(binder, "set_in", 2)? else {
        return None;
    };
    func_call_args(dom_e, "set_Z2", 1)?;
    let vars = parse_tuple_vars(tup)?;
    let Expr::System(items) = sys else {
        return None;
    };
    if vars.len() != 2 || items.len() != 3 {
        return None;
    }
    let (x, y) = (&vars[0], &vars[1]);
    let param = detect_param_2d(sys, x, y, opt_target)?;
    let pts: Vec<(i64, i64)> = solve_factorable_homog_z2(&items[0], x, y)?
        .into_iter()
        .filter(|&(xv, yv)| eval_rel_at_z2(&items[1], x, y, xv, yv) == Some(true))
        .collect();
    solve_unique_point_filter(&pts, &items[2], x, y, &param).map(|ivs| (param, ivs))
}

fn solve_unique_point_filter(
    pts: &[(i64, i64)],
    rel: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<Vec<Interval>> {
    let Expr::Rel(op_p, lp, rp) = rel else {
        return None;
    };
    let diff = Expr::add(vec![
        lp.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), rp.as_ref().clone()]),
    ]);
    let (mut crit_polys, mut preds) = (Vec::new(), Vec::with_capacity(pts.len()));
    for &(xv, yv) in pts {
        let sub = substitute_expr(
            &substitute_expr(&diff, x, &Expr::int(xv)),
            y,
            &Expr::int(yv),
        );
        let u = UniPoly::from_expr(&sub, param).ok()??;
        push_crit_poly(&mut crit_polys, u.clone());
        preds.push(u);
    }
    let mut crit = Vec::new();
    for cp in &crit_polys {
        crit.extend(certified_roots(cp)?);
    }
    let crit = super::super::ineq_extra::sorted_roots(crit).ok()?;
    let eval_at = |pv: &QuadSurd| -> Option<bool> {
        let mut cnt = 0usize;
        for u in &preds {
            if rel_holds(*op_p, u.eval_surd(pv).ok()?.sign_real().ok()?) {
                cnt += 1;
            }
        }
        Some(cnt == 1)
    };
    let samples = outer_samples(&crit)?;
    let open_h = samples.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(eval_at).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn solve_factorable_homog_z2(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Vec<(i64, i64)>> {
    let mp = eq_multipoly(eq)?;
    let get_i = |ex: u32, ey: u32| -> Option<i64> {
        let m = mp
            .coeffs_in(x)
            .get(&ex)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .coeffs_in(y)
            .get(&ey)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let r = m.as_constant().cloned().unwrap_or_else(Rat::zero);
        r.is_integer().then(|| r.numer().to_i64()).flatten()
    };
    let (a, b, c, d_neg) = (get_i(2, 0)?, get_i(1, 1)?, get_i(0, 2)?, get_i(0, 0)?);
    let d = d_neg.checked_neg()?;
    if a == 0 || d == 0 || d.unsigned_abs() > 10_000 {
        return None;
    }
    let disc = b
        .checked_mul(b)?
        .checked_sub(4i64.checked_mul(a)?.checked_mul(c)?)?;
    let k = Int::from_i64(disc).checked_exact_sqrt().ok()??.to_i64()?;
    let (p1, q1, p2, q2) = (
        2i64.checked_mul(a)?,
        b.checked_add(k)?,
        2i64.checked_mul(a)?,
        b.checked_sub(k)?,
    );
    let target = 4i64.checked_mul(a)?.checked_mul(d)?;
    enumerate_factor_pairs(p1, q1, p2, q2, target)
}

fn enumerate_factor_pairs(
    p1: i64,
    q1: i64,
    p2: i64,
    q2: i64,
    target: i64,
) -> Option<Vec<(i64, i64)>> {
    let det = p1.checked_mul(q2)?.checked_sub(p2.checked_mul(q1)?)?;
    if det == 0 {
        return None;
    }
    let mut out = Vec::new();
    let abs_t = target.unsigned_abs();
    let mut f = 1u64;
    while f * f <= abs_t {
        if abs_t.is_multiple_of(f) {
            let f1 = i64::try_from(f).ok()?;
            let f2 = target / f1;
            for (u, v) in [(f1, f2), (-f1, -f2), (f2, f1), (-f2, -f1)] {
                let nx = u.checked_mul(q2)?.checked_sub(v.checked_mul(q1)?)?;
                let ny = p1.checked_mul(v)?.checked_sub(p2.checked_mul(u)?)?;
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

fn eval_rel_at_z2(rel: &Expr, x: &SymbolId, y: &SymbolId, xv: i64, yv: i64) -> Option<bool> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let mp = MultiPoly::from_expr(&diff).ok()??;
    let val = mp
        .eval(&BTreeMap::from([
            (x.clone(), int_to_rat(xv)),
            (y.clone(), int_to_rat(yv)),
        ]))
        .ok()?;
    Some(rel_holds(*op, val.cmp(&Rat::zero())))
}

pub(super) fn ineq_to_le_zero(expr: &Expr) -> Option<MultiPoly> {
    let (op, l, r) = match expr {
        Expr::Rel(op @ (RelOp::Le | RelOp::Ge), l, r) => (*op, l.as_ref(), r.as_ref()),
        _ => return None,
    };
    let diff = if op == RelOp::Le {
        Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])])
    } else {
        Expr::add(vec![r.clone(), Expr::mul(vec![Expr::int(-1), l.clone()])])
    };
    MultiPoly::from_expr(&diff).ok()?
}

pub(super) fn detect_param_2d(
    expr: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    opt_target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    syms.remove(x);
    syms.remove(y);
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    opt_target.is_none_or(|t| t == &p).then_some(p)
}
