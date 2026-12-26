//! Independent TCB verifier for O7 (polygon quad), O5c (linear-`y`), and O5b (2D factored).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::numeric_eval;
use super::common::{
    v_cmp, v_const_eq, v_const_rat, v_diff, v_func_args, v_poly_c1, v_poly_c2, v_poly_const,
    v_probe_1d_opt, v_rat_expr, v_solve_quad_ineq, v_sub_many, v_sub_one,
};
use super::opt_cs_v::peel_mul_tag_v;
use super::opt_v::VOptKind;
use super::opt_vieta_v::verify_quad_poly_opt;

pub(super) fn check_polygon_quad(problem: &Expr, claimed: &Expr, step_args: &[Expr]) -> bool {
    let Some([target, Expr::System(items)]) = v_func_args(problem, "eval_where", 2) else {
        return false;
    };
    let Some((VOptKind::Max, obj)) = peel_mul_tag_v(target) else {
        return false;
    };
    let syms: Vec<SymbolId> = obj.free_symbols().into_iter().collect();
    if syms.len() != 2 || items.len() < 3 || items.len() > 10 || step_args.len() != 2 {
        return false;
    }
    let (vx, vy) = (syms[0].clone(), syms[1].clone());
    let Ok(Some(obj_mp)) = MultiPoly::from_expr(&obj) else {
        return false;
    };
    if !is_convex_quad_v(&obj_mp, &vx, &vy) {
        return false;
    }
    let Some(hs) = items
        .iter()
        .map(|it| parse_hp_v(it, &vx, &vy))
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let (Some(wx), Some(wy), Some(v_c)) = (
        v_const_rat(&step_args[0]),
        v_const_rat(&step_args[1]),
        v_const_rat(claimed),
    ) else {
        return false;
    };
    if !poly_bounded_v(&hs) || !pt_in_poly_v(&hs, &wx, &wy) {
        return false;
    }
    let Ok(wv) = obj_mp.eval(&BTreeMap::from([(vx.clone(), wx), (vy.clone(), wy)])) else {
        return false;
    };
    wv == v_c && all_poly_verts_le(&hs, &obj_mp, &vx, &vy, &v_c)
}

fn all_poly_verts_le(
    hs: &[(Rat, Rat, Rat)],
    obj_mp: &MultiPoly,
    vx: &SymbolId,
    vy: &SymbolId,
    v_c: &Rat,
) -> bool {
    for i in 0..hs.len() {
        for j in (i + 1)..hs.len() {
            let Some((px, py)) = isect_hp_v(&hs[i], &hs[j]) else {
                continue;
            };
            if pt_in_poly_v(hs, &px, &py) {
                let Ok(val) = obj_mp.eval(&BTreeMap::from([(vx.clone(), px), (vy.clone(), py)]))
                else {
                    return false;
                };
                if val > *v_c {
                    return false;
                }
            }
        }
    }
    true
}

fn is_convex_quad_v(mp: &MultiPoly, vx: &SymbolId, vy: &SymbolId) -> bool {
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return false;
    }
    let (a, c, b) = (
        v_poly_c1(mp, vx, 2),
        v_poly_c1(mp, vy, 2),
        v_poly_c2(mp, vx, vy),
    );
    !a.is_negative()
        && !c.is_negative()
        && Rat::from_i64(4)
            .checked_mul(&a)
            .and_then(|v| v.checked_mul(&c))
            .ok()
            .zip(b.checked_mul(&b).ok())
            .is_some_and(|(l, r)| l >= r)
}

fn parse_hp_v(rel: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let le = match op {
        RelOp::Le => v_diff(l, r),
        RelOp::Ge => v_diff(r, l),
        _ => return None,
    };
    let mp = MultiPoly::from_expr(&le).ok()??;
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 1)
        || rel.free_symbols().iter().any(|s| s != vx && s != vy)
    {
        return None;
    }
    Some((
        v_poly_c1(&mp, vx, 1),
        v_poly_c1(&mp, vy, 1),
        v_poly_const(&mp).neg_val(),
    ))
}

fn isect_hp_v(h1: &(Rat, Rat, Rat), h2: &(Rat, Rat, Rat)) -> Option<(Rat, Rat)> {
    let det =
        h1.0.checked_mul(&h2.1)
            .ok()?
            .checked_sub(&h1.1.checked_mul(&h2.0).ok()?)
            .ok()?;
    if det.is_zero() {
        return None;
    }
    let x =
        h1.2.checked_mul(&h2.1)
            .ok()?
            .checked_sub(&h1.1.checked_mul(&h2.2).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
    let y =
        h1.0.checked_mul(&h2.2)
            .ok()?
            .checked_sub(&h1.2.checked_mul(&h2.0).ok()?)
            .ok()?
            .checked_div(&det)
            .ok()?;
    Some((x, y))
}

fn pt_in_poly_v(hs: &[(Rat, Rat, Rat)], x: &Rat, y: &Rat) -> bool {
    hs.iter().all(|(a, b, c)| {
        a.checked_mul(x)
            .and_then(|p| b.checked_mul(y).and_then(|q| p.checked_add(&q)))
            .is_ok_and(|s| s <= *c)
    })
}

fn poly_bounded_v(hs: &[(Rat, Rat, Rat)]) -> bool {
    let blocked = |dx: &Rat, dy: &Rat| -> bool {
        hs.iter().any(|(a, b, _)| {
            a.checked_mul(dx)
                .and_then(|p| b.checked_mul(dy).and_then(|q| p.checked_add(&q)))
                .is_ok_and(|s| s.is_positive())
        })
    };
    hs.iter().all(|(a, b, _)| {
        blocked(&b.neg_val(), a) && blocked(b, &a.neg_val()) && blocked(&a.neg_val(), &b.neg_val())
    })
}

pub(super) fn check_linear_y_opt(problem: &Expr, claimed: &Expr) -> bool {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = problem
    else {
        return false;
    };
    let Some(kind) = VOptKind::from_name(name.as_str()) else {
        return false;
    };
    let [sb] = args.as_slice() else {
        return false;
    };
    let Some([obj, Expr::System(ineqs)]) = v_func_args(sb, "set_builder", 2) else {
        return false;
    };
    let syms: Vec<SymbolId> = obj.free_symbols().into_iter().collect();
    if ineqs.len() != 2 || syms.len() != 2 {
        return false;
    }
    [(&syms[0], &syms[1]), (&syms[1], &syms[0])]
        .iter()
        .any(|(keep, elim)| check_linear_y_elim_v(kind, obj, ineqs, keep, elim, claimed))
}

fn check_linear_y_elim_v(
    kind: VOptKind,
    obj: &Expr,
    ineqs: &[Expr],
    keep: &SymbolId,
    elim: &SymbolId,
    claimed: &Expr,
) -> bool {
    let Ok(Some(mp)) = MultiPoly::from_expr(obj) else {
        return false;
    };
    if mp.degree_in(elim) != 1 {
        return false;
    }
    let c = v_poly_c1(&mp, elim, 1);
    if c.is_zero() || mp.coeffs_in(elim).get(&1).and_then(MultiPoly::as_constant) != Some(&c) {
        return false;
    }
    let Some((lo_p, hi_p)) = extract_sandwich_v(ineqs, elim, keep) else {
        return false;
    };
    let Ok(gap) = hi_p.checked_sub(&lo_p) else {
        return false;
    };
    let Some(ivs) = v_solve_quad_ineq(&gap, RelOp::Ge) else {
        return false;
    };
    if ivs.len() != 1 {
        return false;
    }
    let chosen = if kind.is_min() != c.is_positive() {
        hi_p
    } else {
        lo_p
    };
    let Ok(Some(red)) = UniPoly::from_expr(&v_sub_one(obj, elim, &chosen.to_expr(keep)), keep)
    else {
        return false;
    };
    verify_quad_poly_opt(&red, keep, &ivs[0], kind, claimed)
}

fn extract_sandwich_v(
    ineqs: &[Expr],
    elim: &SymbolId,
    keep: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    let (mut lo, mut hi) = (None, None);
    for rel in ineqs {
        let Expr::Rel(op, l, r) = rel else {
            return None;
        };
        let le = match op {
            RelOp::Le => MultiPoly::from_expr(&v_diff(l, r)).ok()??,
            RelOp::Ge => MultiPoly::from_expr(&v_diff(r, l)).ok()??,
            _ => return None,
        };
        if le.degree_in(elim) != 1 {
            return None;
        }
        let c = le.coeffs_in(elim).get(&1)?.as_constant()?.clone();
        let rest = le
            .coeffs_in(elim)
            .get(&0)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        let bound = UniPoly::from_expr(&rest, keep)
            .ok()??
            .checked_scale(&c.neg_val().checked_recip().ok()?)
            .ok()?;
        if c.is_positive() {
            hi = Some(bound);
        } else {
            lo = Some(bound);
        }
    }
    Some((lo?, hi?))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn verify_2d_factored_v(
    kind: VOptKind,
    v1: &SymbolId,
    v2: &SymbolId,
    obj: &Expr,
    eqs: &[Expr],
    bounds: &[Expr],
    claimed: &Expr,
    step_args: &[Expr],
) -> bool {
    let [w1, w2] = step_args else {
        return false;
    };
    let (keep, elim) = if super::opt_ext_v::extract_box_v(bounds, v2).is_some() {
        (v2, v1)
    } else if super::opt_ext_v::extract_box_v(bounds, v1).is_some() {
        (v1, v2)
    } else {
        return false;
    };
    let Some((lo, hi)) = super::opt_ext_v::extract_box_v(bounds, keep) else {
        return false;
    };
    let Some((s_expr, factors)) = parse_factored_opt_eqs_v(eqs, obj) else {
        return false;
    };
    let env = BTreeMap::from([(elim.clone(), w1.clone()), (keep.clone(), w2.clone())]);
    let w_ok = v_cmp(w2, &v_rat_expr(&lo)).is_some_and(|o| o != Ordering::Less)
        && v_cmp(w2, &v_rat_expr(&hi)).is_some_and(|o| o != Ordering::Greater)
        && factors
            .iter()
            .any(|f| v_const_eq(&v_sub_many(f, &env), &Expr::int(0)))
        && v_const_eq(&v_sub_many(&s_expr, &env), claimed);
    w_ok && factors
        .iter()
        .all(|f| verify_factored_branch_v(kind, keep, elim, &lo, &hi, &s_expr, f, claimed))
}

fn parse_factored_opt_eqs_v(eqs: &[Expr], obj: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let (mut s_def, mut prod_fs) = (None, None);
    for eq in eqs {
        if let Expr::Rel(RelOp::Eq, l, r) = eq {
            if l.as_ref() == obj && s_def.is_none() {
                s_def = Some(r.as_ref().clone());
            } else if prod_fs.is_none()
                && v_const_rat(r) == Some(Rat::zero())
                && let Expr::Mul(xs) = l.as_ref()
            {
                let fs: Vec<Expr> = xs
                    .iter()
                    .filter(|x| !x.free_symbols().is_empty())
                    .cloned()
                    .collect();
                if fs.len() == 2 {
                    prod_fs = Some(fs);
                }
            }
        }
    }
    Some((s_def?, prod_fs?))
}

#[allow(clippy::too_many_arguments)]
fn verify_factored_branch_v(
    kind: VOptKind,
    keep: &SymbolId,
    elim: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    s_expr: &Expr,
    factor: &Expr,
    claimed: &Expr,
) -> bool {
    let Ok(Some(mp)) = MultiPoly::from_expr(factor) else {
        return false;
    };
    if v_poly_c1(&mp, elim, 1).is_zero() {
        return true;
    }
    let c = v_poly_c1(&mp, elim, 1);
    let rest = mp
        .coeffs_in(elim)
        .get(&0)
        .map(MultiPoly::to_expr)
        .unwrap_or_else(|| Expr::int(0));
    let Ok(inv) = c.neg_val().checked_recip() else {
        return false;
    };
    let repl = Expr::mul(vec![v_rat_expr(&inv), rest]);
    let Some(res) = super::opt_ext_v::resolve_abs_v(
        &v_sub_one(s_expr, elim, &repl),
        keep,
        &v_rat_expr(lo),
        &v_rat_expr(hi),
    ) else {
        return false;
    };
    let Ok(Some(poly)) = UniPoly::from_expr(&res, keep) else {
        return false;
    };
    let (Some(lf), Some(hf), Some(vf)) = (
        numeric_eval::rat_to_f64_opt(lo),
        numeric_eval::rat_to_f64_opt(hi),
        numeric_eval::numeric_value(claimed),
    ) else {
        return false;
    };
    verify_branch_poly_bound(&poly, keep, lo, hi, kind.is_min(), claimed)
        && v_probe_1d_opt(&res, keep, lf, hf, kind.is_min(), vf)
}

fn verify_branch_poly_bound(
    poly: &UniPoly,
    var: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    is_min: bool,
    claimed: &Expr,
) -> bool {
    let beats = |val: &Expr| -> bool {
        let Some(ord) = v_cmp(val, claimed) else {
            return false;
        };
        if is_min {
            ord != Ordering::Less
        } else {
            ord != Ordering::Greater
        }
    };
    let (Ok(fl), Ok(fh)) = (poly.eval_rat(lo), poly.eval_rat(hi)) else {
        return false;
    };
    if !beats(&v_rat_expr(&fl)) || !beats(&v_rat_expr(&fh)) {
        return false;
    }
    let Ok(dp) = poly.derivative() else {
        return false;
    };
    if dp.is_zero() || dp.degree().unwrap_or(9) > 2 {
        return dp.is_zero();
    }
    let Some(crits) = super::common::v_quad_roots_rat(&dp.coeff(2), &dp.coeff(1), &dp.coeff(0))
    else {
        return false;
    };
    let pe = poly.to_expr(var);
    for r in crits {
        if v_cmp(&r, &v_rat_expr(lo)).is_some_and(|o| o != Ordering::Less)
            && v_cmp(&r, &v_rat_expr(hi)).is_some_and(|o| o != Ordering::Greater)
            && !beats(&v_sub_one(&pe, var, &r))
        {
            return false;
        }
    }
    true
}
