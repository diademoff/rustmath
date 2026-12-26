//! Convex polygon quadratic (O7), linear-`y` sandwich (O5c), and 2D factored opt (O5b).
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, Interval, MethodId, RelOp, Report, Solution, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::build_expr_sol;
use super::common::{
    clean, const_rat, diff_expr, exact_cmp, func_args, poly_coeff_1, poly_coeff_2, poly_const,
    rat_expr, solve_poly_ineq, sub_one,
};
use super::opt::OptKind;
use super::opt_cs::peel_mul_opt_tag;
use super::opt_vieta::opt_unipoly_on_closed;

/// O7: Convex quadratic max on bounded 2D polygon (`[69]`).
pub(super) fn try_solve_polygon_quad(input: &Expr) -> Option<(Solution, Report)> {
    let [target, Expr::System(items)] = func_args(input, "eval_where", 2)? else {
        return None;
    };
    let (OptKind::Max, obj) = peel_mul_opt_tag(target)? else {
        return None;
    };
    let syms: Vec<SymbolId> = obj.free_symbols().into_iter().collect();
    if syms.len() != 2 || items.len() < 3 || items.len() > 10 {
        return None;
    }
    let (vx, vy) = (syms[0].clone(), syms[1].clone());
    let obj_mp = MultiPoly::from_expr(&obj).ok()??;
    if !is_convex_quad_2d(&obj_mp, &vx, &vy) {
        return None;
    }
    let mut halfs = Vec::new();
    for item in items {
        halfs.push(parse_halfplane(item, &vx, &vy)?);
    }
    if !polygon_bounded(&halfs) {
        return None;
    }
    let mut best: Option<(Rat, Rat, Rat)> = None;
    for i in 0..halfs.len() {
        for j in (i + 1)..halfs.len() {
            let Some((px, py)) = intersect_hp(&halfs[i], &halfs[j]) else {
                continue;
            };
            if !point_in_poly(&halfs, &px, &py)? {
                continue;
            }
            let val = obj_mp
                .eval(&BTreeMap::from([
                    (vx.clone(), px.clone()),
                    (vy.clone(), py.clone()),
                ]))
                .ok()?;
            if best.as_ref().is_none_or(|b| val > b.0) {
                best = Some((val, px, py));
            }
        }
    }
    let (v_star, x_star, y_star) = best?;
    build_expr_sol(
        input,
        rat_expr(&v_star),
        vec![rat_expr(&x_star), rat_expr(&y_star)],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn is_convex_quad_2d(mp: &MultiPoly, vx: &SymbolId, vy: &SymbolId) -> bool {
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 2) {
        return false;
    }
    let a = poly_coeff_1(mp, vx, 2);
    let c = poly_coeff_1(mp, vy, 2);
    let b = poly_coeff_2(mp, vx, vy);
    if a.is_negative() || c.is_negative() {
        return false;
    }
    let Ok(four_ac) = Rat::from_i64(4)
        .checked_mul(&a)
        .and_then(|v| v.checked_mul(&c))
    else {
        return false;
    };
    let Ok(b2) = b.checked_mul(&b) else {
        return false;
    };
    four_ac >= b2
}

fn parse_halfplane(rel: &Expr, vx: &SymbolId, vy: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let Expr::Rel(op, l, r) = rel else {
        return None;
    };
    let le_expr = match op {
        RelOp::Le => diff_expr(l, r),
        RelOp::Ge => diff_expr(r, l),
        _ => return None,
    };
    let mp = MultiPoly::from_expr(&le_expr).ok()??;
    if !mp.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
        return None;
    }
    if rel.free_symbols().iter().any(|s| s != vx && s != vy) {
        return None;
    }
    Some((
        poly_coeff_1(&mp, vx, 1),
        poly_coeff_1(&mp, vy, 1),
        poly_const(&mp).neg_val(),
    ))
}

fn intersect_hp(h1: &(Rat, Rat, Rat), h2: &(Rat, Rat, Rat)) -> Option<(Rat, Rat)> {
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

fn point_in_poly(hs: &[(Rat, Rat, Rat)], x: &Rat, y: &Rat) -> Option<bool> {
    for (a, b, c) in hs {
        let lhs = a
            .checked_mul(x)
            .ok()?
            .checked_add(&b.checked_mul(y).ok()?)
            .ok()?;
        if lhs > *c {
            return Some(false);
        }
    }
    Some(true)
}

fn polygon_bounded(hs: &[(Rat, Rat, Rat)]) -> bool {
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

/// O5c: Linear-in-`y` quadratic sandwich (`[171]`).
pub(super) fn try_solve_linear_y_opt(input: &Expr) -> Option<(Solution, Report)> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = OptKind::from_name(name.as_str())?;
    let [sb] = args.as_slice() else {
        return None;
    };
    let [obj, Expr::System(ineqs)] = func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let syms: Vec<SymbolId> = obj.free_symbols().into_iter().collect();
    if ineqs.len() != 2 || syms.len() != 2 {
        return None;
    }
    for (keep, elim) in [(&syms[0], &syms[1]), (&syms[1], &syms[0])] {
        if let Some(res) = try_linear_y_elim(input, kind, obj, ineqs, keep, elim) {
            return Some(res);
        }
    }
    None
}

fn try_linear_y_elim(
    input: &Expr,
    kind: OptKind,
    obj: &Expr,
    ineqs: &[Expr],
    keep: &SymbolId,
    elim: &SymbolId,
) -> Option<(Solution, Report)> {
    let obj_mp = MultiPoly::from_expr(obj).ok()??;
    if obj_mp.degree_in(elim) != 1 {
        return None;
    }
    let c = poly_coeff_1(&obj_mp, elim, 1);
    if c.is_zero() || obj_mp.coeffs_in(elim).get(&1)?.as_constant() != Some(&c) {
        return None;
    }
    let (lo_p, hi_p) = extract_sandwich(ineqs, elim, keep)?;
    let ivs = solve_poly_ineq(&hi_p.checked_sub(&lo_p).ok()?, RelOp::Ge)?;
    if ivs.len() != 1 {
        return None;
    }
    let chosen = if kind.is_min() != c.is_positive() {
        hi_p
    } else {
        lo_p
    };
    let red_poly = UniPoly::from_expr(&sub_one(obj, elim, &chosen.to_expr(keep)), keep).ok()??;
    let (val, w_x) = opt_unipoly_on_closed(&red_poly, &ivs[0], kind)?;
    let w_y = clean(&sub_one(&chosen.to_expr(keep), keep, &w_x));
    let w_args = if kind.is_arg() {
        vec![w_x]
    } else {
        vec![w_x, w_y]
    };
    build_expr_sol(
        input,
        val,
        w_args,
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn extract_sandwich(
    ineqs: &[Expr],
    elim: &SymbolId,
    keep: &SymbolId,
) -> Option<(UniPoly, UniPoly)> {
    let (mut lo, mut hi) = (None, None);
    for rel in ineqs {
        let Expr::Rel(op, l, r) = rel else {
            return None;
        };
        let le_mp = match op {
            RelOp::Le => MultiPoly::from_expr(&diff_expr(l, r)).ok()??,
            RelOp::Ge => MultiPoly::from_expr(&diff_expr(r, l)).ok()??,
            _ => return None,
        };
        if le_mp.degree_in(elim) != 1 {
            return None;
        }
        let c = le_mp.coeffs_in(elim).get(&1)?.as_constant()?.clone();
        let rest = le_mp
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

pub(super) fn solve_2d_factored_opt(
    input: &Expr,
    kind: OptKind,
    v1: &SymbolId,
    v2: &SymbolId,
    obj_expr: &Expr,
    eqs: &[Expr],
    bounds: &[Expr],
) -> Option<(Solution, Report)> {
    let (keep, elim) = if super::opt_ext::extract_rat_box(bounds, v2).is_some() {
        (v2, v1)
    } else if super::opt_ext::extract_rat_box(bounds, v1).is_some() {
        (v1, v2)
    } else {
        return None;
    };
    let (lo, hi) = super::opt_ext::extract_rat_box(bounds, keep)?;
    let (mut s_def, mut prod_factors) = (None, None);
    for eq in eqs {
        if let Expr::Rel(RelOp::Eq, l, r) = eq {
            if l.as_ref() == obj_expr && s_def.is_none() {
                s_def = Some(r.as_ref().clone());
            } else if prod_factors.is_none()
                && let Some(fs) = extract_zero_factors(l, r)
            {
                prod_factors = Some(fs);
            }
        }
    }
    let (s_expr, factors) = (s_def?, prod_factors?);
    let mut best: Option<(Expr, Expr, Expr)> = None;
    for f in factors {
        let Some((val, w1, w2)) = eval_factored_branch(kind, keep, elim, &lo, &hi, &s_expr, &f)
        else {
            continue;
        };
        let better = best.as_ref().is_none_or(|(bv, _, _)| {
            exact_cmp(&val, bv).is_some_and(|o| {
                (kind.is_min() && o == Ordering::Less) || (!kind.is_min() && o == Ordering::Greater)
            })
        });
        if better {
            best = Some((val, w1, w2));
        }
    }
    let (val, w1, w2) = best?;
    build_expr_sol(
        input,
        val,
        vec![w1, w2],
        "param_v43_sys_deriv_expr",
        MethodId::FunctionAnalyze,
    )
}

fn eval_factored_branch(
    kind: OptKind,
    keep: &SymbolId,
    elim: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    s_expr: &Expr,
    factor: &Expr,
) -> Option<(Expr, Expr, Expr)> {
    let mp = MultiPoly::from_expr(factor).ok()??;
    if !poly_coeff_1(&mp, elim, 1).is_zero() {
        let c = poly_coeff_1(&mp, elim, 1);
        let rest = mp
            .coeffs_in(elim)
            .get(&0)
            .map(MultiPoly::to_expr)
            .unwrap_or_else(|| Expr::int(0));
        let repl = clean(&Expr::mul(vec![
            rat_expr(&c.neg_val().checked_recip().ok()?),
            rest,
        ]));
        let resolved = super::opt_ext::resolve_abs_on_interval(
            &sub_one(s_expr, elim, &repl),
            keep,
            &rat_expr(lo),
            &rat_expr(hi),
        )?;
        let poly = UniPoly::from_expr(&resolved, keep).ok()??;
        let iv = Interval::new(
            crate::ast::Bound::closed(rat_expr(lo)),
            crate::ast::Bound::closed(rat_expr(hi)),
        )
        .ok()?;
        let (val, kw) = opt_unipoly_on_closed(&poly, &iv, kind)?;
        return Some((val, clean(&sub_one(&repl, keep, &kw)), kw));
    }
    let c = poly_coeff_1(&mp, keep, 1);
    if c.is_zero() {
        return None;
    }
    let k_val = poly_const(&mp).neg_val().checked_div(&c).ok()?;
    if k_val < *lo || k_val > *hi {
        return None;
    }
    let val = clean(&sub_one(s_expr, keep, &rat_expr(&k_val)));
    val.free_symbols()
        .is_empty()
        .then(|| (val, rat_expr(&k_val), rat_expr(&k_val)))
}

fn extract_zero_factors(l: &Expr, r: &Expr) -> Option<Vec<Expr>> {
    let side = if const_rat(r) == Some(Rat::zero()) {
        l
    } else if const_rat(l) == Some(Rat::zero()) {
        r
    } else {
        return None;
    };
    let Expr::Mul(xs) = side else {
        return None;
    };
    let fs: Vec<Expr> = xs
        .iter()
        .filter(|x| !x.free_symbols().is_empty())
        .cloned()
        .collect();
    (fs.len() == 2).then_some(fs)
}
