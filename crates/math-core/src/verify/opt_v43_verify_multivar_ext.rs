//! Independent TCB verifier for geometric multivariable extrema:
//! Euclidean distance sums, implicit quadratic discriminants, and piecewise-linear LP duals.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::{domain_check, eval, exact_eval, interval_roots, sturm};
use super::multivar_cert::{poly_cross_coeff, poly_lin_coeff, poly_quad_coeff};
use super::multivar_rad::verify_multivar_rad;
use super::parse::MultivarOpt;
use super::parse_mv::{eval_closed_matches, rat_to_expr};
use super::sturm_cert::{poly_nonneg_on, root_count_open};

/// Dispatches geometric and structured multivariable certificates.
pub(super) fn verify_multivar_ext(
    mv: &MultivarOpt,
    val: &Expr,
    env: &BTreeMap<SymbolId, Expr>,
    step_args: &[Expr],
) -> bool {
    verify_euclidean_dist_sum(mv, val)
        || verify_implicit_discriminant(mv, val, env)
        || verify_piecewise_linear_dual(mv, val, step_args)
        || verify_multivar_rad(mv, val)
}

/// Proves `min sqrt((x-x1)^2+(y-y1)^2) + sqrt((x-x2)^2+(y-y2)^2) = dist(P1, P2)`.
fn verify_euclidean_dist_sum(mv: &MultivarOpt, val: &Expr) -> bool {
    if !mv.kind.is_min()
        || mv.vars.len() != 2
        || !mv.eqs.is_empty()
        || !mv.ineqs.is_empty()
        || !mv.neqs.is_empty()
    {
        return false;
    }
    let Expr::Add(xs) = &mv.obj else {
        return false;
    };
    let [
        Expr::Func(FuncKind::Sqrt, a1),
        Expr::Func(FuncKind::Sqrt, a2),
    ] = xs.as_slice()
    else {
        return false;
    };
    let ([r1], [r2]) = (a1.as_slice(), a2.as_slice()) else {
        return false;
    };
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let (Some((x1, y1)), Some((x2, y2))) = (complete_2d_sq(r1, x, y), complete_2d_sq(r2, x, y))
    else {
        return false;
    };
    let (Ok(dx), Ok(dy)) = (x1.checked_sub(&x2), y1.checked_sub(&y2)) else {
        return false;
    };
    let Ok(dist_sq) = dx
        .checked_mul(&dx)
        .and_then(|v| v.checked_add(&dy.checked_mul(&dy)?))
    else {
        return false;
    };
    eval_closed_matches(
        val,
        &Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&dist_sq)]),
    )
}

fn complete_2d_sq(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Rat, Rat)> {
    let p = MultiPoly::from_expr(expr).ok()??;
    if poly_quad_coeff(&p, x)? != Rat::one()
        || poly_quad_coeff(&p, y)? != Rat::one()
        || !poly_cross_coeff(&p, x, y).is_zero()
    {
        return None;
    }
    let two = Rat::from_i64(2);
    let x0 = poly_lin_coeff(&p, x).neg_val().checked_div(&two).ok()?;
    let y0 = poly_lin_coeff(&p, y).neg_val().checked_div(&two).ok()?;
    let c = p
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    let expected_c = x0
        .checked_mul(&x0)
        .ok()?
        .checked_add(&y0.checked_mul(&y0).ok()?)
        .ok()?;
    let rebuilt = Expr::add(vec![
        Expr::pow(
            Expr::add(vec![Expr::Symbol(x.clone()), rat_to_expr(&x0.neg_val())]),
            Expr::int(2),
        ),
        Expr::pow(
            Expr::add(vec![Expr::Symbol(y.clone()), rat_to_expr(&y0.neg_val())]),
            Expr::int(2),
        ),
    ]);
    (c == expected_c && eval::eval_diff_is_zero(expr, &rebuilt)).then_some((x0, y0))
}

/// Proves `opt_argmin/max((x, y), set_builder(y, F(x, y) = 0))` via quadratic discriminant in `x`.
fn verify_implicit_discriminant(
    mv: &MultivarOpt,
    val: &Expr,
    env: &BTreeMap<SymbolId, Expr>,
) -> bool {
    let Some((obj_var, other_var, res, y_star)) = parse_implicit_target(mv, val) else {
        return false;
    };
    let Some((a_p, b_p, c_p)) = quad_coeffs_in(&res, &other_var, &obj_var) else {
        return false;
    };
    let Ok(neg_disc) = b_p
        .checked_mul(&b_p)
        .and_then(|b2| b2.checked_sub(&a_p.checked_mul(&c_p)?.checked_scale(&Rat::from_i64(4))?))
        .and_then(|d| d.checked_neg())
    else {
        return false;
    };
    let (ray_lo, ray_hi) = if mv.kind.is_min() {
        (None, Some(&y_star))
    } else {
        (Some(&y_star), None)
    };
    if !poly_nonneg_on(&neg_disc, ray_lo, ray_hi)
        || root_count_open(&neg_disc, ray_lo, ray_hi) != Some(0)
        || !check_degenerate_lead(&a_p, &b_p, &c_p, &y_star, mv.kind.is_min())
    {
        return false;
    }
    if !mv.kind.is_arg() {
        return true;
    }
    let at_ystar = domain_check::substitute_expr(&res, &obj_var, val);
    let Ok(Some(px)) = UniPoly::from_expr(&at_ystar, &other_var) else {
        return false;
    };
    let Some(xs) = env.get(&other_var).and_then(exact_eval::constant_rational) else {
        return false;
    };
    sturm::real_root_count(&px).ok() == Some(1) && px.eval_rat(&xs).is_ok_and(|v| v.is_zero())
}

fn parse_implicit_target(mv: &MultivarOpt, val: &Expr) -> Option<(SymbolId, SymbolId, Expr, Rat)> {
    if mv.vars.len() != 2 || mv.eqs.len() != 1 || !mv.ineqs.is_empty() || !mv.neqs.is_empty() {
        return None;
    }
    let Expr::Symbol(obj_var) = &mv.obj else {
        return None;
    };
    let other_var = mv.vars.iter().find(|v| *v != obj_var)?.clone();
    let Expr::Rel(RelOp::Eq, l, r) = &mv.eqs[0] else {
        return None;
    };
    let res = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    Some((
        obj_var.clone(),
        other_var,
        res,
        exact_eval::constant_rational(val)?,
    ))
}

fn check_degenerate_lead(
    a_p: &UniPoly,
    b_p: &UniPoly,
    c_p: &UniPoly,
    y_star: &Rat,
    is_min: bool,
) -> bool {
    let Some(a_roots) = interval_roots::roots_of(a_p) else {
        return true;
    };
    for ar in a_roots {
        let in_ray = if is_min {
            ar.cmp_real(&QuadSurd::from_rat(y_star)).ok() == Some(Ordering::Less)
        } else {
            ar.cmp_real(&QuadSurd::from_rat(y_star)).ok() == Some(Ordering::Greater)
        };
        if in_ray {
            let (Ok(bv), Ok(cv)) = (b_p.eval_surd(&ar), c_p.eval_surd(&ar)) else {
                return false;
            };
            if !bv.is_zero() || cv.is_zero() {
                return false;
            }
        }
    }
    true
}

fn quad_coeffs_in(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let p = MultiPoly::from_expr(expr).ok()??;
    let (mut ca, mut cb, mut cc) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (m, coeff) in p.terms() {
        let dx = m.get(x).copied().unwrap_or(0);
        let dy = m.get(y).copied().unwrap_or(0);
        if m.keys().any(|k| k != x && k != y) || dx > 2 {
            return None;
        }
        let target = match dx {
            2 => &mut ca,
            1 => &mut cb,
            _ => &mut cc,
        };
        let entry = target.entry(dy as usize).or_insert_with(Rat::zero);
        *entry = entry.checked_add(coeff).ok()?;
    }
    let to_uni = |map: BTreeMap<usize, Rat>| -> Option<UniPoly> {
        let len = map.keys().next_back().map_or(0, |d| d + 1);
        let mut v = vec![Rat::zero(); len];
        for (d, c) in map {
            v[d] = c;
        }
        UniPoly::from_coeffs(v).ok()
    };
    Some((to_uni(ca)?, to_uni(cb)?, to_uni(cc)?))
}

/// Proves `min sum w_i |L_i(x)| >= v*` via LP dual certificate `c_i` (`|c_i| <= w_i`, `sum c_i L_i == v*`).
fn verify_piecewise_linear_dual(mv: &MultivarOpt, val: &Expr, step_args: &[Expr]) -> bool {
    if !mv.kind.is_min() || !mv.eqs.is_empty() || !mv.ineqs.is_empty() {
        return false;
    }
    let Some(Expr::FuncCall {
        name,
        order: 0,
        args: duals,
    }) = step_args.get(1)
    else {
        return false;
    };
    if name.as_str() != "tuple_expr" {
        return false;
    }
    let Some(terms) = parse_abs_linear_sum(&mv.obj) else {
        return false;
    };
    if terms.len() != duals.len() {
        return false;
    }
    let mut combo = Vec::with_capacity(terms.len());
    for ((w, inner), c_expr) in terms.iter().zip(duals) {
        let Some(c) = exact_eval::constant_rational(c_expr) else {
            return false;
        };
        if c.abs() > *w {
            return false;
        }
        combo.push(Expr::mul(vec![rat_to_expr(&c), inner.clone()]));
    }
    eval::eval_diff_is_zero(&Expr::add(combo), val)
}

fn parse_abs_linear_sum(expr: &Expr) -> Option<Vec<(Rat, Expr)>> {
    let Expr::Add(xs) = expr else {
        return None;
    };
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let (w, inner) = match x {
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), a[0].clone()),
            Expr::Mul(ms) if ms.len() == 2 => {
                if let (Some(r), Expr::Func(FuncKind::Abs, a)) =
                    (exact_eval::constant_rational(&ms[0]), &ms[1])
                    && a.len() == 1
                {
                    (r, a[0].clone())
                } else if let (Expr::Func(FuncKind::Abs, a), Some(r)) =
                    (&ms[0], exact_eval::constant_rational(&ms[1]))
                    && a.len() == 1
                {
                    (r, a[0].clone())
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        if !w.is_positive() {
            return None;
        }
        out.push((w, inner));
    }
    Some(out)
}
