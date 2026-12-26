//! Geometric multivariable optimization solvers for `opt_v43`:
//! Euclidean distance sums, implicit quadratic discriminants, and piecewise-linear LP duals.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;
use crate::verify::{domain_check_substitute, trig_v43_interval_verify};

use super::helpers::{
    const_rat, eval_clean, poly_const, poly_cross_coeff, poly_lin_coeff, poly_quad_coeff,
    poly_roots_in_bounds, rat_to_expr,
};
use super::multivar_rad::solve_multivar_rad;
use super::parse::{MultivarOpt, OptBounds};
use super::parse_mv::encode_mv_result;

/// Dispatches geometric and structured multivariable solvers.
pub(super) fn solve_multivar_ext(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    solve_euclidean_dist_sum(mv)
        .or_else(|| solve_implicit_discriminant(mv))
        .or_else(|| solve_piecewise_linear_lp(mv))
        .or_else(|| solve_multivar_rad(mv))
}

fn solve_euclidean_dist_sum(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if !mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() || !mv.ineqs.is_empty() {
        return None;
    }
    let Expr::Add(xs) = &mv.obj else {
        return None;
    };
    let [
        Expr::Func(FuncKind::Sqrt, a1),
        Expr::Func(FuncKind::Sqrt, a2),
    ] = xs.as_slice()
    else {
        return None;
    };
    let ([r1], [r2]) = (a1.as_slice(), a2.as_slice()) else {
        return None;
    };
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let ((x1, y1), (x2, y2)) = (complete_2d_sq(r1, x, y)?, complete_2d_sq(r2, x, y)?);
    let (dx, dy) = (x1.checked_sub(&x2).ok()?, y1.checked_sub(&y2).ok()?);
    let dist_sq = dx
        .checked_mul(&dx)
        .ok()?
        .checked_add(&dy.checked_mul(&dy).ok()?)
        .ok()?;
    let val = eval_clean(&Expr::func(FuncKind::Sqrt, vec![rat_to_expr(&dist_sq)]));
    let mut env = BTreeMap::new();
    env.insert(x.clone(), eval_clean(&rat_to_expr(&x1)));
    env.insert(y.clone(), eval_clean(&rat_to_expr(&y1)));
    encode_mv_result(mv, val, &env, Vec::new())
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
    let expected_c = x0
        .checked_mul(&x0)
        .ok()?
        .checked_add(&y0.checked_mul(&y0).ok()?)
        .ok()?;
    (poly_const(&p) == expected_c).then_some((x0, y0))
}

fn solve_implicit_discriminant(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if mv.vars.len() != 2 || mv.eqs.len() != 1 || !mv.ineqs.is_empty() || !mv.neqs.is_empty() {
        return None;
    }
    let Expr::Symbol(obj_var) = &mv.obj else {
        return None;
    };
    let other_var = mv.vars.iter().find(|v| *v != obj_var)?;
    let Expr::Rel(RelOp::Eq, l, r) = &mv.eqs[0] else {
        return None;
    };
    let res = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    let (a_p, b_p, c_p) = quad_coeffs_in(&res, other_var, obj_var)?;
    let disc = b_p
        .checked_mul(&b_p)
        .ok()?
        .checked_sub(
            &a_p.checked_mul(&c_p)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let y_star = extremal_const(
        &poly_roots_in_bounds(&disc, &OptBounds::default())?,
        mv.kind.is_min(),
    )?;
    let px =
        UniPoly::from_expr(&domain_check_substitute(&res, obj_var, &y_star), other_var).ok()??;
    let x_star = poly_roots_in_bounds(&px, &OptBounds::default())?
        .into_iter()
        .next()?;
    let mut env = BTreeMap::new();
    env.insert(obj_var.clone(), y_star.clone());
    env.insert(other_var.clone(), x_star);
    encode_mv_result(mv, y_star, &env, Vec::new())
}

fn extremal_const(vals: &[Expr], is_min: bool) -> Option<Expr> {
    let mut best = vals.first()?;
    for v in &vals[1..] {
        let ord = trig_v43_interval_verify::cmp_const_real(v, best)?;
        if (is_min && ord == Ordering::Less) || (!is_min && ord == Ordering::Greater) {
            best = v;
        }
    }
    Some(best.clone())
}

fn quad_coeffs_in(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let p = MultiPoly::from_expr(expr).ok()??;
    let (mut ca, mut cb, mut cc) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (m, coeff) in p.terms() {
        let (dx, dy) = (
            m.get(x).copied().unwrap_or(0),
            m.get(y).copied().unwrap_or(0),
        );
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

/// Solves 2-var 3-term `min sum w_i |a_i x + b_i y + d_i|` with exact LP dual certificate.
fn solve_piecewise_linear_lp(mv: &MultivarOpt) -> Option<(Expr, Vec<Expr>)> {
    if !mv.kind.is_min() || mv.vars.len() != 2 || !mv.eqs.is_empty() || !mv.ineqs.is_empty() {
        return None;
    }
    let (x, y) = (&mv.vars[0], &mv.vars[1]);
    let terms = parse_abs_linear_2d(&mv.obj, x, y)?;
    if terms.len() != 3 {
        return None;
    }
    let mut best: Option<(Rat, Rat, Rat)> = None;
    for i in 0..3 {
        for j in (i + 1)..3 {
            let Some((vx, vy)) = intersect_2d(&terms[i], &terms[j]) else {
                continue;
            };
            let val = eval_abs_sum_2d(&terms, &vx, &vy)?;
            if best.as_ref().is_none_or(|(bv, _, _)| val < *bv) {
                best = Some((val, vx, vy));
            }
        }
    }
    let (v_star, x_star, y_star) = best?;
    let duals = solve_3x3_dual(&terms, &v_star)?;
    let mut env = BTreeMap::new();
    env.insert(x.clone(), eval_clean(&rat_to_expr(&x_star)));
    env.insert(y.clone(), eval_clean(&rat_to_expr(&y_star)));
    let dual_tuple = Expr::func_call(
        SymbolId::new("tuple_expr"),
        0,
        duals.iter().map(rat_to_expr).collect(),
    );
    encode_mv_result(
        mv,
        eval_clean(&rat_to_expr(&v_star)),
        &env,
        vec![dual_tuple],
    )
}

type LinTerm2 = (Rat, Rat, Rat, Rat);

fn parse_abs_linear_2d(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Vec<LinTerm2>> {
    let Expr::Add(xs) = expr else {
        return None;
    };
    let mut out = Vec::with_capacity(xs.len());
    for item in xs {
        let (w, inner) = match item {
            Expr::Func(FuncKind::Abs, a) if a.len() == 1 => (Rat::one(), &a[0]),
            Expr::Mul(ms) if ms.len() == 2 => {
                if let (Some(r), Expr::Func(FuncKind::Abs, a)) = (const_rat(&ms[0]), &ms[1])
                    && a.len() == 1
                {
                    (r, &a[0])
                } else if let (Expr::Func(FuncKind::Abs, a), Some(r)) = (&ms[0], const_rat(&ms[1]))
                    && a.len() == 1
                {
                    (r, &a[0])
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        let p = MultiPoly::from_expr(inner).ok()??;
        if !w.is_positive() || !p.terms().keys().all(|m| m.values().sum::<u32>() <= 1) {
            return None;
        }
        out.push((
            w,
            poly_lin_coeff(&p, x),
            poly_lin_coeff(&p, y),
            poly_const(&p),
        ));
    }
    Some(out)
}

fn intersect_2d(t1: &LinTerm2, t2: &LinTerm2) -> Option<(Rat, Rat)> {
    let det =
        t1.1.checked_mul(&t2.2)
            .ok()?
            .checked_sub(&t1.2.checked_mul(&t2.1).ok()?)
            .ok()?;
    if det.is_zero() {
        return None;
    }
    let nx =
        t1.2.checked_mul(&t2.3)
            .ok()?
            .checked_sub(&t2.2.checked_mul(&t1.3).ok()?)
            .ok()?;
    let ny =
        t2.1.checked_mul(&t1.3)
            .ok()?
            .checked_sub(&t1.1.checked_mul(&t2.3).ok()?)
            .ok()?;
    Some((nx.checked_div(&det).ok()?, ny.checked_div(&det).ok()?))
}

fn eval_abs_sum_2d(terms: &[LinTerm2], vx: &Rat, vy: &Rat) -> Option<Rat> {
    let mut sum = Rat::zero();
    for (w, a, b, d) in terms {
        let v = a
            .checked_mul(vx)
            .ok()?
            .checked_add(&b.checked_mul(vy).ok()?)
            .ok()?
            .checked_add(d)
            .ok()?;
        sum = sum.checked_add(&w.checked_mul(&v.abs()).ok()?).ok()?;
    }
    Some(sum)
}

fn solve_3x3_dual(terms: &[LinTerm2], target: &Rat) -> Option<[Rat; 3]> {
    let mut mat = [
        [
            terms[0].1.clone(),
            terms[1].1.clone(),
            terms[2].1.clone(),
            Rat::zero(),
        ],
        [
            terms[0].2.clone(),
            terms[1].2.clone(),
            terms[2].2.clone(),
            Rat::zero(),
        ],
        [
            terms[0].3.clone(),
            terms[1].3.clone(),
            terms[2].3.clone(),
            target.clone(),
        ],
    ];
    for col in 0..3 {
        let piv = (col..3).find(|&r| !mat[r][col].is_zero())?;
        mat.swap(col, piv);
        let pv = mat[col][col].clone();
        for cell in mat[col].iter_mut().skip(col) {
            *cell = cell.checked_div(&pv).ok()?;
        }
        for r in 0..3 {
            if r == col {
                continue;
            }
            let f = mat[r][col].clone();
            for c in col..4 {
                let sub = f.checked_mul(&mat[col][c]).ok()?;
                mat[r][c] = mat[r][c].checked_sub(&sub).ok()?;
            }
        }
    }
    let res = [mat[0][3].clone(), mat[1][3].clone(), mat[2][3].clone()];
    res.iter()
        .zip(terms)
        .all(|(c, t)| c.abs() <= t.0)
        .then_some(res)
}
