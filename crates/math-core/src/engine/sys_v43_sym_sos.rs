//! Cyclic monotone cubic systems, underdetermined SOS polynomial systems, and
//! positive-definite 2D quadratic helpers for `sys_v43_trans`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, Opts, Solution, StepDetail, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::eval::{expr_from_rat, tuple_satisfies_all};
use super::guards::collect_intrinsic_guards;
use super::helpers::{
    Tuple, build_tuple_solution, extract_tuples, solve_sub_var, sub_expr, sub_one, subproof_from,
};
use super::sym_poly::{eq_to_multipoly, isolate_linear_var_poly};

/// Attempts cyclic monotone cubic and underdetermined SOS polynomial routes.
pub(super) fn try_solve_cyclic_or_sos(
    input: &Expr,
    items: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if let Some(sol) = solve_cyclic_monotone_cubic(input, items, vars)? {
        return Ok(Some(sol));
    }
    solve_sos_poly_system(input, items, vars, opts)
}

/// Route S2: Cyclic cubic `v_{i+1}^3 = P(v_i)` where `t^3 - P(t) = (t - r)^3` and `P(t) > 0`.
fn solve_cyclic_monotone_cubic(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != 3 || vars.len() != 3 {
        return Ok(None);
    }
    let Some(polys) = rows.iter().map(eq_to_multipoly).collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    for order in [
        [&vars[0], &vars[1], &vars[2]],
        [&vars[0], &vars[2], &vars[1]],
    ] {
        let Some(p_uni) = match_cyclic_cubic(&polys, order) else {
            continue;
        };
        let Some(r) = match_shifted_cube_pos_quad(&p_uni) else {
            continue;
        };
        let tuple: Tuple = vars
            .iter()
            .map(|v| (v.clone(), expr_from_rat(&r)))
            .collect();
        let domain = Domain::real();
        if tuple_satisfies_all(rows, &tuple, &domain) {
            return Ok(Some(build_tuple_solution(
                input,
                vars.to_vec(),
                vec![tuple],
                domain,
                "sys_v43_sym_cyclic_cubic",
                vec![expr_from_rat(&r)],
                None,
            )));
        }
    }
    Ok(None)
}

fn match_cyclic_cubic(polys: &[MultiPoly], order: [&SymbolId; 3]) -> Option<UniPoly> {
    let mut matched: Option<UniPoly> = None;
    for k in 0..3 {
        let found = polys
            .iter()
            .find_map(|poly| extract_cube_eq(poly, order[(k + 1) % 3], order[k]))?;
        match &matched {
            None => matched = Some(found),
            Some(prev) if *prev != found => return None,
            _ => {}
        }
    }
    matched
}

fn extract_cube_eq(poly: &MultiPoly, lhs_v: &SymbolId, rhs_v: &SymbolId) -> Option<UniPoly> {
    let coeffs = poly.coeffs_in(lhs_v);
    let c3 = coeffs.get(&3)?.as_constant()?.clone();
    if c3.is_zero() || coeffs.keys().any(|&d| d != 0 && d != 3) {
        return None;
    }
    let scale = c3.checked_recip().ok()?.neg_val();
    let rhs_p = coeffs.get(&0)?.checked_scale(&scale).ok()?;
    let uni = UniPoly::from_expr(&rhs_p.to_expr(), rhs_v).ok()??;
    (uni.degree() == Some(2)).then_some(uni)
}

fn match_shifted_cube_pos_quad(p: &UniPoly) -> Option<Rat> {
    let (a, b, c) = (p.coeff(2), p.coeff(1), p.coeff(0));
    if !a.is_positive() {
        return None;
    }
    let four_ac = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?;
    if !b
        .checked_mul(&b)
        .ok()?
        .checked_sub(&four_ac)
        .ok()?
        .is_negative()
    {
        return None;
    }
    let r = a.checked_div(&Rat::from_i64(3)).ok()?;
    let expect_b = r
        .checked_mul(&r)
        .ok()?
        .checked_mul(&Rat::from_i64(-3))
        .ok()?;
    let expect_c = r.checked_pow(3).ok()?;
    (b == expect_b && c == expect_c).then_some(r)
}

/// Route S3: Underdetermined SOS polynomial systems (2 eqs in 3 vars).
fn solve_sos_poly_system(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    if rows.len() != 2 || vars.len() != 3 {
        return Ok(None);
    }
    let (Some(p0), Some(p1)) = (eq_to_multipoly(&rows[0]), eq_to_multipoly(&rows[1])) else {
        return Ok(None);
    };
    for (sos_p, other_e) in [(&p0, &rows[1]), (&p1, &rows[0])] {
        let pv: Vec<SymbolId> = sos_p.to_expr().free_symbols().into_iter().collect();
        if pv.len() == 2
            && let Some((x0, y0)) = unique_pd_quad_zero(sos_p, &pv[0], &pv[1], true)
            && let Some(z_var) = vars.iter().find(|v| !pv.contains(v))
        {
            return finish_sos_3var(
                input,
                rows,
                vars,
                (&pv[0], &x0),
                (&pv[1], &y0),
                z_var,
                other_e,
                opts,
            );
        }
    }
    for (lin_p, quad_p) in [(&p0, &p1), (&p1, &p0)] {
        if let Some(sol) = solve_lin_elim_sos(input, rows, vars, lin_p, quad_p)? {
            return Ok(Some(sol));
        }
    }
    Ok(None)
}

fn solve_lin_elim_sos(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    lin_p: &MultiPoly,
    quad_p: &MultiPoly,
) -> Result<Option<Solution>, Unsupported> {
    let Some((z_var, z_expr)) = isolate_linear_var_poly(lin_p, vars) else {
        return Ok(None);
    };
    let rem_v: Vec<SymbolId> = vars.iter().filter(|v| *v != &z_var).cloned().collect();
    let Some(q2) = MultiPoly::from_expr(&sub_one(&quad_p.to_expr(), &z_var, &z_expr))? else {
        return Ok(None);
    };
    let Some((x0, y0)) = unique_pd_quad_zero(&q2, &rem_v[0], &rem_v[1], true) else {
        return Ok(None);
    };
    let mut m = BTreeMap::from([
        (rem_v[0].clone(), expr_from_rat(&x0)),
        (rem_v[1].clone(), expr_from_rat(&y0)),
    ]);
    m.insert(z_var.clone(), canon(&sub_expr(&z_expr, &m))?);
    let domain = Domain::real();
    if !tuple_satisfies_all(rows, &m, &domain) {
        return Ok(None);
    }
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        vec![m],
        domain,
        "sys_v43_sym_sos",
        vec![Expr::Symbol(z_var)],
        None,
    )))
}

#[allow(clippy::too_many_arguments)]
fn finish_sos_3var(
    input: &Expr,
    rows: &[Expr],
    vars: &[SymbolId],
    vx: (&SymbolId, &Rat),
    vy: (&SymbolId, &Rat),
    z_var: &SymbolId,
    other_row: &Expr,
    opts: &Opts,
) -> Result<Option<Solution>, Unsupported> {
    let partial = BTreeMap::from([
        (vx.0.clone(), expr_from_rat(vx.1)),
        (vy.0.clone(), expr_from_rat(vy.1)),
    ]);
    let Some(z_sol) = solve_sub_var(&canon(&sub_expr(other_row, &partial))?, z_var, opts) else {
        return Ok(None);
    };
    let Some(z_ts) = extract_tuples(&z_sol.answer, std::slice::from_ref(z_var)) else {
        return Ok(None);
    };
    let mut domain = Domain::real();
    collect_intrinsic_guards(input, &mut domain);
    let mut out = Vec::new();
    for zt in z_ts {
        let Some(zv) = zt.get(z_var) else { continue };
        let mut full = partial.clone();
        full.insert(z_var.clone(), zv.clone());
        if tuple_satisfies_all(rows, &full, &domain) {
            out.push(full);
        }
    }
    let detail = Some(StepDetail::SubProof(Box::new(subproof_from(z_sol))));
    Ok(Some(build_tuple_solution(
        input,
        vars.to_vec(),
        out,
        domain,
        "sys_v43_sym_sos",
        vec![Expr::Symbol(vx.0.clone()), Expr::Symbol(vy.0.clone())],
        detail,
    )))
}

/// If `poly` is a positive-definite 2D quadratic with minimum `0` (negating allowed only when
/// `allow_neg` is true for equalities), returns its unique minimizer `(x0, y0)`.
pub(super) fn unique_pd_quad_zero(
    poly: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    allow_neg: bool,
) -> Option<(Rat, Rat)> {
    let (a, b, c, d, e, _f) = quad2_coeffs(poly, x, y)?;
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
    let two = Rat::from_i64(2);
    let x0 = b
        .checked_mul(&e)
        .ok()?
        .checked_sub(&two.checked_mul(&c).ok()?.checked_mul(&d).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let y0 = b
        .checked_mul(&d)
        .ok()?
        .checked_sub(&two.checked_mul(&a).ok()?.checked_mul(&e).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let vals = BTreeMap::from([(x.clone(), x0.clone()), (y.clone(), y0.clone())]);
    poly.eval(&vals).ok()?.is_zero().then_some((x0, y0))
}

pub(super) fn quad2_coeffs(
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
