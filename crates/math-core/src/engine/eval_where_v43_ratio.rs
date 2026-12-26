//! Case C (underdetermined linear ratio combination) and Case B1 (parametric
//! 2x2 linear ratio elimination) for `eval_where`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, MethodId, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::super::super::poly_extract::rat_expr;
use super::super::{finalize_expr_solution, flatten_cond};
use super::{eq_rational_diff, homog_degree, is_var_guarded_nonzero, mono_to_poly};

/// Case B1: 2x2 linear parametric ratio elimination (`3vt + wt = S, 2vt = S -> v/w`).
pub(super) fn try_parametric_linear_2x2(
    input: &Expr,
    target: &Expr,
    eqs: &[Expr],
    guards: &[Expr],
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if eqs.len() != 2 || matches!(target, Expr::FuncCall { .. }) {
        return Ok(None);
    }
    let t_syms: Vec<SymbolId> = target.free_symbols().into_iter().collect();
    if t_syms.len() != 2 {
        return Ok(None);
    }
    let (u, v) = (&t_syms[0], &t_syms[1]);
    let (Some((a1, b1, c1)), Some((a2, b2, c2))) = (
        linear_in_pair(&eqs[0], u, v)?,
        linear_in_pair(&eqs[1], u, v)?,
    ) else {
        return Ok(None);
    };
    let det = a1.checked_mul(&b2)?.checked_sub(&a2.checked_mul(&b1)?)?;
    if !poly_nonzero_from_guards(&det, guards) {
        return Ok(None);
    }
    let u_num = c1.checked_mul(&b2)?.checked_sub(&c2.checked_mul(&b1)?)?;
    let v_num = a1.checked_mul(&c2)?.checked_sub(&a2.checked_mul(&c1)?)?;
    let Some(val) = eval_homog_ratio_at(target, &t_syms, u, v, &u_num, &v_num)? else {
        return Ok(None);
    };
    Ok(finalize_expr_solution(
        input,
        MethodId::PolyStandard,
        rat_expr(&val),
        None,
    ))
}

fn eval_homog_ratio_at(
    target: &Expr,
    t_syms: &[SymbolId],
    u: &SymbolId,
    v: &SymbolId,
    u_num: &MultiPoly,
    v_num: &MultiPoly,
) -> Result<Option<Rat>, Unsupported> {
    let Some((tn, td)) = extract_multivar_rational(target)? else {
        return Ok(None);
    };
    let (Some(dn), Some(dd)) = (homog_degree(&tn, t_syms), homog_degree(&td, t_syms)) else {
        return Ok(None);
    };
    if dn != dd {
        return Ok(None);
    }
    let sn = tn.substitute_var(u, u_num)?.substitute_var(v, v_num)?;
    let sd = td.substitute_var(u, u_num)?.substitute_var(v, v_num)?;
    if sd.is_zero() {
        return Ok(None);
    }
    Ok(sn.exact_div(&sd)?.and_then(|q| q.as_constant().cloned()))
}

fn linear_in_pair(
    eq: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Result<Option<(MultiPoly, MultiPoly, MultiPoly)>, Unsupported> {
    let Some((num, _)) = eq_rational_diff(eq)? else {
        return Ok(None);
    };
    let (mut a, mut b, mut c) = (MultiPoly::zero(), MultiPoly::zero(), MultiPoly::zero());
    for (mono, coeff) in num.terms() {
        let eu = mono.get(u).copied().unwrap_or(0);
        let ev = mono.get(v).copied().unwrap_or(0);
        if eu + ev > 1 {
            return Ok(None);
        }
        let rest = mono_to_poly(mono, u, v, coeff)?;
        if eu == 1 {
            a = a.checked_add(&rest)?;
        } else if ev == 1 {
            b = b.checked_add(&rest)?;
        } else {
            c = c.checked_sub(&rest)?;
        }
    }
    Ok(Some((a, b, c)))
}

fn poly_nonzero_from_guards(poly: &MultiPoly, guards: &[Expr]) -> bool {
    let Some((mono, _)) = (poly.terms().len() == 1)
        .then(|| poly.terms().iter().next())
        .flatten()
    else {
        return false;
    };
    mono.keys().all(|s| is_var_guarded_nonzero(s, guards))
}

/// Case C entrypoint: solves underdetermined linear ratio combinations.
pub(crate) fn try_solve_linear_ratio(
    input: &Expr,
    target: &Expr,
    cond: &Expr,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let (eqs, guards) = flatten_cond(cond);
    if !guards.is_empty()
        || !(2..=5).contains(&eqs.len())
        || matches!(target, Expr::FuncCall { .. })
    {
        return Ok(None);
    }
    let Some((scale_sym, target_lin, target_scale, inv_target)) = extract_ratio_target(target)?
    else {
        return Ok(None);
    };
    let Some((rows, rhs_coeffs, vars)) = collect_ratio_rows(&eqs, &scale_sym, &target_lin)? else {
        return Ok(None);
    };
    let Some(weights) = solve_linear_combo(&rows, &target_lin, &vars)? else {
        return Ok(None);
    };
    let Some(result) = combine_ratio_weights(&weights, &rhs_coeffs, &target_scale, inv_target)?
    else {
        return Ok(None);
    };
    Ok(finalize_expr_solution(
        input,
        MethodId::PolyStandard,
        rat_expr(&result),
        None,
    ))
}

type RatioRows = (Vec<BTreeMap<SymbolId, Rat>>, Vec<Rat>, Vec<SymbolId>);

fn collect_ratio_rows(
    eqs: &[Expr],
    scale_sym: &SymbolId,
    target_lin: &BTreeMap<SymbolId, Rat>,
) -> Result<Option<RatioRows>, Unsupported> {
    let mut rows = Vec::with_capacity(eqs.len());
    let mut rhs_coeffs = Vec::with_capacity(eqs.len());
    let mut var_set: BTreeSet<SymbolId> = target_lin.keys().cloned().collect();
    for eq in eqs {
        let Some((lin, c_scale)) = extract_linear_ratio_eq(eq, scale_sym)? else {
            return Ok(None);
        };
        var_set.extend(lin.keys().cloned());
        rows.push(lin);
        rhs_coeffs.push(c_scale);
    }
    Ok(Some((rows, rhs_coeffs, var_set.into_iter().collect())))
}

fn combine_ratio_weights(
    weights: &[Rat],
    rhs_coeffs: &[Rat],
    target_scale: &Rat,
    inv_target: bool,
) -> Result<Option<Rat>, Unsupported> {
    let mut total = Rat::zero();
    for (w, c) in weights.iter().zip(rhs_coeffs) {
        let prod = w
            .checked_mul(c)
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
        total = total
            .checked_add(&prod)
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    }
    if inv_target {
        if total.is_zero() {
            return Ok(None);
        }
        return Ok(Some(
            target_scale
                .checked_div(&total)
                .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?,
        ));
    }
    Ok(Some(total.checked_div(target_scale).map_err(|_| {
        Unsupported::OutOfScope("division_by_zero")
    })?))
}

type LinCoeffs = BTreeMap<SymbolId, Rat>;
type RatioTarget = (SymbolId, LinCoeffs, Rat, bool);

fn extract_ratio_target(target: &Expr) -> Result<Option<RatioTarget>, Unsupported> {
    let Some((num, den)) = extract_multivar_rational(target)? else {
        return Ok(None);
    };
    if let Some((s, q)) = single_linear_var(&num)
        && let Some(lin) = pure_linear_form(&den, &s)
    {
        return Ok(Some((s, lin, q, true)));
    }
    if let Some((s, q)) = single_linear_var(&den)
        && let Some(lin) = pure_linear_form(&num, &s)
    {
        return Ok(Some((s, lin, q, false)));
    }
    Ok(None)
}

fn extract_linear_ratio_eq(
    eq: &Expr,
    scale_sym: &SymbolId,
) -> Result<Option<(LinCoeffs, Rat)>, Unsupported> {
    let Some((num, _)) = eq_rational_diff(eq)? else {
        return Ok(None);
    };
    let mut lin = BTreeMap::new();
    let mut s_coeff = Rat::zero();
    for (mono, coeff) in num.terms() {
        let Some((sym, &exp)) = (mono.len() == 1).then(|| mono.iter().next()).flatten() else {
            return Ok(None);
        };
        if exp != 1 {
            return Ok(None);
        }
        if sym == scale_sym {
            s_coeff = s_coeff
                .checked_add(coeff)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
        } else {
            lin.insert(sym.clone(), coeff.clone());
        }
    }
    if s_coeff.is_zero() || lin.is_empty() {
        return Ok(None);
    }
    Ok(Some((lin, s_coeff.neg_val())))
}

fn single_linear_var(poly: &MultiPoly) -> Option<(SymbolId, Rat)> {
    let (mono, coeff) = (poly.terms().len() == 1).then(|| poly.terms().iter().next())??;
    if mono.len() != 1 || coeff.is_zero() {
        return None;
    }
    let (sym, &exp) = mono.iter().next()?;
    (exp == 1).then(|| (sym.clone(), coeff.clone()))
}

fn pure_linear_form(poly: &MultiPoly, excluded: &SymbolId) -> Option<BTreeMap<SymbolId, Rat>> {
    if poly.is_zero() {
        return None;
    }
    let mut out = BTreeMap::new();
    for (mono, coeff) in poly.terms() {
        let (sym, &exp) = (mono.len() == 1).then(|| mono.iter().next())??;
        if exp != 1 || sym == excluded {
            return None;
        }
        out.insert(sym.clone(), coeff.clone());
    }
    Some(out)
}

fn solve_linear_combo(
    rows: &[BTreeMap<SymbolId, Rat>],
    target: &BTreeMap<SymbolId, Rat>,
    vars: &[SymbolId],
) -> Result<Option<Vec<Rat>>, Unsupported> {
    let m = rows.len();
    let mut mat = vec![vec![Rat::zero(); m + 1]; vars.len()];
    for (r, v) in vars.iter().enumerate() {
        for (c, row) in rows.iter().enumerate() {
            if let Some(val) = row.get(v) {
                mat[r][c] = val.clone();
            }
        }
        if let Some(val) = target.get(v) {
            mat[r][m] = val.clone();
        }
    }
    rref_solve(&mut mat, m)
}

fn rref_solve(mat: &mut [Vec<Rat>], cols: usize) -> Result<Option<Vec<Rat>>, Unsupported> {
    let rows = mat.len();
    let mut pivots = Vec::new();
    let mut r = 0usize;
    for c in 0..cols {
        let Some(p) = (r..rows).find(|&i| !mat[i][c].is_zero()) else {
            continue;
        };
        mat.swap(r, p);
        scale_pivot_row(&mut mat[r], c, cols)?;
        eliminate_column(mat, r, c, cols)?;
        pivots.push((r, c));
        r += 1;
    }
    if mat[r..].iter().any(|row| !row[cols].is_zero()) {
        return Ok(None);
    }
    let mut sol = vec![Rat::zero(); cols];
    for (pr, pc) in pivots {
        sol[pc] = mat[pr][cols].clone();
    }
    Ok(Some(sol))
}

fn scale_pivot_row(row: &mut [Rat], c: usize, cols: usize) -> Result<(), Unsupported> {
    let inv = row[c]
        .checked_recip()
        .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
    for cell in &mut row[c..=cols] {
        *cell = cell
            .checked_mul(&inv)
            .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    }
    Ok(())
}

fn eliminate_column(
    mat: &mut [Vec<Rat>],
    pivot_row: usize,
    c: usize,
    cols: usize,
) -> Result<(), Unsupported> {
    for i in 0..mat.len() {
        if i == pivot_row || mat[i][c].is_zero() {
            continue;
        }
        let factor = mat[i][c].clone();
        for j in c..=cols {
            let sub = factor
                .checked_mul(&mat[pivot_row][j])
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            mat[i][j] = mat[i][j]
                .checked_sub(&sub)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
        }
    }
    Ok(())
}
