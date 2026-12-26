//! Independent TCB verification for Case B1 (parametric 2x2 linear ratio)
//! and Case C (underdetermined linear ratio via explicit `MultiPoly` identity).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, SymbolId};
use crate::num::Rat;
use crate::poly::MultiPoly;
use crate::poly::rational::extract_multivar_rational;

use super::super::{ClaimedValues, flatten_cond_tcb, rat_to_expr_tcb, val_equiv_tcb};
use super::{eq_diff_rat_tcb, homog_deg_tcb, mono_to_poly_tcb, var_guarded_nonzero_tcb};

/// Independently verifies Case B1 parametric 2x2 linear ratio elimination.
pub(super) fn check_parametric_linear_tcb(
    target: &Expr,
    cond: &Expr,
    claimed: &ClaimedValues<'_>,
) -> bool {
    let ClaimedValues::Single(ans) = claimed else {
        return false;
    };
    let (eqs, guards) = flatten_cond_tcb(cond);
    if eqs.len() != 2 || matches!(target, Expr::FuncCall { .. }) {
        return false;
    }
    let t_syms: Vec<SymbolId> = target.free_symbols().into_iter().collect();
    if t_syms.len() != 2 {
        return false;
    }
    let (u, v) = (&t_syms[0], &t_syms[1]);
    let Some((u_num, v_num)) = cramer_pair_tcb(&eqs[0], &eqs[1], u, v, &guards) else {
        return false;
    };
    eval_ratio_cramer_tcb(target, &t_syms, u, v, &u_num, &v_num)
        .is_some_and(|val| val_equiv_tcb(&rat_to_expr_tcb(&val), ans))
}

fn cramer_pair_tcb(
    e1: &Expr,
    e2: &Expr,
    u: &SymbolId,
    v: &SymbolId,
    guards: &[Expr],
) -> Option<(MultiPoly, MultiPoly)> {
    let (a1, b1, c1) = linear_pair_tcb(e1, u, v)?;
    let (a2, b2, c2) = linear_pair_tcb(e2, u, v)?;
    let det = det2_poly(&a1, &b1, &a2, &b2)?;
    if !poly_nonzero_guards_tcb(&det, guards) {
        return None;
    }
    Some((
        det2_poly(&c1, &b1, &c2, &b2)?,
        det2_poly(&a1, &c1, &a2, &c2)?,
    ))
}

fn det2_poly(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly, d: &MultiPoly) -> Option<MultiPoly> {
    a.checked_mul(d)
        .ok()?
        .checked_sub(&c.checked_mul(b).ok()?)
        .ok()
}

fn eval_ratio_cramer_tcb(
    target: &Expr,
    t_syms: &[SymbolId],
    u: &SymbolId,
    v: &SymbolId,
    u_num: &MultiPoly,
    v_num: &MultiPoly,
) -> Option<Rat> {
    let (tn, td) = extract_multivar_rational(target).ok()??;
    let (dn, dd) = (homog_deg_tcb(&tn, t_syms)?, homog_deg_tcb(&td, t_syms)?);
    if dn != dd {
        return None;
    }
    let sn = tn
        .substitute_var(u, u_num)
        .ok()?
        .substitute_var(v, v_num)
        .ok()?;
    let sd = td
        .substitute_var(u, u_num)
        .ok()?
        .substitute_var(v, v_num)
        .ok()?;
    if sd.is_zero() {
        return None;
    }
    sn.exact_div(&sd).ok()??.as_constant().cloned()
}

fn linear_pair_tcb(
    eq: &Expr,
    u: &SymbolId,
    v: &SymbolId,
) -> Option<(MultiPoly, MultiPoly, MultiPoly)> {
    let (num, _) = eq_diff_rat_tcb(eq)?;
    let (mut a, mut b, mut c) = (MultiPoly::zero(), MultiPoly::zero(), MultiPoly::zero());
    for (mono, coeff) in num.terms() {
        let (eu, ev) = (
            mono.get(u).copied().unwrap_or(0),
            mono.get(v).copied().unwrap_or(0),
        );
        if eu + ev > 1 {
            return None;
        }
        let rest = mono_to_poly_tcb(mono, u, v, coeff)?;
        if eu == 1 {
            a = a.checked_add(&rest).ok()?;
        } else if ev == 1 {
            b = b.checked_add(&rest).ok()?;
        } else {
            c = c.checked_sub(&rest).ok()?;
        }
    }
    Some((a, b, c))
}

fn poly_nonzero_guards_tcb(poly: &MultiPoly, guards: &[Expr]) -> bool {
    let Some((mono, _)) = (poly.terms().len() == 1)
        .then(|| poly.terms().iter().next())
        .flatten()
    else {
        return false;
    };
    mono.keys().all(|s| var_guarded_nonzero_tcb(s, guards))
}

/// Independently verifies Case C underdetermined linear ratio combinations.
pub(super) fn check_linear_ratio_tcb(
    target: &Expr,
    cond: &Expr,
    claimed: &ClaimedValues<'_>,
) -> bool {
    let ClaimedValues::Single(ans) = claimed else {
        return false;
    };
    let (eqs, guards) = flatten_cond_tcb(cond);
    if !guards.is_empty()
        || !(2..=5).contains(&eqs.len())
        || matches!(target, Expr::FuncCall { .. })
    {
        return false;
    }
    let Some((scale_sym, t_lin, t_scale, inv)) = extract_ratio_target_tcb(target) else {
        return false;
    };
    let Some((eq_polys, rows, rhs, vars)) = extract_ratio_eqs_tcb(&eqs, &scale_sym, &t_lin) else {
        return false;
    };
    let Some(weights) = solve_combo_tcb(&rows, &t_lin, &vars) else {
        return false;
    };
    let Some(total) = verify_poly_identity_tcb(&eq_polys, &weights, &t_lin, &rhs, &scale_sym)
    else {
        return false;
    };
    let expected = if inv {
        (!total.is_zero())
            .then(|| t_scale.checked_div(&total).ok())
            .flatten()
    } else {
        total.checked_div(&t_scale).ok()
    };
    expected.is_some_and(|r| val_equiv_tcb(&rat_to_expr_tcb(&r), ans))
}

fn verify_poly_identity_tcb(
    eq_polys: &[MultiPoly],
    weights: &[Rat],
    t_lin: &BTreeMap<SymbolId, Rat>,
    rhs: &[Rat],
    scale_sym: &SymbolId,
) -> Option<Rat> {
    let mut combo = MultiPoly::zero();
    let mut total = Rat::zero();
    for ((poly, w), c) in eq_polys.iter().zip(weights).zip(rhs) {
        combo = combo.checked_add(&poly.checked_scale(w).ok()?).ok()?;
        total = total.checked_add(&w.checked_mul(c).ok()?).ok()?;
    }
    let mut target_poly = MultiPoly::zero();
    for (v, coeff) in t_lin {
        let term = MultiPoly::var(v.clone()).checked_scale(coeff).ok()?;
        target_poly = target_poly.checked_add(&term).ok()?;
    }
    let scale_term = MultiPoly::var(scale_sym.clone())
        .checked_scale(&total)
        .ok()?;
    let expected_poly = target_poly.checked_sub(&scale_term).ok()?;
    (combo == expected_poly).then_some(total)
}

fn extract_ratio_target_tcb(
    target: &Expr,
) -> Option<(SymbolId, BTreeMap<SymbolId, Rat>, Rat, bool)> {
    let (num, den) = extract_multivar_rational(target).ok()??;
    if let Some((s, q)) = single_var_tcb(&num)
        && let Some(lin) = pure_lin_tcb(&den, &s)
    {
        return Some((s, lin, q, true));
    }
    if let Some((s, q)) = single_var_tcb(&den)
        && let Some(lin) = pure_lin_tcb(&num, &s)
    {
        return Some((s, lin, q, false));
    }
    None
}

type RatioEqData = (
    Vec<MultiPoly>,
    Vec<BTreeMap<SymbolId, Rat>>,
    Vec<Rat>,
    Vec<SymbolId>,
);

fn extract_ratio_eqs_tcb(
    eqs: &[Expr],
    scale_sym: &SymbolId,
    t_lin: &BTreeMap<SymbolId, Rat>,
) -> Option<RatioEqData> {
    let (mut polys, mut rows, mut rhs) = (Vec::new(), Vec::new(), Vec::new());
    let mut vars: BTreeSet<SymbolId> = t_lin.keys().cloned().collect();
    for eq in eqs {
        let (num, _) = eq_diff_rat_tcb(eq)?;
        let (mut lin, mut sc) = (BTreeMap::new(), Rat::zero());
        for (mono, coeff) in num.terms() {
            let (sym, &exp) = (mono.len() == 1).then(|| mono.iter().next())??;
            if exp != 1 {
                return None;
            }
            if sym == scale_sym {
                sc = sc.checked_add(coeff).ok()?;
            } else {
                lin.insert(sym.clone(), coeff.clone());
            }
        }
        if sc.is_zero() || lin.is_empty() {
            return None;
        }
        vars.extend(lin.keys().cloned());
        polys.push(num);
        rows.push(lin);
        rhs.push(sc.neg_val());
    }
    Some((polys, rows, rhs, vars.into_iter().collect()))
}

fn single_var_tcb(poly: &MultiPoly) -> Option<(SymbolId, Rat)> {
    let (mono, coeff) = (poly.terms().len() == 1).then(|| poly.terms().iter().next())??;
    let (sym, &exp) = (mono.len() == 1 && !coeff.is_zero()).then(|| mono.iter().next())??;
    (exp == 1).then(|| (sym.clone(), coeff.clone()))
}

fn pure_lin_tcb(poly: &MultiPoly, excluded: &SymbolId) -> Option<BTreeMap<SymbolId, Rat>> {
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

fn solve_combo_tcb(
    rows: &[BTreeMap<SymbolId, Rat>],
    target: &BTreeMap<SymbolId, Rat>,
    vars: &[SymbolId],
) -> Option<Vec<Rat>> {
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
    rref_tcb(&mut mat, m)
}

fn rref_tcb(mat: &mut [Vec<Rat>], m: usize) -> Option<Vec<Rat>> {
    let mut pivots = Vec::new();
    let mut r = 0usize;
    for c in 0..m {
        let Some(p) = (r..mat.len()).find(|&i| !mat[i][c].is_zero()) else {
            continue;
        };
        mat.swap(r, p);
        let inv = mat[r][c].checked_recip().ok()?;
        for cell in &mut mat[r][c..=m] {
            *cell = cell.checked_mul(&inv).ok()?;
        }
        for i in 0..mat.len() {
            if i == r || mat[i][c].is_zero() {
                continue;
            }
            let f = mat[i][c].clone();
            for j in c..=m {
                let sub = f.checked_mul(&mat[r][j]).ok()?;
                mat[i][j] = mat[i][j].checked_sub(&sub).ok()?;
            }
        }
        pivots.push((r, c));
        r += 1;
    }
    if mat[r..].iter().any(|row| !row[m].is_zero()) {
        return None;
    }
    let mut sol = vec![Rat::zero(); m];
    for (pr, pc) in pivots {
        sol[pc] = mat[pr][m].clone();
    }
    Some(sol)
}
