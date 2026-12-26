//! Core exponential and variable-base power solver for `v43_lograd`:
//! variable-base `F^G op F^H`, same-base & two-base product/linear exponentials,
//! and shared exponential base/monomial extractors.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MethodId, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::poly_extract::rat_expr;
use super::dom::{RawSet, build_cells_from_crits, crit_from_expr, eval_const_f64};
use super::exp_homog::try_solve_exp_homog;
use super::exp_sub::{regroup_two_base_sides, try_single_base_sub};
use super::log::collect_endpoints;
use super::norm::{exact_const_log_ratio, expr_same, presimplify, rational_primitive_base};
use super::poly::{
    diff_expr, extract_rat_poly, flatten_add, flatten_mul, flip_op, mul_expr, neg_expr, sum_expr,
};
use super::solve_sub;

fn has_var_exp(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(_, e) if e.free_symbols().contains(var) => true,
        _ => expr.any_child(|c| has_var_exp(c, var)),
    }
}

/// Attempts exponential and variable-base power solving routes.
pub(super) fn try_solve_exp(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<(RawSet, &'static str, MethodId)> {
    if !has_var_exp(left, var) && !has_var_exp(right, var) {
        return None;
    }
    let (rule, method) = if op == RelOp::Eq {
        ("exp_eq_same_base", MethodId::ExponentialEqStandard)
    } else {
        ("ineq_exp_same_base", MethodId::InequalityTranscendental)
    };
    if let Some(set) = try_var_base_power(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_two_term_exp(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    if let Some(set) = try_single_base_sub(raw_input, op, left, right, var, depth) {
        let r = if op == RelOp::Eq {
            "exp_quad_roots"
        } else {
            rule
        };
        return Some((set, r, method));
    }
    if let Some(set) = try_solve_exp_homog(raw_input, op, left, right, var, depth) {
        return Some((set, rule, method));
    }
    None
}

fn try_var_base_power(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (f, g, h) = extract_same_var_base_pow(left, right, var)?;
    let prod = presimplify(
        &Expr::mul(vec![diff_expr(&f, &Expr::int(1)), diff_expr(&g, &h)]),
        var,
    );
    let (sub, _, _) = solve_sub(raw_input, op, &prod, &Expr::int(0), var, depth + 1)?;
    build_cells_from_crits(raw_input, op, left, right, var, collect_endpoints(&sub))
}

fn extract_same_var_base_pow(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Expr, Expr)> {
    if let Some((b1, e1)) = unwrap_var_pow(left, var) {
        if *right == Expr::int(1) {
            return Some((b1, e1, Expr::int(0)));
        }
        if let Some((b2, e2)) = unwrap_var_pow(right, var)
            && expr_same(&b1, &b2, var)
        {
            return Some((b1, e1, e2));
        }
    }
    if *left == Expr::int(1)
        && let Some((b2, e2)) = unwrap_var_pow(right, var)
    {
        return Some((b2, Expr::int(0), e2));
    }
    None
}

fn unwrap_var_pow(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Pow(b, e) if b.free_symbols().contains(var) => {
            if let Expr::Func(FuncKind::Sqrt, a) = b.as_ref()
                && a.len() == 1
                && a[0].free_symbols().contains(var)
            {
                let half = Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?;
                return Some((
                    a[0].clone(),
                    Expr::mul(vec![rat_expr(&half), e.as_ref().clone()]),
                ));
            }
            Some((b.as_ref().clone(), e.as_ref().clone()))
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let (b, e) = unwrap_var_pow(&a[0], var).unwrap_or_else(|| (a[0].clone(), Expr::int(1)));
            let half = Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?;
            b.free_symbols()
                .contains(var)
                .then(|| (b, Expr::mul(vec![rat_expr(&half), e])))
        }
        _ => None,
    }
}

fn try_two_term_exp(
    raw_input: &Expr,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let (lhs_e, rhs_e) =
        regroup_two_base_sides(left, right, var).unwrap_or_else(|| (left.clone(), right.clone()));
    let (c1, b1, e1) = extract_exp_side(&lhs_e, var)?;
    let (c2, b2, e2) = extract_exp_side(&rhs_e, var)?;
    if b1.is_none() && b2.is_none() {
        return None;
    }
    let (v1, v2) = (eval_const_f64(&c1)?, eval_const_f64(&c2)?);
    if v1 <= 0.0 || v2 <= 0.0 {
        return build_cells_from_crits(raw_input, op, left, right, var, Vec::new());
    }
    let ratio = canon(&Expr::mul(vec![c2, Expr::pow(c1, Expr::int(-1))])).ok()?;
    if let Some(set) = solve_same_base_pair(
        raw_input, op, left, right, &b1, &e1, &b2, &e2, &ratio, var, depth,
    ) {
        return Some(set);
    }
    let (Some(base1), Some(base2)) = (b1, b2) else {
        return None;
    };
    let (a1, d1) = linear_coeffs(&e1, var)?;
    let (a2, d2) = linear_coeffs(&e2, var)?;
    let log_rhs = Expr::add(vec![
        Expr::ln(ratio),
        Expr::mul(vec![rat_expr(&d2), Expr::ln(base2.clone())]),
        neg_expr(Expr::mul(vec![rat_expr(&d1), Expr::ln(base1.clone())])),
    ]);
    let slope = Expr::add(vec![
        Expr::mul(vec![rat_expr(&a1), Expr::ln(base1)]),
        neg_expr(Expr::mul(vec![rat_expr(&a2), Expr::ln(base2)])),
    ]);
    let crits = if eval_const_f64(&slope)?.abs() <= 1e-12 {
        Vec::new()
    } else {
        let root_e = canon(&Expr::mul(vec![log_rhs, Expr::pow(slope, Expr::int(-1))])).ok()?;
        vec![crit_from_expr(root_e)?]
    };
    build_cells_from_crits(raw_input, op, left, right, var, crits)
}

#[allow(clippy::too_many_arguments)]
fn solve_same_base_pair(
    raw_input: &Expr,
    op: RelOp,
    orig_l: &Expr,
    orig_r: &Expr,
    b1: &Option<Expr>,
    e1: &Expr,
    b2: &Option<Expr>,
    e2: &Expr,
    ratio: &Expr,
    var: &SymbolId,
    depth: usize,
) -> Option<RawSet> {
    let base = b1.clone().or_else(|| b2.clone())?;
    let bv = eval_const_f64(&base)?;
    if bv <= 0.0 || (bv - 1.0).abs() <= 1e-12 {
        return None;
    }
    let rhs_exp = if let Some(b2_e) = b2 {
        let k = exact_const_log_ratio(b2_e, &base)?;
        if k.is_one() {
            e2.clone()
        } else {
            Expr::mul(vec![rat_expr(&k), e2.clone()])
        }
    } else {
        Expr::int(0)
    };
    let lhs_exp = if b1.is_some() {
        e1.clone()
    } else {
        Expr::int(0)
    };
    let shift = if *ratio == Expr::int(1) {
        Expr::int(0)
    } else if let Some(r) = exact_const_log_ratio(ratio, &base) {
        rat_expr(&r)
    } else {
        Expr::log(ratio.clone(), base.clone())
    };
    let eff_op = if bv > 1.0 { op } else { flip_op(op) };
    let rhs_total = presimplify(&Expr::add(vec![rhs_exp, shift]), var);
    let lhs_total = presimplify(&lhs_exp, var);
    let (sub, _, _) = solve_sub(raw_input, eff_op, &lhs_total, &rhs_total, var, depth + 1)?;
    build_cells_from_crits(raw_input, op, orig_l, orig_r, var, collect_endpoints(&sub))
}

fn extract_exp_side(expr: &Expr, var: &SymbolId) -> Option<(Expr, Option<Expr>, Expr)> {
    if !expr.free_symbols().contains(var) {
        return Some((expr.clone(), None, Expr::int(0)));
    }
    if let Some(m) = extract_exp_monomial(expr, var) {
        return Some(m);
    }
    let mut terms = Vec::new();
    flatten_add(expr, &mut terms);
    if terms.len() < 2 {
        return None;
    }
    let (mut base, mut anchor, mut coef_terms) = (None::<Expr>, None::<Expr>, Vec::new());
    for t in terms {
        let (c, b_opt, e) = extract_exp_monomial(t, var)?;
        let b = b_opt?;
        let e_norm = match &base {
            None => {
                base = Some(b);
                e
            }
            Some(pb) => {
                let k = exact_const_log_ratio(&b, pb)?;
                Expr::mul(vec![rat_expr(&k), e])
            }
        };
        match &anchor {
            None => {
                anchor = Some(e_norm);
                coef_terms.push(c);
            }
            Some(anc) => {
                let shift = presimplify(&diff_expr(&e_norm, anc), var);
                if shift.free_symbols().contains(var) {
                    return None;
                }
                coef_terms.push(Expr::mul(vec![c, Expr::pow(base.as_ref()?.clone(), shift)]));
            }
        }
    }
    Some((canon(&sum_expr(coef_terms)).ok()?, base, anchor?))
}

pub(super) fn extract_exp_monomial(
    expr: &Expr,
    var: &SymbolId,
) -> Option<(Expr, Option<Expr>, Expr)> {
    if !expr.free_symbols().contains(var) {
        return Some((expr.clone(), None, Expr::int(0)));
    }
    let mut fs = Vec::new();
    flatten_mul(expr, &mut fs);
    let (mut consts, mut base, mut exps) = (Vec::new(), None::<Expr>, Vec::new());
    for f in fs {
        if !f.free_symbols().contains(var) {
            consts.push(f.clone());
            continue;
        }
        let (b, e) = extract_const_base_pow(f, var)?;
        let (pb, mult) = canonical_exp_base(&b)?;
        let scaled_e = if mult.is_one() {
            e
        } else {
            Expr::mul(vec![rat_expr(&mult), e])
        };
        match &base {
            None => {
                base = Some(pb);
                exps.push(scaled_e);
            }
            Some(prev) => {
                let k = exact_const_log_ratio(&pb, prev)?;
                exps.push(if k.is_one() {
                    scaled_e
                } else {
                    Expr::mul(vec![rat_expr(&k), scaled_e])
                });
            }
        }
    }
    Some((
        canon(&mul_expr(consts)).ok()?,
        base,
        presimplify(&sum_expr(exps), var),
    ))
}

pub(super) fn extract_const_base_pow(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    match expr {
        Expr::Pow(b, e) if !b.free_symbols().contains(var) && e.free_symbols().contains(var) => {
            Some((b.as_ref().clone(), e.as_ref().clone()))
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 => {
            let (b, e) = extract_const_base_pow(&a[0], var)?;
            let half = Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?;
            Some((b, Expr::mul(vec![rat_expr(&half), e])))
        }
        Expr::Pow(inner, out_e) if !out_e.free_symbols().contains(var) => {
            let (b, e) = extract_const_base_pow(inner, var)?;
            Some((b, Expr::mul(vec![out_e.as_ref().clone(), e])))
        }
        _ => None,
    }
}

pub(super) fn canonical_exp_base(base: &Expr) -> Option<(Expr, Rat)> {
    if let Expr::Func(FuncKind::Sqrt, a) = base
        && a.len() == 1
    {
        let (pb, m) = canonical_exp_base(&a[0])?;
        return Some((pb, m.checked_div(&Rat::from_i64(2)).ok()?));
    }
    if let Expr::Func(FuncKind::Root, a) = base
        && a.len() == 2
        && let Some(n) = super::poly::int_from_expr(&a[0]).filter(|&v| v >= 2)
    {
        let (pb, m) = canonical_exp_base(&a[1])?;
        return Some((pb, m.checked_div(&Rat::from_i64(n)).ok()?));
    }
    if let Some(r) = as_rat(base)
        && let Some((prim, k)) = rational_primitive_base(&r)
    {
        return Some((rat_expr(&prim), k));
    }
    if let Ok(Some(s)) = QuadSurd::try_from_expr(base)
        && s.sign_real().ok() == Some(core::cmp::Ordering::Greater)
    {
        let one = QuadSurd::from_rat(&Rat::one());
        if s.cmp_real(&one).ok() == Some(core::cmp::Ordering::Less)
            && let Ok(inv) = one.checked_div(&s)
            && inv.a().is_integer()
            && inv.b().is_integer()
        {
            return Some((inv.to_expr(), Rat::from_i64(-1)));
        }
        return Some((s.to_expr(), Rat::one()));
    }
    let bv = eval_const_f64(base)?;
    (bv > 0.0 && (bv - 1.0).abs() > 1e-12).then(|| (base.clone(), Rat::one()))
}

fn linear_coeffs(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (n, d) = extract_rat_poly(expr, var)?;
    if d.degree() != Some(0) || n.degree().is_some_and(|deg| deg > 1) {
        return None;
    }
    let dc = d.coeff(0);
    Some((
        n.coeff(1).checked_div(&dc).ok()?,
        n.coeff(0).checked_div(&dc).ok()?,
    ))
}
