//! Part A tangent-line, parabola-intercept, and critical-value algebraic systems.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Expr, Interval, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::num::{clean_expr, rat_to_expr};
use super::parse::{VarDom, collect_math_symbols, has_deriv};
use super::pred::parse_rat_pred;
use super::roots::certified_roots;
use super::subst::{
    expand_derivs_and_eval, extract_fn_def, inline_fn_calls, solve_linear_var, substitute_expr,
};
use super::{finalize_expr_ans, finalize_param_set};

pub(super) fn try_solve_tangent(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(val) = try_parabola_tangent_secant_x(input, opt_target) {
        return Ok(finalize_expr_ans(input, val, Vec::new()));
    }
    if let Some((param, ivs)) = try_eval_where_deriv_gp(input, opt_target) {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    if let Some((param, ivs)) = try_rational_tangent_x0_gt(input, opt_target) {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    if let Some((param, ivs)) = try_parabola_tangent_root_range(input, opt_target) {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn eq_diff(expr: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    Some(Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]))
}

fn solve_param_preds(param: &SymbolId, preds: Vec<Pred1D>) -> Option<(SymbolId, Vec<Interval>)> {
    let ivs = solve_query_1d(
        &VarDom::all_reals(),
        &Query1D::ForAll {
            dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
            pred: Pred1D::And(preds),
        },
    )?;
    Some((param.clone(), ivs))
}

/// Solves `{T(x_1, x) = T(x_2, x), (f(x_1)-f(x_2))/(x_1-x_2) = s, x_1 != x_2}` for `x`.
fn try_parabola_tangent_secant_x(input: &Expr, opt_target: Option<&SymbolId>) -> Option<Expr> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 3 {
        return None;
    }
    let (x, x1, x2) = (
        opt_target.cloned().unwrap_or_else(|| SymbolId::new("x")),
        SymbolId::new("x_1"),
        SymbolId::new("x_2"),
    );
    if !has_neq_pair(items, &x1, &x2) {
        return None;
    }
    let diff_sym = MultiPoly::var(x1.clone())
        .checked_sub(&MultiPoly::var(x2.clone()))
        .ok()?;
    let (mut sum_val, mut x_from_sum) = (None, None);
    for it in items {
        let Some(d) = eq_diff(it) else { continue };
        let (num, _) = extract_multivar_rational(&d).ok()??;
        let red = num.exact_div_by(&diff_sym).ok()??;
        classify_secant_reduced(&red, &x, &x1, &x2, &mut sum_val, &mut x_from_sum)?;
    }
    let s = sum_val?;
    let (cx, cs, c0) = x_from_sum?;
    let val = cs
        .checked_mul(&s)
        .ok()?
        .checked_add(&c0)
        .ok()?
        .neg_val()
        .checked_div(&cx)
        .ok()?;
    Some(clean_expr(rat_to_expr(&val)))
}

fn has_neq_pair(items: &[Expr], a: &SymbolId, b: &SymbolId) -> bool {
    items.iter().any(|e| match e {
        Expr::Rel(RelOp::Neq, l, r) => {
            (l.as_ref() == &Expr::Symbol(a.clone()) && r.as_ref() == &Expr::Symbol(b.clone()))
                || (l.as_ref() == &Expr::Symbol(b.clone())
                    && r.as_ref() == &Expr::Symbol(a.clone()))
        }
        _ => false,
    })
}

fn classify_secant_reduced(
    red: &MultiPoly,
    x: &SymbolId,
    x1: &SymbolId,
    x2: &SymbolId,
    sum_val: &mut Option<Rat>,
    x_from_sum: &mut Option<(Rat, Rat, Rat)>,
) -> Option<()> {
    let c1 = red.coeffs_in(x1).get(&1)?.as_constant()?.clone();
    let c2 = red.coeffs_in(x2).get(&1)?.as_constant()?.clone();
    let c0 = red
        .terms()
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(Rat::zero);
    if red.degree_in(x) == 0
        && red.degree_in(x1) == 1
        && red.degree_in(x2) == 1
        && c1 == c2
        && !c1.is_zero()
    {
        *sum_val = Some(c0.neg_val().checked_div(&c1).ok()?);
    } else if red.degree_in(x) == 1 && c1 == c2 {
        let cx = red.coeffs_in(x).get(&1)?.as_constant()?.clone();
        if !cx.is_zero() {
            *x_from_sum = Some((cx, c1, c0));
        }
    }
    Some(())
}

/// Solves critical-value geometric-progression systems from cubic definitions.
fn try_eval_where_deriv_gp(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 5 {
        return None;
    }
    let (fname, fvar, fbody) = extract_fn_def(&items[0])?;
    let mut syms = BTreeSet::new();
    collect_math_symbols(&fbody, &mut syms);
    syms.remove(&fvar);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if opt_target.is_some_and(|t| t != &param) {
        return None;
    }
    let (d1, _) = super::super::deriv_rules::differentiate(&fbody, &fvar).ok()?;
    let crit = certified_roots(&UniPoly::from_expr(&d1, &fvar).ok()??)?;
    if crit.len() != 2 {
        return None;
    }
    let gp_diff = eq_diff(&inline_fn_calls(&items[4], &fname, &fvar, &fbody))?;
    let sub = substitute_expr(
        &substitute_expr(&gp_diff, &SymbolId::new("x_1"), &crit[0].to_expr()),
        &SymbolId::new("x_2"),
        &crit[1].to_expr(),
    );
    let roots = certified_roots(&UniPoly::from_expr(&sub, &param).ok()??)?;
    let ivs = roots
        .into_iter()
        .map(|rt| Interval::point(clean_expr(rt.to_expr())))
        .collect();
    Some((param, ivs))
}

/// Solves rational-curve tangent-intersection inequality systems (`x_0 > c`).
fn try_rational_tangent_x0_gt(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 5 || !has_deriv(input) {
        return None;
    }
    let Expr::System(eqs) = expand_derivs_and_eval(input)? else {
        return None;
    };
    let (y_s, x0_s, r_s) = (SymbolId::new("y"), SymbolId::new("x_0"), SymbolId::new("r"));
    let param = single_param_excluding(&eqs, &[&y_s, &x0_s, &r_s], opt_target)?;
    let (r_num, _) = extract_multivar_rational(&eq_diff(&eqs[2])?).ok()??;
    let (r_expr, r_den) = solve_linear_var(&r_num, &r_s)?;
    let (y1r, y2r) = (eq_rhs_for(&eqs[0], &y_s)?, eq_rhs_for(&eqs[1], &y_s)?);
    let y_diff = substitute_expr(
        &Expr::add(vec![y1r, Expr::mul(vec![Expr::int(-1), y2r])]),
        &r_s,
        &r_expr,
    );
    let (x0_num, _) = extract_multivar_rational(&y_diff).ok()??;
    let (x0_expr, _) = solve_linear_var(&x0_num, &x0_s)?;
    let (Expr::Rel(op3, l3, r3), Expr::Rel(op4, l4, r4)) = (
        substitute_expr(&eqs[3], &r_s, &r_expr),
        substitute_expr(&eqs[4], &x0_s, &x0_expr),
    ) else {
        return None;
    };
    let dx = SymbolId::new("__dx");
    solve_param_preds(
        &param,
        vec![
            parse_rat_pred(op3, &l3, &r3, &dx, &param)?,
            parse_rat_pred(op4, &l4, &r4, &dx, &param)?,
            parse_rat_pred(RelOp::Neq, &r_den.to_expr(), &Expr::int(0), &dx, &param)?,
        ],
    )
}

fn single_param_excluding(
    eqs: &[Expr],
    excl: &[&SymbolId],
    opt_target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(&Expr::system(eqs.to_vec()), &mut syms);
    for s in excl {
        syms.remove(*s);
    }
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    opt_target.is_none_or(|t| t == &p).then_some(p)
}

fn eq_rhs_for(expr: &Expr, lhs_sym: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    (l.as_ref() == &Expr::Symbol(lhs_sym.clone())).then(|| r.as_ref().clone())
}

/// Solves parabola tangent-intercept root-range systems.
fn try_parabola_tangent_root_range(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 6 || !has_deriv(input) {
        return None;
    }
    let Expr::System(eqs) = expand_derivs_and_eval(input)? else {
        return None;
    };
    let (m_s, n_s, q_s, x2_s) = (
        SymbolId::new("m"),
        SymbolId::new("n"),
        SymbolId::new("q"),
        SymbolId::new("x_2"),
    );
    let a_s = single_param_excluding(&eqs, &[&m_s, &n_s, &q_s, &x2_s], opt_target)?;
    let (n_expr, q_expr, m_expr, m_den) = elim_parabola_coeffs(&eqs, &m_s, &n_s, &q_s)?;
    let sub_all = |e: &Expr| {
        substitute_expr(
            &substitute_expr(&substitute_expr(e, &n_s, &n_expr), &q_s, &q_expr),
            &m_s,
            &m_expr,
        )
    };
    let (num3, _) = extract_multivar_rational(&sub_all(&eq_diff(&eqs[3])?)).ok()??;
    let x2_minus_a = MultiPoly::var(x2_s.clone())
        .checked_sub(&MultiPoly::var(a_s.clone()))
        .ok()?;
    let (x2_expr, _) = solve_linear_var(&num3.exact_div_by(&x2_minus_a).ok()??, &x2_s)?;
    let Expr::Rel(cop, cl, cr) = substitute_expr(&eqs[4], &x2_s, &x2_expr) else {
        return None;
    };
    let dx = SymbolId::new("__dx");
    solve_param_preds(
        &a_s,
        vec![
            parse_rat_pred(cop, &cl, &cr, &dx, &a_s)?,
            parse_rat_pred(RelOp::Neq, &m_expr, &Expr::int(0), &dx, &a_s)?,
            parse_rat_pred(RelOp::Neq, &m_den.to_expr(), &Expr::int(0), &dx, &a_s)?,
        ],
    )
}

fn elim_parabola_coeffs(
    eqs: &[Expr],
    m_s: &SymbolId,
    n_s: &SymbolId,
    q_s: &SymbolId,
) -> Option<(Expr, Expr, Expr, MultiPoly)> {
    let e0 = MultiPoly::from_expr(&eq_diff(&eqs[0])?).ok()??;
    let e1 = MultiPoly::from_expr(&eq_diff(&eqs[1])?).ok()??;
    if e1.degree_in(q_s) != 0 {
        return None;
    }
    let (n_expr, _) = solve_linear_var(&e1, n_s)?;
    let e0_sub = MultiPoly::from_expr(&substitute_expr(&e0.to_expr(), n_s, &n_expr)).ok()??;
    let (q_expr, _) = solve_linear_var(&e0_sub, q_s)?;
    let eq2_sub = substitute_expr(
        &substitute_expr(&eq_diff(&eqs[2])?, n_s, &n_expr),
        q_s,
        &q_expr,
    );
    let (num2, _) = extract_multivar_rational(&eq2_sub).ok()??;
    let (m_expr, m_den) = solve_linear_var(&num2, m_s)?;
    Some((n_expr, q_expr, m_expr, m_den))
}
