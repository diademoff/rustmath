//! Part C1 core: Quantified 2x2 linear elimination and conic unique-point Sylvester solver.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, Interval, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::finalize_param_set;
use super::iff2d::eq_multipoly;
use super::num::{BiPoly, const_rat, flip_op};
use super::parse::{VarDom, collect_math_symbols, func_call_args, parse_binder, parse_tuple_vars};
use super::pred::{parse_rat_pred, unwrap_param_wrapper};
use super::roots::certified_roots;
use super::subst::{solve_linear_var, substitute_expr};

pub(super) fn try_solve(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some((param, ivs)) = try_solve_sys2d(input, opt_target)
        .or_else(|| super::sys2d_ext::try_solve_ext(input, opt_target))
    {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn try_solve_sys2d(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (wrapped, core) = unwrap_param_wrapper(input);
    let (explicit_p, param_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VarDom::all_reals()),
    };
    try_quant_2x2_lin_elim(core, explicit_p.as_ref(), opt_target)
        .or_else(|| try_conic_unique_point(core, explicit_p.as_ref(), opt_target))
        .or_else(|| {
            super::sys2d_elim::try_2d_elim_card_or_exists(
                core,
                &param_dom,
                explicit_p.as_ref(),
                opt_target,
            )
        })
}

/// Solves `forall b, exists (x, y[, z]), {A1(b)*x + B1(b)*y = C1(a,b,z), A2(b)*x + B2(b)*y = C2(a,b,z)}`.
fn try_quant_2x2_lin_elim(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [fb, inner] = func_call_args(expr, "forall_rel", 2)? else {
        return None;
    };
    let (b_sym, _) = parse_binder(fb, None)?;
    let [eb, sys_expr] = func_call_args(inner, "exists_rel", 2)? else {
        return None;
    };
    let tuple = extract_tuple_from_binder(eb)?;
    let Expr::System(eqs) = sys_expr else {
        return None;
    };
    if eqs.len() != 2 || !(2..=3).contains(&tuple.len()) {
        return None;
    }
    let (p1, p2) = (eq_multipoly(&eqs[0])?, eq_multipoly(&eqs[1])?);
    let (x_sym, y_sym, z_opt) = partition_linear_pair(&tuple, &p1, &p2)?;
    let param = find_single_param(sys_expr, &tuple, &b_sym, explicit_p, opt_target)?;
    let (m, rhs) = extract_lin_in_b(&p1, &p2, &x_sym, &y_sym, &b_sym)?;
    let det = m[0][0]
        .checked_mul(&m[1][1])
        .ok()?
        .checked_sub(&m[0][1].checked_mul(&m[1][0]).ok()?)
        .ok()?;
    let queries = build_quant_compat_queries(&m, &rhs, &det, &b_sym, z_opt.as_ref(), &param)?;
    let ivs = if queries.is_empty() {
        vec![Interval::all_reals()]
    } else {
        solve_query_1d(&VarDom::all_reals(), &Query1D::And(queries))?
    };
    Some((param, ivs))
}

fn build_quant_compat_queries(
    m: &[[UniPoly; 2]; 2],
    rhs: &[MultiPoly; 2],
    det: &UniPoly,
    b_sym: &SymbolId,
    z_opt: Option<&SymbolId>,
    param: &SymbolId,
) -> Option<Vec<Query1D>> {
    let mut queries = Vec::new();
    for br in certified_roots(det)? {
        if !br.b().is_zero() {
            return None;
        }
        let compat = build_compat_expr(m, rhs, b_sym, br.a())?;
        if let Some(z_sym) = z_opt {
            let pred = parse_rat_pred(RelOp::Eq, &compat, &Expr::int(0), z_sym, param)?;
            queries.push(Query1D::Exists {
                dom: VarDom::all_reals(),
                pred,
            });
        } else {
            let pred = parse_rat_pred(
                RelOp::Eq,
                &compat,
                &Expr::int(0),
                &SymbolId::new("__dz"),
                param,
            )?;
            queries.push(Query1D::ForAll {
                dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
                pred,
            });
        }
    }
    Some(queries)
}

pub(super) fn extract_tuple_from_binder(expr: &Expr) -> Option<Vec<SymbolId>> {
    if let Some(vs) = parse_tuple_vars(expr) {
        return Some(vs);
    }
    let [tup, _] = func_call_args(expr, "set_in", 2)? else {
        return None;
    };
    parse_tuple_vars(tup)
}

fn partition_linear_pair(
    vars: &[SymbolId],
    p1: &MultiPoly,
    p2: &MultiPoly,
) -> Option<(SymbolId, SymbolId, Option<SymbolId>)> {
    let is_lin = |v: &SymbolId| {
        p1.degree_in(v) <= 1
            && p2.degree_in(v) <= 1
            && !has_cross(p1, v, vars)
            && !has_cross(p2, v, vars)
    };
    let (mut lin, mut nonlin) = (Vec::new(), Vec::new());
    for v in vars {
        if is_lin(v) {
            lin.push(v.clone());
        } else {
            nonlin.push(v.clone());
        }
    }
    if vars.len() == 2 && lin.len() == 2 {
        return Some((lin.remove(0), lin.remove(0), None));
    }
    if vars.len() == 3 && lin.len() >= 2 {
        let z = if nonlin.len() == 1 {
            nonlin.remove(0)
        } else {
            lin.pop()?
        };
        return Some((lin.remove(0), lin.remove(0), Some(z)));
    }
    None
}

fn has_cross(p: &MultiPoly, v: &SymbolId, vars: &[SymbolId]) -> bool {
    p.terms().keys().any(|m| {
        m.get(v).copied().unwrap_or(0) > 0
            && vars
                .iter()
                .any(|o| o != v && m.get(o).copied().unwrap_or(0) > 0)
    })
}

pub(super) fn find_single_param(
    expr: &Expr,
    tuple: &[SymbolId],
    extra: &SymbolId,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    for v in tuple {
        syms.remove(v);
    }
    syms.remove(extra);
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    (explicit_p.is_none_or(|e| e == &p) && opt_target.is_none_or(|t| t == &p)).then_some(p)
}

fn extract_lin_in_b(
    p1: &MultiPoly,
    p2: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
    b: &SymbolId,
) -> Option<([[UniPoly; 2]; 2], [MultiPoly; 2])> {
    let (mut rows, mut rhs) = (Vec::with_capacity(2), Vec::with_capacity(2));
    for p in [p1, p2] {
        let cx = p
            .coeffs_in(x)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let cy = p
            .coeffs_in(y)
            .get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        let rem = p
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
        rows.push([
            UniPoly::from_expr(&cx.to_expr(), b).ok()??,
            UniPoly::from_expr(&cy.to_expr(), b).ok()??,
        ]);
        rhs.push(rem);
    }
    Some((
        [rows.remove(0), rows.remove(0)],
        [rhs.remove(0), rhs.remove(0)],
    ))
}

fn build_compat_expr(
    m: &[[UniPoly; 2]; 2],
    rhs: &[MultiPoly; 2],
    b: &SymbolId,
    b_val: &Rat,
) -> Option<Expr> {
    let (a00, a01) = (m[0][0].eval_rat(b_val).ok()?, m[0][1].eval_rat(b_val).ok()?);
    let (a10, a11) = (m[1][0].eval_rat(b_val).ok()?, m[1][1].eval_rat(b_val).ok()?);
    let r0 = rhs[0]
        .substitute_var(b, &MultiPoly::constant(b_val.clone()))
        .ok()?;
    let r1 = rhs[1]
        .substitute_var(b, &MultiPoly::constant(b_val.clone()))
        .ok()?;
    let compat = if !a00.is_zero() {
        r1.checked_scale(&a00)
            .ok()?
            .checked_sub(&r0.checked_scale(&a10).ok()?)
            .ok()?
    } else if !a01.is_zero() {
        r1.checked_scale(&a01)
            .ok()?
            .checked_sub(&r0.checked_scale(&a11).ok()?)
            .ok()?
    } else {
        r0
    };
    Some(compat.to_expr())
}

/// Solves 2D/3D conic unique-point queries via Sylvester criterion: `det_2x2(a) > 0 && det_3x3(a) = 0`.
fn try_conic_unique_point(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [binder, body] = func_call_args(expr, "exists_uniq_rel", 2)? else {
        return None;
    };
    let (x, y, poly) = extract_2d_conic_poly(&extract_tuple_from_binder(binder)?, body)?;
    let param = find_single_param(
        &poly.to_expr(),
        &[x.clone(), y.clone()],
        &SymbolId::new("__n"),
        explicit_p,
        opt_target,
    )?;
    let (det2, det3) = super::sys2d_ext::conic_dets_in_param(&poly, &x, &y, &param)?;
    let q = Query1D::ForAll {
        dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred: Pred1D::And(vec![
            Pred1D::RatRel {
                op: RelOp::Gt,
                num: BiPoly::from_coeffs(vec![det2]),
                den: BiPoly::one(),
            },
            Pred1D::RatRel {
                op: RelOp::Eq,
                num: BiPoly::from_coeffs(vec![det3]),
                den: BiPoly::one(),
            },
        ]),
    };
    Some((param, solve_query_1d(&VarDom::all_reals(), &q)?))
}

fn extract_2d_conic_poly(
    tuple: &[SymbolId],
    body: &Expr,
) -> Option<(SymbolId, SymbolId, MultiPoly)> {
    match (tuple, body) {
        ([x, y], rel @ Expr::Rel(RelOp::Eq, _, _)) => {
            Some((x.clone(), y.clone(), eq_multipoly(rel)?))
        }
        ([x, y, z], Expr::System(eqs)) if eqs.len() == 2 => {
            let (p0, p1) = (eq_multipoly(&eqs[0])?, eq_multipoly(&eqs[1])?);
            let (elim_p, sub_eq) =
                if p1.degree_in(z) == 1 && p1.coeffs_in(z).get(&1)?.as_constant().is_some() {
                    (p0, p1)
                } else if p0.degree_in(z) == 1 && p0.coeffs_in(z).get(&1)?.as_constant().is_some() {
                    (p1, p0)
                } else {
                    return None;
                };
            let (z_expr, _) = solve_linear_var(&sub_eq, z)?;
            let (num, _) =
                extract_multivar_rational(&substitute_expr(&elim_p.to_expr(), z, &z_expr))
                    .ok()??;
            Some((x.clone(), y.clone(), num))
        }
        _ => None,
    }
}

pub(super) fn parse_2d_card_or_exists(
    expr: &Expr,
) -> Option<(Vec<SymbolId>, &Expr, RelOp, usize, bool)> {
    if let Some([binder, body]) = func_call_args(expr, "exists_rel", 2) {
        return Some((extract_tuple_from_binder(binder)?, body, RelOp::Ge, 1, true));
    }
    if let Some([binder, body]) = func_call_args(expr, "exists_uniq_rel", 2) {
        return Some((
            extract_tuple_from_binder(binder)?,
            body,
            RelOp::Eq,
            1,
            false,
        ));
    }
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (sb, eff_op, k) = match (func_call_args(l, "card_set", 1), const_rat(r)) {
        (Some([sb]), Some(v)) if v.is_integer() => {
            (sb, *op, usize::try_from(v.numer().to_i64()?).ok()?)
        }
        _ => match (const_rat(l), func_call_args(r, "card_set", 1)) {
            (Some(v), Some([sb])) if v.is_integer() => {
                (sb, flip_op(*op), usize::try_from(v.numer().to_i64()?).ok()?)
            }
            _ => return None,
        },
    };
    let [binder, body] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    Some((extract_tuple_from_binder(binder)?, body, eff_op, k, false))
}
