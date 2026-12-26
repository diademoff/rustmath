//! Part C2 extended: Vieta root-expression optimization, `max2`/`min2`
//! parametric equations, and `x_0 in opt_argmin` parameter queries.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, Interval, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::cad::{Query1D, solve_query_1d};
use super::deriv::pick_param;
use super::iff2d::eq_multipoly;
use super::num::{RadNum, clean_expr, const_rat, flip_op};
use super::opt::compact_const_endpoints;
use super::parse::{VarDom, collect_math_symbols, func_call_args, parse_binder};
use super::pred::{parse_rat_pred, unwrap_param_wrapper};
use super::roots::{certified_roots, rational_rel_set};
use super::setop::RBound;
use super::subst::{expr_minmax_pair, substitute_expr};
use super::{finalize_expr_ans, finalize_param_set};

pub(super) fn try_solve_ext(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(val) = try_vieta_opt(input) {
        return Ok(finalize_expr_ans(input, val, Vec::new()));
    }
    if let Some((param, ivs)) =
        try_max2_min2_eq(input, opt_target).or_else(|| try_argmin_membership(input, opt_target))
    {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn try_vieta_opt(input: &Expr) -> Option<Expr> {
    if let Some([opt_e, sys_e]) = func_call_args(input, "eval_where", 2) {
        return try_vieta_sum_sq_opt(opt_e, sys_e);
    }
    let Expr::System(items) = input else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = &items[0] else {
        return None;
    };
    let [Expr::Symbol(x1), Expr::Symbol(x2)] = func_call_args(l, "set_list", 2)? else {
        return None;
    };
    let [xb, eq_expr] = func_call_args(r, "set_builder", 2)? else {
        return None;
    };
    let (x, _) = parse_binder(xb, None)?;
    let (is_min, is_arg, a_sym, obj) = parse_opt_call(&items[1])?;
    let mp = eq_multipoly(eq_expr)?;
    let cs = mp.coeffs_in(&x);
    if mp.degree_in(&x) != 2 || cs.get(&2)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let b_u = UniPoly::from_expr(
        &cs.get(&1)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .to_expr(),
        &a_sym,
    )
    .ok()??;
    let c_u = UniPoly::from_expr(
        &cs.get(&0)
            .cloned()
            .unwrap_or_else(MultiPoly::zero)
            .to_expr(),
        &a_sym,
    )
    .ok()??;
    let disc = b_u
        .checked_mul(&b_u)
        .ok()?
        .checked_sub(&c_u.checked_scale(&Rat::from_i64(4)).ok()?)
        .ok()?;
    let obj_u = sym_vieta_obj_poly(obj, x1, x2, &b_u.checked_neg().ok()?, &c_u)?;
    optimize_poly_on_ge0(&obj_u, &disc, is_min, is_arg)
}

fn try_vieta_sum_sq_opt(opt_e: &Expr, sys_e: &Expr) -> Option<Expr> {
    let (is_min, is_arg, a_sym, obj) = parse_opt_call(opt_e)?;
    let Expr::System(eqs) = sys_e else {
        return None;
    };
    if eqs.len() != 2 {
        return None;
    }
    let (x, y) = (SymbolId::new("x"), SymbolId::new("y"));
    let s_poly = extract_sum_rhs(&eq_multipoly(&eqs[0])?, &x, &y, &a_sym)?;
    let q_poly = extract_sum_sq_rhs(&eq_multipoly(&eqs[1])?, &x, &y, &a_sym)?;
    let s2 = s_poly.checked_mul(&s_poly).ok()?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let p_poly = s2.checked_sub(&q_poly).ok()?.checked_scale(&half).ok()?;
    let disc = q_poly
        .checked_scale(&Rat::from_i64(2))
        .ok()?
        .checked_sub(&s2)
        .ok()?;
    let obj_u = sym_vieta_obj_poly(obj, &x, &y, &s_poly, &p_poly)?;
    optimize_poly_on_ge0(&obj_u, &disc, is_min, is_arg)
}

fn parse_opt_call(expr: &Expr) -> Option<(bool, bool, SymbolId, &Expr)> {
    for (tag, is_min, is_arg) in [
        ("opt_min", true, false),
        ("opt_max", false, false),
        ("opt_argmin", true, true),
        ("opt_argmax", false, true),
    ] {
        if let Some([b, obj]) = func_call_args(expr, tag, 2) {
            return Some((is_min, is_arg, parse_binder(b, None)?.0, obj));
        }
    }
    None
}

fn extract_sum_rhs(mp: &MultiPoly, x: &SymbolId, y: &SymbolId, a: &SymbolId) -> Option<UniPoly> {
    let rem = mp
        .checked_sub(
            &MultiPoly::var(x.clone())
                .checked_add(&MultiPoly::var(y.clone()))
                .ok()?,
        )
        .ok()?;
    (rem.degree_in(x) == 0 && rem.degree_in(y) == 0)
        .then(|| {
            UniPoly::from_expr(&rem.checked_neg().ok()?.to_expr(), a)
                .ok()
                .flatten()
        })
        .flatten()
}

fn extract_sum_sq_rhs(mp: &MultiPoly, x: &SymbolId, y: &SymbolId, a: &SymbolId) -> Option<UniPoly> {
    let x2_y2 = MultiPoly::var(x.clone())
        .checked_pow(2)
        .ok()?
        .checked_add(&MultiPoly::var(y.clone()).checked_pow(2).ok()?)
        .ok()?;
    let rem = mp.checked_sub(&x2_y2).ok()?;
    (rem.degree_in(x) == 0 && rem.degree_in(y) == 0)
        .then(|| {
            UniPoly::from_expr(&rem.checked_neg().ok()?.to_expr(), a)
                .ok()
                .flatten()
        })
        .flatten()
}

fn sym_vieta_obj_poly(
    obj: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    s: &UniPoly,
    p: &UniPoly,
) -> Option<UniPoly> {
    let mp = MultiPoly::from_expr(obj).ok()??;
    if mp
        == MultiPoly::var(x.clone())
            .checked_mul(&MultiPoly::var(y.clone()))
            .ok()?
    {
        return Some(p.clone());
    }
    if mp
        == MultiPoly::var(x.clone())
            .checked_add(&MultiPoly::var(y.clone()))
            .ok()?
    {
        return Some(s.clone());
    }
    let x2_y2 = MultiPoly::var(x.clone())
        .checked_pow(2)
        .ok()?
        .checked_add(&MultiPoly::var(y.clone()).checked_pow(2).ok()?)
        .ok()?;
    (mp == x2_y2)
        .then(|| {
            s.checked_mul(s)
                .ok()?
                .checked_sub(&p.checked_scale(&Rat::from_i64(2)).ok()?)
                .ok()
        })
        .flatten()
}

fn optimize_poly_on_ge0(
    obj: &UniPoly,
    dom_ge0: &UniPoly,
    is_min: bool,
    is_arg: bool,
) -> Option<Expr> {
    let d_surd: Vec<_> = dom_ge0.coeffs().iter().map(QuadSurd::from_rat).collect();
    let dom_set = rational_rel_set(&d_surd, &[QuadSurd::from_rat(&Rat::one())], RelOp::Ge)?;
    if dom_set.is_empty() || !poly_bounded_on_set(obj, &dom_set, is_min) {
        return None;
    }
    let mut cands = certified_roots(dom_ge0)?;
    cands.extend(certified_roots(&obj.derivative().ok()?)?);
    let (pt, val) = pick_best_on_set(obj, &dom_set, &cands, is_min)?;
    Some(clean_expr(if is_arg {
        pt.to_expr()
    } else {
        val.to_expr()
    }))
}

fn poly_bounded_on_set(obj: &UniPoly, dom_set: &super::setop::RealSet, is_min: bool) -> bool {
    let unbounded = dom_set
        .ivs
        .iter()
        .any(|iv| matches!(iv.lo, RBound::NegInf) || matches!(iv.hi, RBound::PosInf));
    if !unbounded {
        return true;
    }
    let Some(lead) = obj.leading_coeff() else {
        return false;
    };
    obj.degree() == Some(2) && ((is_min && lead.is_positive()) || (!is_min && lead.is_negative()))
}

fn pick_best_on_set(
    obj: &UniPoly,
    dom_set: &super::setop::RealSet,
    cands: &[QuadSurd],
    is_min: bool,
) -> Option<(QuadSurd, QuadSurd)> {
    let mut best: Option<(QuadSurd, QuadSurd)> = None;
    for pt in cands {
        if !dom_set.contains(&RadNum::from_surd(pt.clone()))? {
            continue;
        }
        let val = obj.eval_surd(pt).ok()?;
        let better = match &best {
            None => true,
            Some((_, bv)) => {
                let ord = val.cmp_real(bv).ok()?;
                if is_min {
                    ord == core::cmp::Ordering::Less
                } else {
                    ord == core::cmp::Ordering::Greater
                }
            }
        };
        if better {
            best = Some((pt.clone(), val));
        }
    }
    best
}

fn try_max2_min2_eq(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::Rel(op, l, r) = input else {
        return None;
    };
    if !has_minmax2(input) {
        return None;
    }
    let mut syms = BTreeSet::new();
    collect_math_symbols(input, &mut syms);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if opt_target.is_some_and(|t| t != &param) {
        return None;
    }
    let pred = parse_rat_pred(
        *op,
        &rewrite_minmax2_to_abs(l),
        &rewrite_minmax2_to_abs(r),
        &SymbolId::new("__mm"),
        &param,
    )?;
    let q = Query1D::ForAll {
        dom: VarDom::const_iv(Some((Rat::zero(), true)), Some((Rat::zero(), true))),
        pred,
    };
    Some((param, solve_query_1d(&VarDom::all_reals(), &q)?))
}

fn has_minmax2(expr: &Expr) -> bool {
    func_call_args(expr, "max2", 2).is_some()
        || func_call_args(expr, "min2", 2).is_some()
        || expr.any_child(has_minmax2)
}

fn rewrite_minmax2_to_abs(expr: &Expr) -> Expr {
    if let Some([a, b]) = func_call_args(expr, "max2", 2) {
        return expr_minmax_pair(rewrite_minmax2_to_abs(a), rewrite_minmax2_to_abs(b), false);
    }
    if let Some([a, b]) = func_call_args(expr, "min2", 2) {
        return expr_minmax_pair(rewrite_minmax2_to_abs(a), rewrite_minmax2_to_abs(b), true);
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(rewrite_minmax2_to_abs).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(rewrite_minmax2_to_abs).collect()),
        Expr::Pow(a, b) => Expr::pow(rewrite_minmax2_to_abs(a), rewrite_minmax2_to_abs(b)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(rewrite_minmax2_to_abs).collect()),
        _ => expr.clone(),
    }
}

fn try_argmin_membership(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (wrapped, core) = unwrap_param_wrapper(input);
    let (explicit_p, param_dom) = match wrapped {
        Some((p, d)) => (Some(p), d),
        None => (None, VarDom::all_reals()),
    };
    let [x0_e, argmin_e] = func_call_args(core, "set_in", 2)? else {
        return None;
    };
    let (is_min, args) = match (
        func_call_args(argmin_e, "opt_argmin", 2),
        func_call_args(argmin_e, "opt_argmax", 2),
    ) {
        (Some(a), None) => (true, a),
        (None, Some(a)) => (false, a),
        _ => return None,
    };
    let [xb, body] = args else { return None };
    let (x, x_dom) = parse_binder(xb, explicit_p.as_ref())?;
    let param = pick_param(body, &x, explicit_p.as_ref(), opt_target)?;
    let diff = Expr::add(vec![
        body.clone(),
        Expr::mul(vec![Expr::int(-1), substitute_expr(body, &x, x0_e)]),
    ]);
    let op = if is_min { RelOp::Ge } else { RelOp::Le };
    let pred = argmin_diff_pred(&diff, op, x0_e, &x, &x_dom, &param)?;
    Some((
        param,
        solve_query_1d(&param_dom, &Query1D::ForAll { dom: x_dom, pred })?,
    ))
}

fn argmin_diff_pred(
    diff: &Expr,
    op: RelOp,
    x0_e: &Expr,
    x: &SymbolId,
    x_dom: &VarDom,
    param: &SymbolId,
) -> Option<super::cad::Pred1D> {
    let mp = MultiPoly::from_expr(diff).ok()??;
    if mp.degree_in(x) <= 2 {
        return parse_rat_pred(op, diff, &Expr::int(0), x, param);
    }
    if mp.degree_in(x) != 3 {
        return None;
    }
    let x0_r = const_rat(x0_e)?;
    let fac = MultiPoly::var(x.clone())
        .checked_sub(&MultiPoly::constant(x0_r.clone()))
        .ok()?;
    let quot = mp.exact_div_by(&fac).ok()??;
    let (lo, hi) = compact_const_endpoints(x_dom)?;
    let q_op = if x0_r == hi {
        flip_op(op)
    } else if x0_r == lo {
        op
    } else {
        return None;
    };
    parse_rat_pred(q_op, &quot.to_expr(), &Expr::int(0), x, param)
}
