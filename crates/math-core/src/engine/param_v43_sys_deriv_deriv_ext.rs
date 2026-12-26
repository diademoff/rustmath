//! Part A extended: homogeneous-scaled monotonicity, bare radical-coefficient
//! monotonicity, and named-extremum parameter queries.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Bound, Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::deriv::pick_param;
use super::num::{BiPoly, RadNum, clean_expr, const_rat};
use super::parse::{
    EndSpec, VarDom, collect_math_symbols, func_call_args, has_deriv, parse_binder, parse_var_dom,
};
use super::pred::{find_sqrt_arg, parse_rat_pred, replace_exact};
use super::roots::rational_rel_set;
use super::setop::{RBound, RealIv, RealSet};
use super::subst::{expand_derivs_and_eval, extract_fn_def, substitute_expr};

pub(super) fn try_solve_ext(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_homog_scaled_deriv(input, opt_target)
        .or_else(|| try_bare_monotone_deriv_rel(input, opt_target))
        .or_else(|| try_named_extrema_system(input, opt_target))
}

fn try_homog_scaled_deriv(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let [outer_b, inner] = func_call_args(input, "forall_rel", 2)? else {
        return None;
    };
    let (p_sym, p_dom) = parse_binder(outer_b, None)?;
    if !is_pos_ray(&p_dom) {
        return None;
    }
    let [inner_b, body] = func_call_args(inner, "forall_rel", 2)? else {
        return None;
    };
    let (x, x_dom) = parse_binder(inner_b, Some(&p_sym))?;
    let (u_hi, lo_incl, hi_incl) = extract_scaled_interval(&x_dom)?;
    let Expr::Rel(op, l, r) = expand_derivs_and_eval(body)? else {
        return None;
    };
    let q_sym = single_extra_sym(
        &Expr::rel(op, l.as_ref().clone(), r.as_ref().clone()),
        &x,
        &p_sym,
        opt_target,
    )?;
    let u_sym = SymbolId::new("__u");
    let pu = Expr::mul(vec![
        Expr::Symbol(p_sym.clone()),
        Expr::Symbol(u_sym.clone()),
    ]);
    let diff = substitute_expr(
        &Expr::add(vec![
            l.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
        ]),
        &x,
        &pu,
    );
    let mp = MultiPoly::from_expr(&diff).ok()??;
    let p_groups = mp.coeffs_in(&p_sym);
    if p_groups.len() != 1 {
        return None;
    }
    let (_, reduced) = p_groups.iter().next()?;
    let pred = parse_rat_pred(op, &reduced.to_expr(), &Expr::int(0), &u_sym, &q_sym)?;
    let u_dom = VarDom::const_iv(Some((Rat::zero(), lo_incl)), Some((u_hi, hi_incl)));
    Some((
        q_sym,
        solve_query_1d(&VarDom::all_reals(), &Query1D::ForAll { dom: u_dom, pred })?,
    ))
}

fn is_pos_ray(dom: &VarDom) -> bool {
    dom.ivs.len() == 1
        && !dom.ivs[0].lo_incl
        && matches!(dom.ivs[0].hi, EndSpec::PosInf)
        && matches!(&dom.ivs[0].lo, EndSpec::Poly(p) if p.is_zero())
}

fn extract_scaled_interval(dom: &VarDom) -> Option<(Rat, bool, bool)> {
    if dom.ivs.len() != 1 {
        return None;
    }
    let (EndSpec::Poly(xlo), EndSpec::Poly(xhi)) = (&dom.ivs[0].lo, &dom.ivs[0].hi) else {
        return None;
    };
    if !xlo.is_zero() || xhi.degree() != Some(1) || !xhi.coeff(0).is_zero() {
        return None;
    }
    let u_hi = xhi.coeff(1);
    u_hi.is_positive()
        .then_some((u_hi, dom.ivs[0].lo_incl, dom.ivs[0].hi_incl))
}

fn single_extra_sym(
    expr: &Expr,
    s1: &SymbolId,
    s2: &SymbolId,
    opt_target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    syms.remove(s1);
    syms.remove(s2);
    if syms.len() != 1 {
        return None;
    }
    let q = syms.into_iter().next()?;
    opt_target.is_none_or(|t| t == &q).then_some(q)
}

fn try_bare_monotone_deriv_rel(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::Rel(op, l, r) = input else {
        return None;
    };
    if !has_deriv(input) || !matches!(op, RelOp::Le | RelOp::Lt | RelOp::Ge | RelOp::Gt) {
        return None;
    }
    let expanded = expand_derivs_and_eval(&Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]))?;
    let x = SymbolId::new("x");
    let param = pick_param(&expanded, &x, None, opt_target)?;
    let (lead, const_val) = split_even_lead_and_const(&canon(&expanded).ok()?, &x)?;
    let lead_op = if matches!(op, RelOp::Le | RelOp::Lt) && const_val.is_negative() {
        RelOp::Le
    } else if matches!(op, RelOp::Ge | RelOp::Gt) && const_val.is_positive() {
        RelOp::Ge
    } else {
        return None;
    };
    solve_single_sqrt_rat_ineq(lead_op, &lead, &param)
}

fn split_even_lead_and_const(expr: &Expr, x: &SymbolId) -> Option<(Expr, Rat)> {
    let Expr::Add(terms) = expr else { return None };
    let (mut lead, mut cval) = (None, Rat::zero());
    for t in terms {
        if !t.free_symbols().contains(x) {
            cval = cval.checked_add(&const_rat(t)?).ok()?;
        } else {
            let coeff = extract_x_even_coeff(t, x)?;
            if lead.is_some() {
                return None;
            }
            lead = Some(coeff);
        }
    }
    Some((lead?, cval))
}

fn extract_x_even_coeff(term: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Mul(factors) = term else {
        return None;
    };
    let (mut rest, mut has_even) = (Vec::new(), false);
    for f in factors {
        if let Expr::Pow(b, e) = f
            && b.as_ref() == &Expr::Symbol(x.clone())
            && const_rat(e).is_some_and(|r| {
                r.is_integer() && r.is_positive() && r.numer().to_i64().is_some_and(|n| n % 2 == 0)
            })
        {
            has_even = true;
        } else if f.free_symbols().contains(x) {
            return None;
        } else {
            rest.push(f.clone());
        }
    }
    has_even.then(|| {
        if rest.len() == 1 {
            rest.remove(0)
        } else {
            Expr::mul(rest)
        }
    })
}

fn solve_single_sqrt_rat_ineq(
    op: RelOp,
    lhs: &Expr,
    param: &SymbolId,
) -> Option<(SymbolId, Vec<Interval>)> {
    let rad = find_sqrt_arg(lhs)?;
    let rad_p = UniPoly::from_expr(&rad, param).ok()??;
    if rad_p.degree() != Some(1) {
        return None;
    }
    let s_sym = SymbolId::new("__s");
    let repl = replace_exact(
        lhs,
        &Expr::func(FuncKind::Sqrt, vec![rad]),
        &Expr::Symbol(s_sym.clone()),
    );
    let (num_mp, den_mp) = extract_multivar_rational(&repl).ok()??;
    let (n_bp, d_bp) = (
        BiPoly::from_multi(&num_mp, &s_sym, param)?,
        BiPoly::from_multi(&den_mp, &s_sym, param)?,
    );
    if n_bp.deg_x() != Some(1) || d_bp.deg_x().unwrap_or(0) != 0 {
        return None;
    }
    let (a_lin, b_lin) = (rad_p.coeff(1), rad_p.coeff(0));
    let num_s = subst_linear_param_by_sq(&n_bp.coeff(1), &a_lin, &b_lin)?
        .checked_mul(&UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?)
        .ok()?
        .checked_add(&subst_linear_param_by_sq(&n_bp.coeff(0), &a_lin, &b_lin)?)
        .ok()?;
    let den_s = subst_linear_param_by_sq(&d_bp.coeff(0), &a_lin, &b_lin)?;
    let n_surd: Vec<_> = num_s.coeffs().iter().map(QuadSurd::from_rat).collect();
    let d_surd: Vec<_> = den_s.coeffs().iter().map(QuadSurd::from_rat).collect();
    let s_set = rational_rel_set(&n_surd, &d_surd, op)?.intersect(
        &VarDom::const_iv(Some((Rat::zero(), true)), None)
            .eval_at(&QuadSurd::from_rat(&Rat::zero()), RadNum::from_surd)?,
    )?;
    map_s_to_param_intervals(&s_set, &a_lin, &b_lin, param)
}

fn subst_linear_param_by_sq(poly: &UniPoly, a_lin: &Rat, b_lin: &Rat) -> Option<UniPoly> {
    let s2_sub_b = UniPoly::from_coeffs(vec![b_lin.neg_val(), Rat::zero(), Rat::one()])
        .ok()?
        .checked_scale(&a_lin.checked_recip().ok()?)
        .ok()?;
    let mut acc = UniPoly::zero();
    for c in poly.coeffs().iter().rev() {
        acc = acc
            .checked_mul(&s2_sub_b)
            .ok()?
            .checked_add(&UniPoly::constant(c.clone()))
            .ok()?;
    }
    Some(acc)
}

fn map_s_to_param_intervals(
    s_set: &RealSet,
    a_lin: &Rat,
    b_lin: &Rat,
    param: &SymbolId,
) -> Option<(SymbolId, Vec<Interval>)> {
    let mut raw = Vec::new();
    for iv in &s_set.ivs {
        let (lo, hi) = (
            map_s_bound(&iv.lo, a_lin, b_lin)?,
            map_s_bound(&iv.hi, a_lin, b_lin)?,
        );
        raw.push(if a_lin.is_positive() {
            RealIv { lo, hi }
        } else {
            RealIv {
                lo: flip_inf(hi),
                hi: flip_inf(lo),
            }
        });
    }
    let ivs = RealSet::from_raw(raw)?
        .ivs
        .iter()
        .map(real_iv_to_ast)
        .collect::<Option<Vec<_>>>()?;
    Some((param.clone(), ivs))
}

fn map_s_bound(b: &RBound, a_lin: &Rat, b_lin: &Rat) -> Option<RBound> {
    match b {
        RBound::Finite { val, incl } => {
            let s = val.as_surd()?;
            let p = s
                .checked_mul(&s)
                .ok()?
                .checked_sub(&QuadSurd::from_rat(b_lin))
                .ok()?
                .checked_div(&QuadSurd::from_rat(a_lin))
                .ok()?;
            Some(RBound::Finite {
                val: RadNum::from_surd(p),
                incl: *incl,
            })
        }
        other => Some(other.clone()),
    }
}

fn flip_inf(b: RBound) -> RBound {
    match b {
        RBound::PosInf => RBound::NegInf,
        RBound::NegInf => RBound::PosInf,
        other => other,
    }
}

fn real_iv_to_ast(iv: &RealIv) -> Option<Interval> {
    let to_b = |b: &RBound, is_lo: bool| -> Option<Bound> {
        match b {
            RBound::NegInf if is_lo => Some(Bound::neg_inf()),
            RBound::PosInf if !is_lo => Some(Bound::pos_inf()),
            RBound::Finite { val, incl } => {
                let e = clean_expr(val.as_surd()?.to_expr());
                Some(if *incl {
                    Bound::closed(e)
                } else {
                    Bound::open(e)
                })
            }
            _ => None,
        }
    };
    Interval::new(to_b(&iv.lo, true)?, to_b(&iv.hi, false)?).ok()
}

fn try_named_extrema_system(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let Expr::System(items) = input else {
        return None;
    };
    let (_, x, body) = extract_fn_def(items.first()?)?;
    let (d1, _) = super::super::deriv_rules::differentiate(&body, &x).ok()?;
    let (d2, _) = super::super::deriv_rules::differentiate(&d1, &x).ok()?;
    let (mut param_dom, mut spec) = (VarDom::all_reals(), None);
    for it in &items[1..] {
        if let Some((p, dom)) = parse_binder(it, None)
            && !matches!(p.as_str(), "x_M" | "x_m" | "X_0" | "X_1")
        {
            param_dom = dom;
        } else if spec.is_none() {
            spec = Some(it);
        } else {
            return None;
        }
    }
    let param = pick_param(&body, &x, None, opt_target)?;
    let query = build_named_extrema_query(spec?, &d1, &d2, &x, &param)?;
    Some((param, solve_query_1d(&param_dom, &query)?))
}

fn build_named_extrema_query(
    spec: &Expr,
    d1: &Expr,
    d2: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Query1D> {
    if let Expr::Rel(op, l, r) = spec
        && let Expr::Symbol(tag) = l.as_ref()
        && matches!(tag.as_str(), "x_M" | "x_m")
    {
        let sec_op = if tag.as_str() == "x_M" {
            RelOp::Lt
        } else {
            RelOp::Gt
        };
        return Some(Query1D::Exists {
            dom: VarDom::all_reals(),
            pred: Pred1D::And(vec![
                parse_rat_pred(RelOp::Eq, d1, &Expr::int(0), x, param)?,
                parse_rat_pred(sec_op, d2, &Expr::int(0), x, param)?,
                parse_rat_pred(*op, &Expr::Symbol(x.clone()), r, x, param)?,
            ]),
        });
    }
    build_named_set_query(spec, d1, d2, x, param)
}

fn build_named_set_query(
    spec: &Expr,
    d1: &Expr,
    d2: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Query1D> {
    if let Some([lhs, rhs]) = func_call_args(spec, "set_subset", 2)
        && matches!(lhs, Expr::Symbol(s) if s.as_str() == "X_0")
        && let Some(rhs_dom) = parse_var_dom(rhs, Some(param))
    {
        return Some(Query1D::SetSubset {
            dom1: VarDom::all_reals(),
            pred1: Pred1D::And(vec![
                parse_rat_pred(RelOp::Eq, d1, &Expr::int(0), x, param)?,
                parse_rat_pred(RelOp::Neq, d2, &Expr::int(0), x, param)?,
            ]),
            nonempty: true,
            dom2: rhs_dom,
            pred2: Pred1D::True,
        });
    }
    let Expr::Rel(op, l, r) = spec else {
        return None;
    };
    let [inner] = func_call_args(l, "card_set", 1)? else {
        return None;
    };
    let [item] = func_call_args(inner, "set_list", 1)? else {
        return None;
    };
    let [Expr::Symbol(tag), dom_e] = func_call_args(item, "set_in", 2)? else {
        return None;
    };
    let k = (tag.as_str() == "x_0").then(|| const_rat(r).filter(Rat::is_integer))??;
    Some(Query1D::CardCmp {
        dom: parse_var_dom(dom_e, Some(param))?,
        pred: parse_rat_pred(RelOp::Eq, d1, &Expr::int(0), x, param)?,
        op: *op,
        target: usize::try_from(k.numer().to_i64()?).ok()?,
    })
}
