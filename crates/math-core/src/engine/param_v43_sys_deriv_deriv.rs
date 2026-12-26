//! Part A: Parametric derivatives, monotonicity, and critical-point count solver (`v4.3.0`).
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, Interval, Report, Solution, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::cad::{Pred1D, Query1D, solve_query_1d};
use super::finalize_param_set;
use super::num::{BiPoly, const_rat, flip_op, int_to_rat};
use super::parse::{VarDom, collect_math_symbols, func_call_args, has_deriv, parse_binder};
use super::pred::parse_rat_pred;
use super::subst::{
    expand_derivs_and_eval, extract_fn_def, inline_fn_calls, rewrite_exp_poly, rewrite_trig_poly,
};

/// Attempts to solve a parametric derivative, monotonicity, extremum, or tangent query.
pub(super) fn try_solve(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if let Some(res) = super::deriv_tan::try_solve_tangent(input, opt_target)? {
        return Ok(Some(res));
    }
    if let Some((param, ivs)) = try_solve_deriv_param_set(input, opt_target) {
        return Ok(finalize_param_set(input, &param, ivs));
    }
    Ok(None)
}

fn try_solve_deriv_param_set(
    input: &Expr,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    if let Some(res) = super::deriv_ext::try_solve_ext(input, opt_target) {
        return Some(res);
    }
    if !has_deriv(input) {
        return None;
    }
    let (param_dom, inner, explicit_p) = unwrap_deriv_system(input)?;
    let expanded = expand_derivs_and_eval(&inner)?;
    let (param, query) = parse_deriv_query(&expanded, explicit_p.as_ref(), opt_target)?;
    let ivs = solve_query_1d(&param_dom, &query)?;
    Some((param, ivs))
}

fn unwrap_deriv_system(input: &Expr) -> Option<(VarDom, Expr, Option<SymbolId>)> {
    let Expr::System(items) = input else {
        return Some((VarDom::all_reals(), input.clone(), None));
    };
    let (mut fn_defs, mut rest) = (Vec::new(), Vec::new());
    for it in items {
        if let Some(def) = extract_fn_def(it) {
            fn_defs.push(def);
        } else {
            rest.push(it.clone());
        }
    }
    for (fname, fvar, fbody) in &fn_defs {
        for r in &mut rest {
            *r = inline_fn_calls(r, fname, fvar, fbody);
        }
    }
    if rest.len() == 1 {
        return Some((VarDom::all_reals(), rest.remove(0), None));
    }
    if rest.len() == 2 {
        if let Some(q) = combine_forall_in_system(&rest[0], &rest[1]) {
            return Some((VarDom::all_reals(), q, None));
        }
        if let Some((p, dom)) = parse_binder(&rest[0], None) {
            return Some((dom, rest.remove(1), Some(p)));
        }
        if let Some((p, dom)) = parse_binder(&rest[1], None) {
            return Some((dom, rest.remove(0), Some(p)));
        }
    }
    None
}

fn combine_forall_in_system(a: &Expr, b: &Expr) -> Option<Expr> {
    for (rel, binder) in [(a, b), (b, a)] {
        if matches!(rel, Expr::Rel(..))
            && let Some([var_e, dom_e]) = func_call_args(binder, "set_in", 2)
            && let Some(x) = super::parse::extract_forall_var(var_e)
        {
            let clean_binder = Expr::func_call(
                SymbolId::new("set_in"),
                0,
                vec![Expr::Symbol(x), dom_e.clone()],
            );
            return Some(Expr::func_call(
                SymbolId::new("forall_rel"),
                0,
                vec![clean_binder, rel.clone()],
            ));
        }
    }
    None
}

fn parse_deriv_query(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    if let Some([l, r]) = func_call_args(expr, "or_rel", 2) {
        let (p1, q1) = parse_deriv_query(l, explicit_p, opt_target)?;
        let (p2, q2) = parse_deriv_query(r, Some(&p1), opt_target)?;
        return (p1 == p2).then_some((p1, Query1D::Or(vec![q1, q2])));
    }
    if let Some([l, r]) = func_call_args(expr, "and_rel", 2) {
        let (p1, q1) = parse_deriv_query(l, explicit_p, opt_target)?;
        let (p2, q2) = parse_deriv_query(r, Some(&p1), opt_target)?;
        return (p1 == p2).then_some((p1, Query1D::And(vec![q1, q2])));
    }
    if let Some([binder, body]) = func_call_args(expr, "forall_rel", 2) {
        return parse_deriv_forall(binder, body, explicit_p, opt_target);
    }
    parse_deriv_card(expr, explicit_p, opt_target)
}

fn parse_deriv_forall(
    binder: &Expr,
    body: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    let (x, dom) = parse_binder(binder, explicit_p)?;
    let param = pick_param(body, &x, explicit_p, opt_target)?;
    if let Some([cond1, cond2]) = func_call_args(body, "and_rel", 2) {
        let (d1, p1) = body_to_dom_pred(cond1, &x, &dom, &param)?;
        let (d2, p2) = body_to_dom_pred(cond2, &x, &dom, &param)?;
        if d1.ivs.len() == 1 && d2.ivs.len() == 1 {
            return Some((
                param,
                Query1D::And(vec![
                    Query1D::ForAll { dom: d1, pred: p1 },
                    Query1D::ForAll { dom: d2, pred: p2 },
                ]),
            ));
        }
    }
    let (eff_dom, pred) = body_to_dom_pred(body, &x, &dom, &param)?;
    Some((param, Query1D::ForAll { dom: eff_dom, pred }))
}

fn parse_deriv_card(
    expr: &Expr,
    explicit_p: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<(SymbolId, Query1D)> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (sb, eff_op, target) = match (func_call_args(l, "card_set", 1), const_rat(r)) {
        (Some([sb]), Some(k)) if k.is_integer() => {
            (sb, *op, usize::try_from(k.numer().to_i64()?).ok()?)
        }
        _ => match (const_rat(l), func_call_args(r, "card_set", 1)) {
            (Some(k), Some([sb])) if k.is_integer() => {
                (sb, flip_op(*op), usize::try_from(k.numer().to_i64()?).ok()?)
            }
            _ => return None,
        },
    };
    let [binder, body] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let (x, dom) = parse_binder(binder, explicit_p)?;
    let param = pick_param(body, &x, explicit_p, opt_target)?;
    let Expr::Rel(bop, bl, br) = body else {
        return None;
    };
    let pred = parse_rat_pred(*bop, bl, br, &x, &param)?;
    Some((
        param,
        Query1D::CardCmp {
            dom,
            pred,
            op: eff_op,
            target,
        },
    ))
}

fn body_to_dom_pred(
    body: &Expr,
    x: &SymbolId,
    dom: &VarDom,
    param: &SymbolId,
) -> Option<(VarDom, Pred1D)> {
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    if let Some(p) = parse_rat_pred(*op, l, r, x, param) {
        return Some((dom.clone(), p));
    }
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    if let Some(res) = try_even_or_exp_factor(*op, &diff, x, dom, param) {
        return Some(res);
    }
    if is_all_reals(dom) {
        return try_trans_subst_pred(*op, &diff, x, param);
    }
    None
}

fn try_even_or_exp_factor(
    op: crate::ast::RelOp,
    diff: &Expr,
    x: &SymbolId,
    dom: &VarDom,
    param: &SymbolId,
) -> Option<(VarDom, Pred1D)> {
    if is_all_reals(dom)
        && let Ok(Some(mp)) = MultiPoly::from_expr(diff)
        && let Some(even_bp) = extract_even_poly(&mp, x, param)
    {
        return Some((
            VarDom::const_iv(Some((Rat::zero(), true)), None),
            Pred1D::RatRel {
                op,
                num: even_bp,
                den: BiPoly::one(),
            },
        ));
    }
    if let Some(stripped) = strip_pos_exp_factor(diff, x)
        && let Some(p) = parse_rat_pred(op, &stripped, &Expr::int(0), x, param)
    {
        return Some((dom.clone(), p));
    }
    None
}

fn try_trans_subst_pred(
    op: crate::ast::RelOp,
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(VarDom, Pred1D)> {
    let t_sym = SymbolId::new("__dt");
    for use_cos in [true, false] {
        if let Some(rw) = rewrite_trig_poly(diff, x, &t_sym, use_cos)
            && let Some(p) = parse_rat_pred(op, &rw, &Expr::int(0), &t_sym, param)
        {
            return Some((
                VarDom::const_iv(Some((int_to_rat(-1), true)), Some((Rat::one(), true))),
                p,
            ));
        }
    }
    for (base_opt, strip_ln) in [
        (None, false),
        (Some(2), true),
        (Some(3), true),
        (Some(5), true),
        (Some(2), false),
        (Some(3), false),
    ] {
        if strip_ln && !every_add_term_has_ln(diff) {
            continue;
        }
        if let Some(rw) = rewrite_exp_poly(diff, x, &t_sym, base_opt, strip_ln)
            && let Some(p) = parse_rat_pred(op, &rw, &Expr::int(0), &t_sym, param)
        {
            return Some((VarDom::const_iv(Some((Rat::zero(), false)), None), p));
        }
    }
    None
}

fn extract_even_poly(mp: &MultiPoly, x: &SymbolId, param: &SymbolId) -> Option<BiPoly> {
    let grouped = mp.coeffs_in(x);
    let max_d = grouped.keys().next_back().copied().unwrap_or(0);
    if max_d != 4 || grouped.keys().any(|&k| k % 2 != 0) {
        return None;
    }
    let mut coeffs = Vec::with_capacity(3);
    for half in 0..=2u32 {
        let c = grouped
            .get(&(2 * half))
            .cloned()
            .unwrap_or_else(MultiPoly::zero);
        coeffs.push(UniPoly::from_expr(&c.to_expr(), param).ok()??);
    }
    Some(BiPoly::from_coeffs(coeffs))
}

fn strip_pos_exp_factor(expr: &Expr, x: &SymbolId) -> Option<Expr> {
    let Expr::Mul(factors) = expr else {
        return None;
    };
    let (mut kept, mut stripped) = (Vec::new(), false);
    for f in factors {
        match f {
            Expr::Pow(b, e)
                if e.free_symbols().contains(x)
                    && const_rat(b).is_some_and(|r| r.is_positive()) =>
            {
                stripped = true;
            }
            Expr::Func(FuncKind::Ln, args)
                if args.len() == 1 && const_rat(&args[0]).is_some_and(|r| r > Rat::one()) =>
            {
                stripped = true;
            }
            other => kept.push(other.clone()),
        }
    }
    stripped.then(|| match kept.len() {
        0 => Expr::int(1),
        1 => kept.remove(0),
        _ => Expr::mul(kept),
    })
}

fn every_add_term_has_ln(expr: &Expr) -> bool {
    match expr {
        Expr::Add(xs) => !xs.is_empty() && xs.iter().all(term_has_const_ln),
        other => term_has_const_ln(other),
    }
}

fn term_has_const_ln(expr: &Expr) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => const_rat(&args[0]).is_some(),
        Expr::Mul(xs) => xs.iter().any(term_has_const_ln),
        _ => false,
    }
}

pub(super) fn pick_param(
    expr: &Expr,
    x: &SymbolId,
    explicit: Option<&SymbolId>,
    opt_target: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = BTreeSet::new();
    collect_math_symbols(expr, &mut syms);
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let p = syms.into_iter().next()?;
    if explicit.is_some_and(|e| e != &p) || opt_target.is_some_and(|t| t != &p) {
        return None;
    }
    Some(p)
}

fn is_all_reals(dom: &VarDom) -> bool {
    !dom.is_int
        && dom.excl.is_empty()
        && dom.ivs.len() == 1
        && matches!(dom.ivs[0].lo, super::parse::EndSpec::NegInf)
        && matches!(dom.ivs[0].hi, super::parse::EndSpec::PosInf)
}
