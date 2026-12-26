//! 2D `(x, y) in R^2` parametric elimination to exact 1D `QueryTask`:
//! bijective linear substitution, symmetric `|x| = |y|` implications,
//! and dispatch to radical-curve and diamond-circle helpers.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;

use super::ir::{Pred, QueryKind, QueryTask, VarDom};
use super::parse::math_free_symbols;
use super::parse_2d_ext::{as_const_rat, isolate_sqrt_curve, try_diamond_circle};
use super::parse_expr::{parse_pred, rat_to_expr, substitute_var};
use super::parse_set::{as_usize, flip_op, unwrap_card_set, unwrap_set_builder};

/// Attempts to parse a 2D `(x, y)` parametric quantifier or `card_set` query.
pub(super) fn try_parse_2d_query(
    expr: &Expr,
    expected_param: Option<&SymbolId>,
) -> Option<QueryTask> {
    if let Some(t) = try_parse_2d_card(expr, expected_param) {
        return Some(t);
    }
    try_parse_2d_quant(expr, expected_param)
}

fn try_parse_2d_card(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    let Expr::Rel(op, l, r) = expr else {
        return None;
    };
    let (card_arg, eff_op, target) = match (unwrap_card_set(l), as_usize(r)) {
        (Some(inner), Some(k)) => (inner, *op, k),
        _ => match (as_usize(l), unwrap_card_set(r)) {
            (Some(k), Some(inner)) => (inner, flip_op(*op), k),
            _ => return None,
        },
    };
    let (binder, body) = unwrap_set_builder(card_arg)?;
    let (vx, vy) = parse_2d_binder(binder)?;
    let param = pick_param_2d(expr, &vx, &vy, expected_param)?;
    let Expr::System(eqs) = body else {
        return None;
    };
    if eqs.len() != 2 {
        return None;
    }
    try_eliminate_system(
        &eqs[0],
        &eqs[1],
        &vx,
        &vy,
        &param,
        QueryKind::CardCmp(eff_op, target),
    )
    .or_else(|| try_diamond_circle(&eqs[0], &eqs[1], &vx, &vy, &param, eff_op, target))
}

fn try_parse_2d_quant(expr: &Expr, expected_param: Option<&SymbolId>) -> Option<QueryTask> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let kind = match name.as_str() {
        "forall_rel" => QueryKind::ForAll,
        "exists_rel" => QueryKind::Exists,
        "nexists_rel" => QueryKind::NotExists,
        "exists_uniq_rel" => QueryKind::ExistsUnique,
        _ => return None,
    };
    let (vx, vy) = parse_2d_binder(&args[0])?;
    let param = pick_param_2d(expr, &vx, &vy, expected_param)?;
    if kind == QueryKind::ForAll
        && let Some(t) = try_abs_eq_implication(&args[1], &vx, &vy, &param)
    {
        return Some(t);
    }
    let Expr::System(eqs) = &args[1] else {
        return None;
    };
    if eqs.len() != 2 {
        return None;
    }
    try_eliminate_system(&eqs[0], &eqs[1], &vx, &vy, &param, kind)
}

fn parse_2d_binder(binder: &Expr) -> Option<(SymbolId, SymbolId)> {
    match binder {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "tuple_expr" && args.len() == 2 => {
            let (Expr::Symbol(x), Expr::Symbol(y)) = (&args[0], &args[1]) else {
                return None;
            };
            (x != y).then(|| (x.clone(), y.clone()))
        }
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "set_in" && args.len() == 2 => {
            let is_r2 = matches!(
                &args[1],
                Expr::FuncCall { name: n, order: 0, .. } if n.as_str() == "set_R2"
            );
            is_r2.then(|| parse_2d_binder(&args[0])).flatten()
        }
        Expr::System(items) if items.len() == 2 => {
            let x = unwrap_set_in_r(&items[0])?;
            let y = unwrap_set_in_r(&items[1])?;
            (x != y).then_some((x, y))
        }
        _ => None,
    }
}

fn unwrap_set_in_r(expr: &Expr) -> Option<SymbolId> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
    else {
        return None;
    };
    if name.as_str() != "set_in" || args.len() != 2 {
        return None;
    }
    let is_r = matches!(
        &args[1],
        Expr::FuncCall { name: n, order: 0, .. } if n.as_str() == "set_R"
    );
    let Expr::Symbol(s) = &args[0] else {
        return None;
    };
    is_r.then(|| s.clone())
}

fn pick_param_2d(
    expr: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    expected: Option<&SymbolId>,
) -> Option<SymbolId> {
    let mut syms = math_free_symbols(expr);
    syms.remove(vx);
    syms.remove(vy);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if expected.is_some_and(|e| e != &param) {
        return None;
    }
    Some(param)
}

/// Handles `forall (x, y), |x| = |y| => P(x, y, a)` -> `forall x, P(x, x, a) && P(x, -x, a)`.
fn try_abs_eq_implication(
    body: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    param: &SymbolId,
) -> Option<QueryTask> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = body
    else {
        return None;
    };
    if name.as_str() != "implies_rel" || args.len() != 2 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, pl, pr) = &args[0] else {
        return None;
    };
    let is_abs_sym = |e: &Expr, s: &SymbolId| matches!(e, Expr::Func(FuncKind::Abs, a) if a.len() == 1 && a[0] == Expr::Symbol(s.clone()));
    let matched =
        (is_abs_sym(pl, vx) && is_abs_sym(pr, vy)) || (is_abs_sym(pl, vy) && is_abs_sym(pr, vx));
    if !matched {
        return None;
    }
    let pos_e = substitute_var(&args[1], vy, &Expr::Symbol(vx.clone()), 0);
    let neg_x = Expr::mul(vec![Expr::int(-1), Expr::Symbol(vx.clone())]);
    let neg_e = substitute_var(&args[1], vy, &neg_x, 0);
    let p_pos = parse_pred(&pos_e, vx, param, 0)?;
    let p_neg = parse_pred(&neg_e, vx, param, 0)?;
    Some(QueryTask {
        param: param.clone(),
        param_dom: VarDom::all_reals(),
        x_dom: VarDom::all_reals(),
        body: Pred::And(vec![p_pos, p_neg]),
        kind: QueryKind::ForAll,
    })
}

/// Eliminates one variable from `{eq1, eq2}` via bijective substitution `v = g(u, a)`.
fn try_eliminate_system(
    eq1: &Expr,
    eq2: &Expr,
    vx: &SymbolId,
    vy: &SymbolId,
    param: &SymbolId,
    kind: QueryKind,
) -> Option<QueryTask> {
    for (def_eq, main_eq) in [(eq2, eq1), (eq1, eq2)] {
        for (elim, keep) in [(vx, vy), (vy, vx)] {
            if let Some((repl, keep_dom)) = isolate_bijective(def_eq, elim, keep, param) {
                let sub = substitute_var(main_eq, elim, &repl, 0);
                if let Some(pred) = parse_pred(&sub, keep, param, 0) {
                    return Some(QueryTask {
                        param: param.clone(),
                        param_dom: VarDom::all_reals(),
                        x_dom: keep_dom,
                        body: pred,
                        kind,
                    });
                }
            }
        }
    }
    None
}

fn isolate_bijective(
    eq: &Expr,
    elim: &SymbolId,
    keep: &SymbolId,
    param: &SymbolId,
) -> Option<(Expr, VarDom)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    if let Some((repl, dom)) = isolate_linear_elim(l, r, elim) {
        return Some((repl, dom));
    }
    isolate_sqrt_curve(l, r, elim, keep, param)
        .or_else(|| isolate_sqrt_curve(r, l, elim, keep, param))
}

/// Isolates `c * elim + rest(keep, param) = 0` for nonzero rational `c`.
fn isolate_linear_elim(l: &Expr, r: &Expr, elim: &SymbolId) -> Option<(Expr, VarDom)> {
    let diff = Expr::add(vec![l.clone(), Expr::mul(vec![Expr::int(-1), r.clone()])]);
    let (coeff, rest) = split_linear_term(&diff, elim)?;
    if coeff.is_zero() {
        return None;
    }
    let inv = coeff.neg_val().checked_recip().ok()?;
    let repl = Expr::mul(vec![rat_to_expr(&inv), rest]);
    Some((repl, VarDom::all_reals()))
}

fn split_linear_term(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr)> {
    let mut coeff = Rat::zero();
    let mut rest = Vec::new();
    collect_lin_terms(expr, var, &Rat::one(), &mut coeff, &mut rest)?;
    let rest_expr = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    Some((coeff, rest_expr))
}

fn collect_lin_terms(
    expr: &Expr,
    var: &SymbolId,
    scale: &Rat,
    coeff: &mut Rat,
    rest: &mut Vec<Expr>,
) -> Option<()> {
    if !expr.free_symbols().contains(var) {
        let term = if scale.is_one() {
            expr.clone()
        } else {
            Expr::mul(vec![rat_to_expr(scale), expr.clone()])
        };
        rest.push(term);
        return Some(());
    }
    match expr {
        Expr::Symbol(s) if s == var => {
            *coeff = coeff.checked_add(scale).ok()?;
            Some(())
        }
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|x| collect_lin_terms(x, var, scale, coeff, rest)),
        Expr::Mul(xs) => {
            let (mut k, mut inner) = (scale.clone(), None);
            for x in xs {
                if let Some(r) = as_const_rat(x) {
                    k = k.checked_mul(&r).ok()?;
                } else if inner.is_none() {
                    inner = Some(x);
                } else {
                    return None;
                }
            }
            collect_lin_terms(inner?, var, &k, coeff, rest)
        }
        _ => None,
    }
}
