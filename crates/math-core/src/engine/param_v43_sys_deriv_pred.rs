//! Predicate parsers for 1D CAD: rational relations, monomial `x^k` stripping,
//! piecewise `abs(...)` expansion, and single-`sqrt(...)` algebraic reduction.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::cad::Pred1D;
use super::num::{BiPoly, flip_op};
use super::parse::{VarDom, flatten_rels, func_call_args, parse_binder};

/// Parses `lhs <op> rhs` into a `Pred1D` in `(x, param)` supporting rational relations,
/// monomial `x^k` factors, and up to 2 nested/summed `abs(...)` terms.
pub(super) fn parse_rat_pred(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Pred1D> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    parse_rat_pred_depth(op, &diff, x, param, 0)
}

fn parse_rat_pred_depth(
    op: RelOp,
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<Pred1D> {
    if let Ok(Some((num_mp, den_mp))) = extract_multivar_rational(diff) {
        return split_monomial_factor(op, &num_mp, &den_mp, x, param);
    }
    expand_abs_pred(op, diff, x, param, depth)
}

fn expand_abs_pred(
    op: RelOp,
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<Pred1D> {
    if depth >= 3 {
        return None;
    }
    let inner = find_innermost_abs(diff)?;
    let arg_mp = MultiPoly::from_expr(&inner).ok()??;
    let arg_bp = BiPoly::from_multi(&arg_mp, x, param)?;
    if arg_bp.deg_x().unwrap_or(0) > 2 {
        return None;
    }
    let target = Expr::func(FuncKind::Abs, vec![inner.clone()]);
    let pos_diff = replace_exact(diff, &target, &inner);
    let neg_diff = replace_exact(diff, &target, &Expr::mul(vec![Expr::int(-1), inner]));
    let p_pos = parse_rat_pred_depth(op, &pos_diff, x, param, depth + 1)?;
    let p_neg = parse_rat_pred_depth(op, &neg_diff, x, param, depth + 1)?;
    let g_ge = Pred1D::RatRel {
        op: RelOp::Ge,
        num: arg_bp.clone(),
        den: BiPoly::one(),
    };
    let g_lt = Pred1D::RatRel {
        op: RelOp::Lt,
        num: arg_bp,
        den: BiPoly::one(),
    };
    Some(Pred1D::Or(vec![
        Pred1D::And(vec![g_ge, p_pos]),
        Pred1D::And(vec![g_lt, p_neg]),
    ]))
}

fn find_innermost_abs(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            find_innermost_abs(&args[0]).or_else(|| Some(args[0].clone()))
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::Func(_, xs) => xs.iter().find_map(find_innermost_abs),
        Expr::Pow(b, e) => find_innermost_abs(b).or_else(|| find_innermost_abs(e)),
        _ => None,
    }
}

fn split_monomial_factor(
    op: RelOp,
    num_mp: &MultiPoly,
    den_mp: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Pred1D> {
    let (k_num, red_num) = strip_x_power(num_mp, x)?;
    if den_mp.degree_in(x) > 2 || red_num.degree_in(x) > 2 {
        return None;
    }
    if k_num == 0 {
        return Some(Pred1D::RatRel {
            op,
            num: BiPoly::from_multi(&red_num, x, param)?,
            den: BiPoly::from_multi(den_mp, x, param)?,
        });
    }
    build_x_pow_pred(op, k_num, &red_num, den_mp, x, param)
}

fn strip_x_power(mp: &MultiPoly, x: &SymbolId) -> Option<(u32, MultiPoly)> {
    if mp.is_zero() {
        return Some((0, MultiPoly::zero()));
    }
    let min_pow = mp
        .terms()
        .keys()
        .map(|m| m.get(x).copied().unwrap_or(0))
        .min()?;
    if min_pow == 0 {
        return Some((0, mp.clone()));
    }
    let mut terms = std::collections::BTreeMap::new();
    for (m, c) in mp.terms() {
        let mut nm = m.clone();
        let e = nm.get(x).copied().unwrap_or(0).saturating_sub(min_pow);
        if e == 0 {
            nm.remove(x);
        } else {
            nm.insert(x.clone(), e);
        }
        terms.insert(nm, c.clone());
    }
    Some((min_pow, MultiPoly::from_terms(terms).ok()?))
}

fn build_x_pow_pred(
    op: RelOp,
    k: u32,
    red_num: &MultiPoly,
    den_mp: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Pred1D> {
    let x_bp = BiPoly::from_coeffs(vec![UniPoly::zero(), UniPoly::one()]);
    let q_bp = BiPoly::from_multi(red_num, x, param)?;
    let d_bp = BiPoly::from_multi(den_mp, x, param)?;
    let rr = |o, n, d| Pred1D::RatRel {
        op: o,
        num: n,
        den: d,
    };
    let q_neg = rr(
        if k.is_multiple_of(2) { op } else { flip_op(op) },
        q_bp.clone(),
        d_bp.clone(),
    );
    let mut branches = vec![
        Pred1D::And(vec![
            rr(RelOp::Gt, x_bp.clone(), BiPoly::one()),
            rr(op, q_bp, d_bp.clone()),
        ]),
        Pred1D::And(vec![rr(RelOp::Lt, x_bp.clone(), BiPoly::one()), q_neg]),
    ];
    if matches!(op, RelOp::Eq | RelOp::Le | RelOp::Ge) {
        branches.push(Pred1D::And(vec![
            rr(RelOp::Eq, x_bp, BiPoly::one()),
            rr(RelOp::Neq, d_bp, BiPoly::one()),
        ]));
    }
    Some(Pred1D::Or(branches))
}

/// Parses a single relation, chained relation, `and_rel`, `or_rel`, `System`, or
/// single-`sqrt` relation in `(x, param)` into a `Pred1D`.
pub(super) fn parse_body_pred(expr: &Expr, x: &SymbolId, param: &SymbolId) -> Option<Pred1D> {
    if let Expr::System(items) = expr {
        let parts = items
            .iter()
            .map(|it| parse_body_pred(it, x, param))
            .collect::<Option<Vec<_>>>()?;
        return Some(Pred1D::And(parts));
    }
    if let Some([l, r]) = func_call_args(expr, "and_rel", 2) {
        return Some(Pred1D::And(vec![
            parse_body_pred(l, x, param)?,
            parse_body_pred(r, x, param)?,
        ]));
    }
    if let Some([l, r]) = func_call_args(expr, "or_rel", 2) {
        return Some(Pred1D::Or(vec![
            parse_body_pred(l, x, param)?,
            parse_body_pred(r, x, param)?,
        ]));
    }
    let mut rels = Vec::new();
    flatten_rels(expr, &mut rels);
    if rels.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(rels.len());
    for (op, l, r) in rels {
        let p = parse_rat_pred(op, &l, &r, x, param)
            .or_else(|| parse_single_sqrt_pred(op, &l, &r, x, param))?;
        out.push(p);
    }
    Some(if out.len() == 1 {
        out.remove(0)
    } else {
        Pred1D::And(out)
    })
}

/// Translates `A(a)*sqrt(R(x,a)) + B(x,a) <op> 0` into an exact rational `Pred1D`.
pub(super) fn parse_single_sqrt_pred(
    op: RelOp,
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Pred1D> {
    let (rad, a_mp, b_mp) = extract_linear_sqrt_parts(lhs, rhs, x)?;
    let a_bp = BiPoly::from_multi(&a_mp, x, param)?;
    let neg_b_over_a = Expr::mul(vec![
        Expr::int(-1),
        b_mp.to_expr(),
        Expr::pow(a_mp.to_expr(), Expr::int(-1)),
    ]);
    let rr = |o| Pred1D::RatRel {
        op: o,
        num: a_bp.clone(),
        den: BiPoly::one(),
    };
    Some(Pred1D::And(vec![
        parse_rat_pred(RelOp::Ge, &rad, &Expr::int(0), x, param)?,
        Pred1D::Or(vec![
            Pred1D::And(vec![
                rr(RelOp::Gt),
                sqrt_cmp_pred(op, &rad, &neg_b_over_a, x, param)?,
            ]),
            Pred1D::And(vec![
                rr(RelOp::Lt),
                sqrt_cmp_pred(flip_op(op), &rad, &neg_b_over_a, x, param)?,
            ]),
            Pred1D::And(vec![
                rr(RelOp::Eq),
                parse_rat_pred(op, &b_mp.to_expr(), &Expr::int(0), x, param)?,
            ]),
        ]),
    ]))
}

fn extract_linear_sqrt_parts(
    lhs: &Expr,
    rhs: &Expr,
    x: &SymbolId,
) -> Option<(Expr, MultiPoly, MultiPoly)> {
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let rad = find_sqrt_arg(&diff)?;
    let s_sym = SymbolId::new("__sq");
    let replaced = replace_exact(
        &diff,
        &Expr::func(FuncKind::Sqrt, vec![rad.clone()]),
        &Expr::Symbol(s_sym.clone()),
    );
    let mp = MultiPoly::from_expr(&replaced).ok()??;
    if mp.degree_in(&s_sym) != 1 {
        return None;
    }
    let cs = mp.coeffs_in(&s_sym);
    let a_mp = cs.get(&1)?.clone();
    if a_mp.degree_in(x) != 0 {
        return None;
    }
    Some((
        rad,
        a_mp,
        cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero),
    ))
}

fn sqrt_cmp_pred(
    op: RelOp,
    rad: &Expr,
    rhs: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<Pred1D> {
    let rhs2 = Expr::pow(rhs.clone(), Expr::int(2));
    let sq = parse_rat_pred(op, rad, &rhs2, x, param)?;
    let cmp_z = |o| parse_rat_pred(o, rhs, &Expr::int(0), x, param);
    Some(match op {
        RelOp::Eq | RelOp::Le => Pred1D::And(vec![cmp_z(RelOp::Ge)?, sq]),
        RelOp::Lt => Pred1D::And(vec![cmp_z(RelOp::Gt)?, sq]),
        RelOp::Neq => Pred1D::Or(vec![cmp_z(RelOp::Lt)?, sq]),
        RelOp::Gt => Pred1D::Or(vec![
            cmp_z(RelOp::Lt)?,
            Pred1D::And(vec![cmp_z(RelOp::Ge)?, sq]),
        ]),
        RelOp::Ge => Pred1D::Or(vec![
            cmp_z(RelOp::Le)?,
            Pred1D::And(vec![cmp_z(RelOp::Gt)?, sq]),
        ]),
    })
}

pub(super) fn unwrap_param_wrapper(expr: &Expr) -> (Option<(SymbolId, VarDom)>, &Expr) {
    if let Some([binder, body]) = func_call_args(expr, "set_builder", 2)
        && let Some((p, dom)) = parse_binder(binder, None)
        && (!matches!(body, Expr::Rel(..))
            || matches!(body, Expr::Rel(_, l, r)
            if [l, r].iter().any(|side| func_call_args(side, "card_set", 1).is_some()
                || func_call_args(side, "set_builder", 2).is_some())))
    {
        return (Some((p, dom)), body);
    }
    if let Some([l, r]) = func_call_args(expr, "and_rel", 2) {
        if let Some((p, dom)) = parse_binder(r, None)
            && func_call_args(r, "set_in", 2).is_some()
        {
            return (Some((p, dom)), l);
        }
        if let Some((p, dom)) = parse_binder(l, None)
            && func_call_args(l, "set_in", 2).is_some()
        {
            return (Some((p, dom)), r);
        }
    }
    (None, expr)
}

pub(super) fn find_sqrt_arg(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(args[0].clone()),
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(find_sqrt_arg),
        Expr::Pow(b, e) => find_sqrt_arg(b).or_else(|| find_sqrt_arg(e)),
        _ => None,
    }
}

pub(super) fn replace_exact(expr: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if expr == target {
        return repl.clone();
    }
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| replace_exact(i, target, repl)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| replace_exact(i, target, repl)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            replace_exact(b, target, repl),
            replace_exact(e, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|i| replace_exact(i, target, repl)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            replace_exact(l, target, repl),
            replace_exact(r, target, repl),
        ),
        _ => expr.clone(),
    }
}
