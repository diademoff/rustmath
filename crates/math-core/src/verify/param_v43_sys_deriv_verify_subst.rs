//! Independent TCB substitution, function inlining, exact differentiation via
//! `verify::diff`, and 2x2 linear helpers.
//!
//! Strict TCB boundary: independent polynomial, surd, and exact-eval verification only.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::super::diff;
use super::parse::{v_func_args, v_is_protocol_op};

pub(super) fn v_subst(expr: &Expr, var: &SymbolId, repl: &Expr) -> Expr {
    v_subst_depth(expr, var, repl, 0)
}

fn v_subst_depth(expr: &Expr, var: &SymbolId, repl: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    let map = |xs: &[Expr]| {
        xs.iter()
            .map(|x| v_subst_depth(x, var, repl, next))
            .collect()
    };
    match expr {
        Expr::Symbol(s) if s == var => repl.clone(),
        Expr::Add(xs) => Expr::add(map(xs)),
        Expr::Mul(xs) => Expr::mul(map(xs)),
        Expr::System(xs) => Expr::system(map(xs)),
        Expr::Func(k, xs) => Expr::func(*k, map(xs)),
        Expr::Pow(a, b) => Expr::pow(
            v_subst_depth(a, var, repl, next),
            v_subst_depth(b, var, repl, next),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            v_subst_depth(a, var, repl, next),
            v_subst_depth(b, var, repl, next),
        ),
        Expr::Deriv {
            body,
            var: dv,
            order,
        } if dv.as_ref() != Some(var) => {
            Expr::deriv(v_subst_depth(body, var, repl, next), dv.clone(), *order)
        }
        Expr::FuncCall { name, order, args } => Expr::func_call(name.clone(), *order, map(args)),
        _ => expr.clone(),
    }
}

pub(super) fn v_replace_exact(expr: &Expr, target: &Expr, repl: &Expr) -> Expr {
    if expr == target {
        return repl.clone();
    }
    match expr {
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|i| v_replace_exact(i, target, repl))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|i| v_replace_exact(i, target, repl))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            v_replace_exact(b, target, repl),
            v_replace_exact(e, target, repl),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter()
                .map(|i| v_replace_exact(i, target, repl))
                .collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            v_replace_exact(l, target, repl),
            v_replace_exact(r, target, repl),
        ),
        _ => expr.clone(),
    }
}

pub(super) fn v_extract_fn_def(expr: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    if let Some((f, Expr::Symbol(x))) = v_extract_fn_app(l)
        && !r.free_symbols().contains(&f)
    {
        return Some((f, x, r.as_ref().clone()));
    }
    None
}

fn v_extract_fn_app(expr: &Expr) -> Option<(SymbolId, Expr)> {
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if args.len() == 1 && !v_is_protocol_op(name.as_str()) => {
            Some((name.clone(), args[0].clone()))
        }
        Expr::Mul(xs) if xs.len() == 2 => match (&xs[0], &xs[1]) {
            (Expr::Symbol(f), arg) if matches!(f.as_str(), "f" | "g" | "y" | "P") => {
                Some((f.clone(), arg.clone()))
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn v_inline_fn(expr: &Expr, fname: &SymbolId, fvar: &SymbolId, fbody: &Expr) -> Expr {
    v_inline_depth(expr, fname, fvar, fbody, 0)
}

fn v_inline_depth(
    expr: &Expr,
    fname: &SymbolId,
    fvar: &SymbolId,
    fbody: &Expr,
    depth: usize,
) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    if let Some((f, arg)) = v_extract_fn_app(expr)
        && &f == fname
    {
        let sub_arg = v_inline_depth(&arg, fname, fvar, fbody, depth + 1);
        return v_subst(fbody, fvar, &sub_arg);
    }
    let next = depth + 1;
    let map = |xs: &[Expr]| {
        xs.iter()
            .map(|x| v_inline_depth(x, fname, fvar, fbody, next))
            .collect()
    };
    match expr {
        Expr::Add(xs) => Expr::add(map(xs)),
        Expr::Mul(xs) => Expr::mul(map(xs)),
        Expr::System(xs) => Expr::system(map(xs)),
        Expr::Func(k, xs) => Expr::func(*k, map(xs)),
        Expr::Pow(a, b) => Expr::pow(
            v_inline_depth(a, fname, fvar, fbody, next),
            v_inline_depth(b, fname, fvar, fbody, next),
        ),
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            v_inline_depth(a, fname, fvar, fbody, next),
            v_inline_depth(b, fname, fvar, fbody, next),
        ),
        Expr::Deriv { body, var, order } => Expr::deriv(
            v_inline_depth(body, fname, fvar, fbody, next),
            var.clone(),
            *order,
        ),
        Expr::FuncCall { name, order, args } => Expr::func_call(name.clone(), *order, map(args)),
        _ => expr.clone(),
    }
}

pub(super) fn v_expand_derivs_and_eval(expr: &Expr) -> Option<Expr> {
    v_expand_depth(expr, 0)
}

fn v_expand_depth(expr: &Expr, depth: usize) -> Option<Expr> {
    if depth > 48 {
        return None;
    }
    let next = depth + 1;
    if let Some([target, cond]) = v_func_args(expr, "eval_where", 2)
        && let Expr::Rel(RelOp::Eq, l, r) = cond
        && let Expr::Symbol(v) = l.as_ref()
    {
        return Some(v_subst(
            &v_expand_depth(target, next)?,
            v,
            &v_expand_depth(r, next)?,
        ));
    }
    let map =
        |xs: &[Expr]| -> Option<Vec<Expr>> { xs.iter().map(|x| v_expand_depth(x, next)).collect() };
    match expr {
        Expr::Deriv {
            body,
            var: Some(v),
            order,
        } if (1..=4).contains(order) => {
            diff::differentiate_n(&v_expand_depth(body, next)?, v, *order).ok()
        }
        Expr::Add(xs) => Some(Expr::add(map(xs)?)),
        Expr::Mul(xs) => Some(Expr::mul(map(xs)?)),
        Expr::System(xs) => Some(Expr::system(map(xs)?)),
        Expr::Func(k, xs) => Some(Expr::func(*k, map(xs)?)),
        Expr::Pow(a, b) => Some(Expr::pow(
            v_expand_depth(a, next)?,
            v_expand_depth(b, next)?,
        )),
        Expr::Rel(op, a, b) => Some(Expr::rel(
            *op,
            v_expand_depth(a, next)?,
            v_expand_depth(b, next)?,
        )),
        Expr::FuncCall { name, order, args } => {
            Some(Expr::func_call(name.clone(), *order, map(args)?))
        }
        other => Some(other.clone()),
    }
}

pub(super) fn v_eq_multipoly(expr: &Expr) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = expr else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    MultiPoly::from_expr(&diff).ok()?
}

pub(super) fn v_solve_linear_var(poly: &MultiPoly, var: &SymbolId) -> Option<(Expr, MultiPoly)> {
    if poly.degree_in(var) != 1 {
        return None;
    }
    let cs = poly.coeffs_in(var);
    let c1 = cs.get(&1)?.clone();
    let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    Some((
        Expr::mul(vec![
            Expr::int(-1),
            c0.to_expr(),
            Expr::pow(c1.to_expr(), Expr::int(-1)),
        ]),
        c1,
    ))
}

pub(super) fn v_solve_2x2_rat(m: [[Rat; 2]; 2], b: [Rat; 2]) -> Option<[Rat; 2]> {
    let det = m[0][0]
        .checked_mul(&m[1][1])
        .ok()?
        .checked_sub(&m[0][1].checked_mul(&m[1][0]).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let dx = b[0]
        .checked_mul(&m[1][1])
        .ok()?
        .checked_sub(&m[0][1].checked_mul(&b[1]).ok()?)
        .ok()?;
    let dy = m[0][0]
        .checked_mul(&b[1])
        .ok()?
        .checked_sub(&b[0].checked_mul(&m[1][0]).ok()?)
        .ok()?;
    Some([dx.checked_div(&det).ok()?, dy.checked_div(&det).ok()?])
}
