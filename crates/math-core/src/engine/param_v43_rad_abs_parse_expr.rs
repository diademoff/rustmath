//! Predicate and `RadAbsExpr` parsers plus variable substitution and rational-to-Expr conversion.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ir::{BiPoly, Pred, RadAbsExpr, RelAtom};

const MAX_DEPTH: usize = 64;

/// Flattens chained relations `a <= b <= c` into atomic `(op, lhs, rhs)` pairs.
pub(super) fn flatten_chained_rel(expr: &Expr, out: &mut Vec<(RelOp, Expr, Expr)>) {
    let Expr::Rel(op, l, r) = expr else {
        return;
    };
    match (l.as_ref(), r.as_ref()) {
        (_, Expr::Rel(op2, mid, hi)) => {
            out.push((*op, l.as_ref().clone(), mid.as_ref().clone()));
            flatten_chained_rel(
                &Expr::rel(*op2, mid.as_ref().clone(), hi.as_ref().clone()),
                out,
            );
        }
        (Expr::Rel(op1, lo, mid), _) => {
            flatten_chained_rel(
                &Expr::rel(*op1, lo.as_ref().clone(), mid.as_ref().clone()),
                out,
            );
            out.push((*op, mid.as_ref().clone(), r.as_ref().clone()));
        }
        _ => out.push((*op, l.as_ref().clone(), r.as_ref().clone())),
    }
}

/// Parses a boolean predicate in `(x, param)`.
pub(super) fn parse_pred(
    expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<Pred> {
    if depth > MAX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::System(items) => parse_pred_list(items, x, param, next).map(Pred::And),
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } => parse_pred_call(name.as_str(), args, x, param, next),
        Expr::Rel(..) => parse_pred_rel(expr, x, param, next),
        _ => None,
    }
}

fn parse_pred_list(
    items: &[Expr],
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<Vec<Pred>> {
    let mut ps = Vec::with_capacity(items.len());
    for it in items {
        ps.push(parse_pred(it, x, param, depth)?);
    }
    Some(ps)
}

fn parse_pred_call(
    name: &str,
    args: &[Expr],
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<Pred> {
    match name {
        "and_rel" => parse_pred_list(args, x, param, depth).map(Pred::And),
        "or_rel" => parse_pred_list(args, x, param, depth).map(Pred::Or),
        "implies_rel" if args.len() == 2 => Some(Pred::Implies(
            Box::new(parse_pred(&args[0], x, param, depth)?),
            Box::new(parse_pred(&args[1], x, param, depth)?),
        )),
        "iff_rel" if args.len() == 2 => Some(Pred::Iff(
            Box::new(parse_pred(&args[0], x, param, depth)?),
            Box::new(parse_pred(&args[1], x, param, depth)?),
        )),
        _ => None,
    }
}

fn parse_pred_rel(expr: &Expr, x: &SymbolId, param: &SymbolId, depth: usize) -> Option<Pred> {
    let mut parts = Vec::new();
    flatten_chained_rel(expr, &mut parts);
    let mut atoms = Vec::with_capacity(parts.len());
    for (op, l, r) in parts {
        atoms.push(Pred::Atom(RelAtom {
            op,
            lhs: parse_rad_abs_expr(&l, x, param, depth)?,
            rhs: parse_rad_abs_expr(&r, x, param, depth)?,
        }));
    }
    match atoms.len() {
        0 => None,
        1 => atoms.pop(),
        _ => Some(Pred::And(atoms)),
    }
}

/// Parses an algebraic/radical/abs expression in `(x, param)` into `RadAbsExpr`.
pub(super) fn parse_rad_abs_expr(
    expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<RadAbsExpr> {
    if depth > MAX_DEPTH {
        return None;
    }
    if let Ok(Some(mp)) = MultiPoly::from_expr(expr)
        && let Some(bp) = BiPoly::from_multi(&mp, x, param)
    {
        return Some(RadAbsExpr::Poly(bp));
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => Some(RadAbsExpr::Abs(Box::new(
            parse_rad_abs_expr(&args[0], x, param, next)?,
        ))),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(RadAbsExpr::Sqrt(Box::new(
            parse_rad_abs_expr(&args[0], x, param, next)?,
        ))),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && args[0] == Expr::int(2) => Some(
            RadAbsExpr::Sqrt(Box::new(parse_rad_abs_expr(&args[1], x, param, next)?)),
        ),
        Expr::Add(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.push(parse_rad_abs_expr(it, x, param, next)?);
            }
            Some(RadAbsExpr::Add(out))
        }
        Expr::Mul(items) => parse_mul_div(items, x, param, next),
        Expr::Pow(base, exp) => parse_pow_expr(base, exp, x, param, next),
        _ => None,
    }
}

fn parse_mul_div(
    items: &[Expr],
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<RadAbsExpr> {
    let mut num = Vec::new();
    let mut den = Vec::new();
    for it in items {
        if let Expr::Pow(base, exp) = it
            && let Some(n) = as_neg_int(exp)
        {
            let b = parse_rad_abs_expr(base, x, param, depth)?;
            for _ in 0..n {
                den.push(b.clone());
            }
            continue;
        }
        if let Expr::Pow(base, exp) = it
            && is_neg_half(exp)
        {
            den.push(RadAbsExpr::Sqrt(Box::new(parse_rad_abs_expr(
                base, x, param, depth,
            )?)));
            continue;
        }
        num.push(parse_rad_abs_expr(it, x, param, depth)?);
    }
    let n_expr = match num.len() {
        0 => RadAbsExpr::Poly(BiPoly::one()),
        1 => num.remove(0),
        _ => RadAbsExpr::Mul(num),
    };
    if den.is_empty() {
        return Some(n_expr);
    }
    let d_expr = if den.len() == 1 {
        den.remove(0)
    } else {
        RadAbsExpr::Mul(den)
    };
    Some(RadAbsExpr::Div(Box::new(n_expr), Box::new(d_expr)))
}

fn parse_pow_expr(
    base: &Expr,
    exp: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    depth: usize,
) -> Option<RadAbsExpr> {
    if let Expr::Rat(r) = exp
        && r.numer().is_one()
        && r.denom().to_i64() == Some(2)
    {
        return Some(RadAbsExpr::Sqrt(Box::new(parse_rad_abs_expr(
            base, x, param, depth,
        )?)));
    }
    if is_neg_half(exp) {
        let sq = RadAbsExpr::Sqrt(Box::new(parse_rad_abs_expr(base, x, param, depth)?));
        return Some(RadAbsExpr::Div(
            Box::new(RadAbsExpr::Poly(BiPoly::one())),
            Box::new(sq),
        ));
    }
    if let Some(n) = as_neg_int(exp) {
        let b = parse_rad_abs_expr(base, x, param, depth)?;
        let den = if n == 1 {
            b
        } else {
            RadAbsExpr::Mul(vec![b; n])
        };
        return Some(RadAbsExpr::Div(
            Box::new(RadAbsExpr::Poly(BiPoly::one())),
            Box::new(den),
        ));
    }
    let Expr::Int(v) = exp else {
        return None;
    };
    let k = usize::try_from(v.to_i64()?).ok()?;
    if k > 4 {
        return None;
    }
    if k == 0 {
        return Some(RadAbsExpr::Poly(BiPoly::one()));
    }
    let b = parse_rad_abs_expr(base, x, param, depth)?;
    Some(if k == 1 {
        b
    } else {
        RadAbsExpr::Mul(vec![b; k])
    })
}

fn is_neg_half(expr: &Expr) -> bool {
    matches!(expr, Expr::Rat(r) if r.numer().to_i64() == Some(-1) && r.denom().to_i64() == Some(2))
}

fn as_neg_int(expr: &Expr) -> Option<usize> {
    let Expr::Int(v) = expr else {
        return None;
    };
    let n = v.to_i64()?;
    (-4..0)
        .contains(&n)
        .then(|| usize::try_from(-n).ok())
        .flatten()
}

/// Recursively substitutes `var -> repl` in `expr`, including inside `FuncCall`.
pub(super) fn substitute_var(expr: &Expr, var: &SymbolId, repl: &Expr, depth: usize) -> Expr {
    if depth > MAX_DEPTH {
        return expr.clone();
    }
    let next = depth + 1;
    let map_vec = |v: &[Expr]| {
        v.iter()
            .map(|c| substitute_var(c, var, repl, next))
            .collect()
    };
    match expr {
        Expr::Symbol(s) if s == var => repl.clone(),
        Expr::Add(v) => Expr::add(map_vec(v)),
        Expr::Mul(v) => Expr::mul(map_vec(v)),
        Expr::Pow(a, b) => Expr::pow(
            substitute_var(a, var, repl, next),
            substitute_var(b, var, repl, next),
        ),
        Expr::Func(k, v) => Expr::func(*k, map_vec(v)),
        Expr::FuncCall { name, order, args } => {
            Expr::func_call(name.clone(), *order, map_vec(args))
        }
        Expr::Rel(op, a, b) => Expr::rel(
            *op,
            substitute_var(a, var, repl, next),
            substitute_var(b, var, repl, next),
        ),
        Expr::System(v) => Expr::system(map_vec(v)),
        _ => expr.clone(),
    }
}

/// Converts a `Rat` into a canonical `Expr`.
pub(super) fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}
