//! Recursive derivative node expansion and exact real/abs folding helpers
//! for `deriv_eval_v43`.

#![forbid(unsafe_code)]

use crate::ast::{
    BaseSet, Constraint, Expr, FuncKind, MAX_DERIV_ORDER, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::verify::domain_check_const;

use super::super::eval_point::eval_closed_real;
use super::super::limits_helpers::substitute;

const MAX_DEPTH: usize = 48;
const MAX_DERIVS: usize = 12;

/// True when `expr` contains any `Expr::Deriv` node anywhere.
pub(crate) fn has_any_deriv(expr: &Expr) -> bool {
    matches!(expr, Expr::Deriv { .. }) || expr.any_child(has_any_deriv)
}

/// True when `expr` contains `eval_where(Deriv(..), ..)`.
pub(super) fn has_eval_where_deriv(expr: &Expr) -> bool {
    if let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = expr
        && name.as_str() == "eval_where"
        && args.len() == 2
        && matches!(args[0], Expr::Deriv { .. })
    {
        return true;
    }
    expr.any_child(has_eval_where_deriv)
}

/// Recursively expands every `eval_where(Deriv, x = a)` and bare `Deriv`.
pub(super) fn expand_nodes(
    expr: &Expr,
    depth: usize,
    count: &mut usize,
) -> Result<Option<Expr>, Unsupported> {
    if depth > MAX_DEPTH || *count > MAX_DERIVS {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } if name.as_str() == "eval_where"
            && args.len() == 2
            && matches!(args[0], Expr::Deriv { .. }) =>
        {
            *count += 1;
            expand_eval_where_deriv(&args[0], &args[1])
        }
        Expr::Deriv {
            body,
            var: Some(x),
            order,
        } => {
            *count += 1;
            expand_bare_deriv(body, x, *order)
        }
        Expr::Add(xs) => expand_vec(xs, next, count).map(|o| o.map(Expr::add)),
        Expr::Mul(xs) => expand_vec(xs, next, count).map(|o| o.map(Expr::mul)),
        Expr::System(xs) => expand_vec(xs, next, count).map(|o| o.map(Expr::system)),
        Expr::Func(k, xs) => expand_vec(xs, next, count).map(|o| o.map(|v| Expr::func(*k, v))),
        Expr::Pow(b, e) => expand_pair(b, e, next, count, Expr::pow),
        Expr::Rel(op, l, r) => expand_pair(l, r, next, count, |a, b| Expr::rel(*op, a, b)),
        Expr::FuncCall { name, order, args } => expand_vec(args, next, count)
            .map(|o| o.map(|v| Expr::func_call(name.clone(), *order, v))),
        other => Ok(Some(other.clone())),
    }
}

fn expand_pair(
    a: &Expr,
    b: &Expr,
    next: usize,
    count: &mut usize,
    build: impl FnOnce(Expr, Expr) -> Expr,
) -> Result<Option<Expr>, Unsupported> {
    let Some(na) = expand_nodes(a, next, count)? else {
        return Ok(None);
    };
    let Some(nb) = expand_nodes(b, next, count)? else {
        return Ok(None);
    };
    Ok(Some(build(na, nb)))
}

fn expand_vec(
    xs: &[Expr],
    next: usize,
    count: &mut usize,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    let mut out = Vec::with_capacity(xs.len());
    for item in xs {
        let Some(expanded) = expand_nodes(item, next, count)? else {
            return Ok(None);
        };
        out.push(expanded);
    }
    Ok(Some(out))
}

fn expand_bare_deriv(body: &Expr, x: &SymbolId, order: u8) -> Result<Option<Expr>, Unsupported> {
    if order == 0
        || order > MAX_DERIV_ORDER
        || matches!(body, Expr::Symbol(_))
        || has_any_deriv(body)
        || !body.free_symbols().contains(x)
    {
        return Ok(None);
    }
    differentiate_n_canon(body, x, order).map(Some)
}

/// Evaluates `eval_where(Deriv(body, x, order), x = point)`.
pub(super) fn expand_eval_where_deriv(
    deriv_node: &Expr,
    cond: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let Expr::Deriv { body, var, order } = deriv_node else {
        return Ok(None);
    };
    if *order == 0 || *order > MAX_DERIV_ORDER || has_any_deriv(body) {
        return Ok(None);
    }
    let Some((assign_var, point)) = parse_single_assign(cond) else {
        return Ok(None);
    };
    if var.as_ref().is_some_and(|v| v != &assign_var) {
        return Ok(None);
    }
    let d = differentiate_n_canon(body, &assign_var, *order)?;
    let raw = substitute(&d, &assign_var, &point);
    if point.free_symbols().is_empty() && raw.free_symbols().is_empty() {
        let body_at = substitute(body, &assign_var, &point);
        if domain_check_const::reject_unsatisfiable_const(&body_at, BaseSet::Real).is_err() {
            return Ok(None);
        }
        let evaluated = eval_closed_real(&canon(&raw)?, 0)?;
        let simplified = canon(&evaluated)?;
        if domain_check_const::reject_unsatisfiable_const(&simplified, BaseSet::Real).is_err() {
            return Ok(None);
        }
        return Ok(Some(simplified));
    }
    Ok(Some(canon(&raw)?))
}

fn differentiate_n_canon(body: &Expr, var: &SymbolId, order: u8) -> Result<Expr, Unsupported> {
    let mut cur = body.clone();
    for _ in 0..order {
        let (d, _guards): (Expr, Vec<Constraint>) =
            super::super::deriv_rules::differentiate(&cur, var)?;
        cur = canon(&d)?;
    }
    Ok(cur)
}

fn parse_single_assign(cond: &Expr) -> Option<(SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = cond else {
        return None;
    };
    if let Expr::Symbol(s) = l.as_ref()
        && !r.free_symbols().contains(s)
    {
        return Some((s.clone(), r.as_ref().clone()));
    }
    if let Expr::Symbol(s) = r.as_ref()
        && !l.free_symbols().contains(s)
    {
        return Some((s.clone(), l.as_ref().clone()));
    }
    None
}

/// Evaluates `abs`, special trig values, surds, and closed real arithmetic.
pub(crate) fn eval_closed_with_abs(expr: &Expr) -> Result<Expr, Unsupported> {
    let c = canon(expr)?;
    let r = eval_closed_real(&c, 0)?;
    let folded = fold_closed_abs(&r, 0)?;
    let out = canon(&folded)?;
    if out.free_symbols().is_empty()
        && let Some(surd) = QuadSurd::try_from_expr(&out)?
    {
        return Ok(surd.to_expr());
    }
    Ok(out)
}

fn fold_closed_abs(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > MAX_DEPTH {
        return Ok(expr.clone());
    }
    let next = depth + 1;
    match expr {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = fold_closed_abs(&args[0], next)?;
            if let Some(surd) = QuadSurd::try_from_expr(&inner)?
                && let Ok(ord) = surd.sign_real()
            {
                return Ok(if ord.is_lt() {
                    canon(&Expr::mul(vec![Expr::int(-1), surd.to_expr()]))?
                } else {
                    surd.to_expr()
                });
            }
            Ok(Expr::func(FuncKind::Abs, vec![inner]))
        }
        Expr::Add(xs) => fold_vec(xs, next, Expr::add),
        Expr::Mul(xs) => fold_vec(xs, next, Expr::mul),
        Expr::Pow(b, e) => Ok(Expr::pow(
            fold_closed_abs(b, next)?,
            fold_closed_abs(e, next)?,
        )),
        Expr::Func(k, xs) => fold_vec(xs, next, |v| Expr::func(*k, v)),
        other => Ok(other.clone()),
    }
}

fn fold_vec(
    xs: &[Expr],
    next: usize,
    build: impl FnOnce(Vec<Expr>) -> Expr,
) -> Result<Expr, Unsupported> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(fold_closed_abs(x, next)?);
    }
    Ok(build(out))
}
