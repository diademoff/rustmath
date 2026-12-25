//! Factored linear root-completeness helpers for `filter_cert`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, RelOp, Root, Step, SymbolId};
use crate::canon::surd::QuadSurd;

use super::domain_filter::rel_parts;
use super::{eval, exact_eval, exp_subst_eval};

pub(super) fn factored_surd_linear_complete(
    step: &Step,
    var: &SymbolId,
    roots: &[Root],
    discarded: &[Expr],
) -> bool {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return false;
    };
    let mut expected = Vec::new();
    if matches!(left, Expr::Symbol(s) if s == var)
        && let Some(v) = exact_eval::constant_expr_value(right)
    {
        expected.push(v);
    } else if matches!(right, Expr::Int(v) if v.is_zero()) {
        let factors = match left {
            Expr::Mul(xs) => xs.as_slice(),
            other => core::slice::from_ref(other),
        };
        for f in factors {
            let Some(v) = linear_surd_root(f, var) else {
                return false;
            };
            if !expected.contains(&v) {
                expected.push(v);
            }
        }
    } else {
        return false;
    }
    if expected.is_empty() {
        return false;
    }
    let found: Vec<QuadSurd> = roots
        .iter()
        .map(|r| &r.expr)
        .chain(discarded.iter())
        .filter_map(exact_eval::constant_expr_value)
        .collect();
    expected.iter().all(|e| found.contains(e))
}

fn linear_surd_root(factor: &Expr, var: &SymbolId) -> Option<QuadSurd> {
    let Expr::Add(items) = factor else {
        return None;
    };
    let (mut has_x, mut neg_const) = (false, None);
    for item in items {
        if matches!(item, Expr::Symbol(s) if s == var) && !has_x {
            has_x = true;
        } else if !item.free_symbols().contains(var) && neg_const.is_none() {
            let v = exact_eval::constant_expr_value(item)?;
            neg_const = Some(
                QuadSurd::from_rat(&crate::num::Rat::zero())
                    .checked_sub(&v)
                    .ok()?,
            );
        } else {
            return None;
        }
    }
    has_x.then_some(neg_const?)
}

pub(super) fn factored_const_linear_complete(
    step: &Step,
    var: &SymbolId,
    roots: &[Root],
    discarded: &[Expr],
) -> bool {
    let Some((RelOp::Eq, left, right)) = rel_parts(&step.before) else {
        return false;
    };
    let mut expected: Vec<Expr> = Vec::new();
    if matches!(left, Expr::Symbol(s) if s == var) && !right.free_symbols().contains(var) {
        expected.push(right.clone());
    } else if matches!(right, Expr::Int(v) if v.is_zero()) {
        let factors = match left {
            Expr::Mul(xs) => xs.as_slice(),
            other => core::slice::from_ref(other),
        };
        for f in factors {
            let Some(c) = linear_const_root(f, var) else {
                return false;
            };
            expected.push(c);
        }
    } else {
        return false;
    }
    if expected.is_empty() {
        return false;
    }
    let found: Vec<&Expr> = roots
        .iter()
        .map(|r| &r.expr)
        .chain(discarded.iter())
        .collect();
    expected.iter().all(|e| {
        found.iter().any(|f| {
            eval::eval_diff_is_zero(e, f) || exp_subst_eval::substituted_exp_surd_equal(e, f)
        })
    })
}

fn linear_const_root(factor: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Add(items) = factor else {
        return None;
    };
    let (mut has_x, mut neg_const) = (false, None);
    for item in items {
        if matches!(item, Expr::Symbol(s) if s == var) && !has_x {
            has_x = true;
        } else if !item.free_symbols().contains(var) && neg_const.is_none() {
            neg_const = Some(negate_clean(item));
        } else {
            return None;
        }
    }
    has_x.then_some(neg_const?)
}

fn negate_clean(expr: &Expr) -> Expr {
    if let Expr::Mul(items) = expr
        && let [Expr::Int(n), rest @ ..] = items.as_slice()
        && n.to_i64() == Some(-1)
    {
        return match rest {
            [] => Expr::int(1),
            [only] => only.clone(),
            _ => Expr::mul(rest.to_vec()),
        };
    }
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}
