//! Critical-point completeness for supported non-rational inequalities.

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;
use core::cmp::Ordering;

use super::interval_scan::rel_parts;
use super::solution::difference_expr;
use super::{exact_eval, interval_scan, rational_eval, sturm};

/// Adds the shape-specific critical points for `problem`.
pub(crate) fn shape_boundaries(problem: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    let Some((_, left, right)) = rel_parts(problem) else {
        return;
    };
    if !shape_boundaries_pair(left, right, var, out) {
        let _ = shape_boundaries_pair(right, left, var, out);
    }
}

fn shape_boundaries_pair(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    out: &mut Vec<QuadSurd>,
) -> bool {
    if let Some(exprs) = nested_abs_exprs(left, right, var) {
        for expr in exprs {
            add_roots(&expr, var, out);
        }
        return true;
    }
    if let Some(argument) = interval_scan::sqrt_argument(left) {
        add_roots(right, var, out);
        add_roots(
            &difference_expr(argument, &Expr::pow(right.clone(), Expr::int(2))),
            var,
            out,
        );
        return true;
    }
    if let Expr::Func(FuncKind::Abs, args) = left
        && let [argument] = args.as_slice()
    {
        if let Expr::Func(FuncKind::Abs, inner) = right
            && let [other] = inner.as_slice()
        {
            add_roots(&difference_expr(argument, other), var, out);
            add_roots(&Expr::add(vec![argument.clone(), other.clone()]), var, out);
        } else {
            add_roots(&difference_expr(argument, right), var, out);
            add_roots(&Expr::add(vec![argument.clone(), right.clone()]), var, out);
        }
        return true;
    }
    if let Expr::Pow(base, exponent) = left
        && exact_eval::constant_positive_non_one(base)
        && let Some(value) = exact_eval::constant_expr_value(right)
        && let Some(base_value) = exact_eval::constant_expr_value(base)
        && let Some(log) = exact_eval::log_value(&value, &base_value)
    {
        add_roots(&difference_expr(exponent, &log.to_expr()), var, out);
        return true;
    }
    if let Some((argument, base)) = log_form(left)
        && let Some(value) = exact_eval::constant_expr_value(&Expr::pow(base, right.clone()))
    {
        add_roots(&difference_expr(argument, &value.to_expr()), var, out);
        return true;
    }
    false
}

fn nested_abs_exprs(left: &Expr, right: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let Expr::Func(FuncKind::Abs, args) = left else {
        return None;
    };
    let [argument] = args.as_slice() else {
        return None;
    };
    if UniPoly::from_expr(argument, var).ok().flatten().is_some() {
        return None;
    }
    let (inner, offset) = abs_offset(argument)?;
    UniPoly::from_expr(inner, var).ok().flatten()?;
    let bound = exact_eval::constant_rational(right)?;
    let mut exprs = vec![inner.clone()];
    for radius in [
        bound.checked_sub(&offset).ok()?,
        bound.neg_val().checked_sub(&offset).ok()?,
    ] {
        if radius.is_negative() {
            continue;
        }
        let value = rat_to_expr(&radius);
        exprs.push(difference_expr(inner, &value));
        exprs.push(Expr::add(vec![inner.clone(), value]));
    }
    Some(exprs)
}

fn abs_offset(argument: &Expr) -> Option<(&Expr, Rat)> {
    if let Expr::Func(FuncKind::Abs, args) = argument
        && let [inner] = args.as_slice()
    {
        return Some((inner, Rat::zero()));
    }
    let Expr::Add(items) = argument else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    for (candidate, offset) in [(first, second), (second, first)] {
        if let Expr::Func(FuncKind::Abs, args) = candidate
            && let [inner] = args.as_slice()
            && let Some(value) = exact_eval::constant_rational(offset)
        {
            return Some((inner, value));
        }
    }
    None
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn log_form(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Ln, args) => args
            .first()
            .map(|argument| (argument, Expr::Const(MathConst::E))),
        Expr::Func(FuncKind::Log10, args) => args.first().map(|argument| (argument, Expr::int(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], args[1].clone())),
        _ => None,
    }
}

pub(crate) fn add_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    let Some(poly) = UniPoly::from_expr(expr, var).ok().flatten() else {
        return;
    };
    if let Some(roots) = interval_scan::roots_of(&poly) {
        out.extend(roots);
    }
}

/// Verifies that `critical` covers every real root needed by the problem shape.
pub(crate) fn root_complete(problem: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    if let Some((numer, denom)) = rational_eval::univariate_fraction(left, right, var) {
        return poly_roots_covered(&numer, critical) && poly_roots_covered(&denom, critical);
    }
    if is_rational_expr(left) && is_rational_expr(right) {
        return false;
    }
    shape_complete(problem, var, critical)
}

fn is_rational_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(items) | Expr::Mul(items) => items.iter().all(is_rational_expr),
        Expr::Pow(base, exponent) => {
            is_rational_expr(base)
                && matches!(exponent.as_ref(), Expr::Int(value) if value.to_i64().is_some())
        }
        _ => false,
    }
}

fn shape_complete(problem: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    let Some((_, left, right)) = rel_parts(problem) else {
        return false;
    };
    shape_complete_pair(left, right, var, critical)
        || shape_complete_pair(right, left, var, critical)
}

fn shape_complete_pair(left: &Expr, right: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    if let Some(exprs) = nested_abs_exprs(left, right, var) {
        return exprs.iter().all(|expr| covered_expr(expr, var, critical));
    }
    if let Some(argument) = interval_scan::sqrt_argument(left) {
        return covered_expr(argument, var, critical)
            && covered_expr(right, var, critical)
            && covered_expr(
                &difference_expr(argument, &Expr::pow(right.clone(), Expr::int(2))),
                var,
                critical,
            );
    }
    if let Expr::Func(FuncKind::Abs, args) = left
        && let [argument] = args.as_slice()
    {
        if let Expr::Func(FuncKind::Abs, inner) = right
            && let [other] = inner.as_slice()
        {
            return covered_expr(argument, var, critical)
                && covered_expr(other, var, critical)
                && covered_expr(&difference_expr(argument, other), var, critical)
                && covered_expr(
                    &Expr::add(vec![argument.clone(), other.clone()]),
                    var,
                    critical,
                );
        }
        return covered_expr(argument, var, critical)
            && covered_expr(&difference_expr(argument, right), var, critical)
            && covered_expr(
                &Expr::add(vec![argument.clone(), right.clone()]),
                var,
                critical,
            );
    }
    if let Expr::Pow(base, exponent) = left
        && exact_eval::valid_exp_base(base)
    {
        if let Some(value) = exact_eval::constant_expr_value(right)
            && value.sign_real().ok() != Some(core::cmp::Ordering::Greater)
        {
            return true;
        }
        return exp_complete(base, exponent, right, var, critical);
    }
    if let Some((argument, base)) = log_form(left) {
        return log_complete(argument, &base, right, var, critical);
    }
    false
}

fn exp_complete(
    base: &Expr,
    exponent: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    let Some(value) = exact_eval::constant_expr_value(right) else {
        return false;
    };
    let Some(base_value) = exact_eval::constant_expr_value(base) else {
        return false;
    };
    let Some(log) = exact_eval::log_value(&value, &base_value) else {
        return false;
    };
    let shifted = difference_expr(exponent, &log.to_expr());
    let Ok(Some(poly)) = UniPoly::from_expr(&shifted, var) else {
        return false;
    };
    if poly.degree().is_none_or(|degree| degree > 2) {
        return false;
    }
    poly_roots_covered(&poly, critical)
}

fn log_complete(
    argument: &Expr,
    base: &Expr,
    right: &Expr,
    var: &SymbolId,
    critical: &[QuadSurd],
) -> bool {
    if !exact_eval::valid_exp_base(base) {
        return false;
    }
    let Some(value) = exact_eval::constant_expr_value(&Expr::pow(base.clone(), right.clone()))
    else {
        return false;
    };
    covered_expr(argument, var, critical)
        && covered_expr(&difference_expr(argument, &value.to_expr()), var, critical)
}

fn covered_expr(expr: &Expr, var: &SymbolId, critical: &[QuadSurd]) -> bool {
    let Ok(Some(poly)) = UniPoly::from_expr(expr, var) else {
        return false;
    };
    poly_roots_covered(&poly, critical)
}

fn poly_roots_covered(poly: &UniPoly, critical: &[QuadSurd]) -> bool {
    let Ok(count) = sturm::real_root_count(poly) else {
        return false;
    };
    let matched = critical
        .iter()
        .filter(|point| poly_zero_at(poly, point))
        .count();
    count == matched
}

fn poly_zero_at(poly: &UniPoly, point: &QuadSurd) -> bool {
    poly.eval_surd(point).is_ok_and(|value| value.is_zero())
}

/// Exact sign of `left - right` at `point` for exponential and log shapes.
pub(crate) fn transcendental_sign(
    problem: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Option<Ordering> {
    let (_, left, right) = rel_parts(problem)?;
    shape_sign(left, right, var, point)
        .or_else(|| shape_sign(right, left, var, point).map(Ordering::reverse))
}

fn shape_sign(left: &Expr, right: &Expr, var: &SymbolId, point: &QuadSurd) -> Option<Ordering> {
    let one = QuadSurd::from_rat(&Rat::one());
    match left {
        Expr::Pow(base, exponent)
            if exact_eval::valid_exp_base(base) && exponent.free_symbols().contains(var) =>
        {
            let value = exact_eval::eval_at_point(right, var, point)?;
            if value.sign_real().ok()? != Ordering::Greater {
                return Some(Ordering::Greater);
            }
            let radix = exact_eval::constant_expr_value(base)?;
            let log = exact_eval::log_value(&value, &radix)?;
            let exponent_value = exact_eval::eval_at_point(exponent, var, point)?;
            let difference = exponent_value.checked_sub(&log).ok()?;
            let relation = difference.sign_real().ok()?;
            let base = radix.checked_sub(&one).ok()?.sign_real().ok()?;
            Some(if base == Ordering::Greater {
                relation
            } else {
                relation.reverse()
            })
        }
        Expr::Func(FuncKind::Ln | FuncKind::Log10 | FuncKind::Log, _) => {
            let (argument, base) = log_form(left)?;
            if !exact_eval::valid_exp_base(&base) {
                return None;
            }
            let base_order = if base == Expr::Const(MathConst::E) {
                Ordering::Greater
            } else {
                let radix = exact_eval::constant_expr_value(&base)?;
                radix.checked_sub(&one).ok()?.sign_real().ok()?
            };
            let argument_value = exact_eval::eval_at_point(argument, var, point)?;
            if argument_value.sign_real().ok()? != Ordering::Greater {
                return None;
            }
            let bound = exact_eval::constant_expr_value(&Expr::pow(base, right.clone()))?;
            let difference = argument_value.checked_sub(&bound).ok()?;
            let relation = difference.sign_real().ok()?;
            Some(if base_order == Ordering::Greater {
                relation
            } else {
                relation.reverse()
            })
        }
        _ => None,
    }
}
