//! Critical-point completeness for supported non-rational inequalities.

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::rel_parts;
use super::solution::difference_expr;
use super::{exact_eval, interval_scan, rational_eval, sturm};

/// Adds the shape-specific critical points for `problem`.
pub(crate) fn shape_boundaries(problem: &Expr, var: &SymbolId, out: &mut Vec<QuadSurd>) {
    let Some((_, left, right)) = rel_parts(problem) else {
        return;
    };
    if let Some(argument) = interval_scan::sqrt_argument(left) {
        add_roots(right, var, out);
        add_roots(
            &difference_expr(argument, &Expr::pow(right.clone(), Expr::int(2))),
            var,
            out,
        );
        return;
    }
    if let Expr::Func(FuncKind::Abs, args) = left
        && let [argument] = args.as_slice()
    {
        add_roots(&difference_expr(argument, right), var, out);
        add_roots(&Expr::add(vec![argument.clone(), right.clone()]), var, out);
        return;
    }
    if let Expr::Pow(base, exponent) = left
        && exact_eval::constant_positive_non_one(base)
        && let Some(value) = exact_eval::constant_expr_value(right)
        && let Some(base_value) = exact_eval::constant_expr_value(base)
        && let Some(log) = exact_eval::log_value(&value, &base_value)
    {
        add_roots(&difference_expr(exponent, &log.to_expr()), var, out);
        return;
    }
    if let Some((argument, base)) = log_form(left)
        && let Some(value) = exact_eval::constant_expr_value(&Expr::pow(base, right.clone()))
    {
        add_roots(&difference_expr(argument, &value.to_expr()), var, out);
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
        return covered_expr(argument, var, critical)
            && covered_expr(&difference_expr(argument, right), var, critical)
            && covered_expr(
                &Expr::add(vec![argument.clone(), right.clone()]),
                var,
                critical,
            );
    }
    if let Expr::Pow(base, exponent) = left
        && exact_eval::constant_positive_non_one(base)
    {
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
    if !exact_eval::constant_positive_non_one(base) {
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
