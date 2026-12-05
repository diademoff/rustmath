//! Function-analysis asymptote and graph-sample certificates.
//!
//! Every check fails closed: an inexact pole, limit, or sample rejects the
//! claimed analysis.

use crate::ast::{
    Asymptote, AsymptoteKind, Confidence, Expr, FuncKind, MAX_GRAPH_SAMPLES, RelOp, SymbolId,
    VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::num::fixed_eval;
use crate::poly::unipoly::UniPoly;

use super::domain_check::substitute_expr;
use super::m4_support::limit_confidence;
use super::obligations::VerificationContext;
use super::{eval, numeric_eval, rational_eval, sturm, trig_equiv};

pub(super) fn check_asymptotes(
    ctx: &VerificationContext<'_>,
    function: &Expr,
    var: &SymbolId,
    asymptotes: &[Asymptote],
) -> Result<(), VerifyFailure> {
    for asymptote in asymptotes {
        let ok = match asymptote.kind {
            AsymptoteKind::Vertical => vertical_pole(function, var, &asymptote.expr),
            AsymptoteKind::Horizontal => horizontal_asymptote(ctx, function, var, &asymptote.expr),
            AsymptoteKind::Oblique => oblique_asymptote(ctx, function, var, &asymptote.expr),
        };
        if !ok {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    }
    Ok(())
}

fn line_expr(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => {
            if matches!(left.as_ref(), Expr::Symbol(_)) {
                Some(right.as_ref().clone())
            } else if matches!(right.as_ref(), Expr::Symbol(_)) {
                Some(left.as_ref().clone())
            } else {
                None
            }
        }
        other => Some(other.clone()),
    }
}

fn line_value(expr: &Expr, variable: &SymbolId) -> Option<Expr> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => {
            if matches!(left.as_ref(), Expr::Symbol(name) if name == variable) {
                Some(right.as_ref().clone())
            } else if matches!(right.as_ref(), Expr::Symbol(name) if name == variable) {
                Some(left.as_ref().clone())
            } else {
                None
            }
        }
        other => Some(other.clone()),
    }
}

fn vertical_pole(function: &Expr, var: &SymbolId, expr: &Expr) -> bool {
    let Some(point) = line_value(expr, var) else {
        return false;
    };
    rational_pole_at(function, var, &point) || transcendental_pole_at(function, var, &point)
}

fn rational_pole_at(function: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(function, var, point);
    let Some((numer, denom)) = rational_eval::fraction(&at) else {
        return false;
    };
    matches!(const_quad(&denom), Some(zero) if zero.is_zero())
        && matches!(const_quad(&numer), Some(value) if !value.is_zero())
}

fn const_quad(poly: &eval::Polynomial) -> Option<QuadSurd> {
    if poly.is_empty() {
        return Some(QuadSurd::from_rat(&Rat::zero()));
    }
    if poly.len() != 1 {
        return None;
    }
    let (mon, coeff) = poly.iter().next()?;
    if mon.is_empty() {
        Some(coeff.clone())
    } else {
        None
    }
}

fn transcendental_pole_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    match expr {
        Expr::Func(kind, args) => match kind {
            FuncKind::Ln | FuncKind::Log10 => args.len() == 1 && vanishes_at(&args[0], var, point),
            FuncKind::Log => args.len() == 2 && vanishes_at(&args[0], var, point),
            FuncKind::Tan => args.len() == 1 && trig_zero_at(FuncKind::Cos, &args[0], var, point),
            FuncKind::Cot => args.len() == 1 && trig_zero_at(FuncKind::Sin, &args[0], var, point),
            _ => args
                .iter()
                .any(|arg| transcendental_pole_at(arg, var, point)),
        },
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => items
            .iter()
            .any(|item| transcendental_pole_at(item, var, point)),
        Expr::Pow(base, exponent) => {
            transcendental_pole_at(base, var, point) || transcendental_pole_at(exponent, var, point)
        }
        Expr::Rel(_, left, right) => {
            transcendental_pole_at(left, var, point) || transcendental_pole_at(right, var, point)
        }
        _ => false,
    }
}

fn vanishes_at(arg: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(arg, var, point);
    eval::constant_value(&at).is_some_and(|value| value.is_zero())
}

fn trig_zero_at(kind: FuncKind, arg: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let at = substitute_expr(arg, var, point);
    trig_equiv::equivalent(&Expr::func(kind, vec![at]), &Expr::int(0))
}

fn horizontal_asymptote(
    ctx: &VerificationContext<'_>,
    function: &Expr,
    var: &SymbolId,
    expr: &Expr,
) -> bool {
    let Some(value) = line_expr(expr) else {
        return false;
    };
    [Expr::infinity(), Expr::neg_infinity()]
        .into_iter()
        .any(|point| {
            let result = limit_confidence(
                ctx.original_problem,
                function.clone(),
                var,
                point,
                crate::ast::LimitDir::Both,
                &value,
            );
            matches!(result, Some(Confidence::Proved))
        })
}

fn oblique_asymptote(
    ctx: &VerificationContext<'_>,
    function: &Expr,
    var: &SymbolId,
    expr: &Expr,
) -> bool {
    let Some(line) = line_expr(expr) else {
        return false;
    };
    let residual = Expr::add(vec![function.clone(), Expr::mul(vec![Expr::int(-1), line])]);
    [Expr::infinity(), Expr::neg_infinity()]
        .into_iter()
        .any(|point| {
            let result = limit_confidence(
                ctx.original_problem,
                residual.clone(),
                var,
                point,
                crate::ast::LimitDir::Both,
                &Expr::int(0),
            );
            matches!(result, Some(Confidence::Proved))
        })
}

pub(super) fn check_samples(
    function: &Expr,
    var: &SymbolId,
    analysis: &crate::ast::FunctionAnalysis,
) -> Result<(), VerifyFailure> {
    let total: usize = analysis.graph_samples.iter().map(Vec::len).sum();
    if total > MAX_GRAPH_SAMPLES {
        return Err(VerifyFailure::BudgetExceeded("graph_samples"));
    }
    let poles: Vec<i64> = analysis
        .asymptotes
        .iter()
        .filter(|item| item.kind == AsymptoteKind::Vertical)
        .filter_map(|item| line_value(&item.expr, var))
        .filter_map(|point| numeric_eval::numeric_value(&point))
        .filter_map(|value| {
            let scaled = value * fixed_eval::SCALE as f64;
            (scaled.is_finite() && scaled.abs() <= fixed_eval::LIMIT as f64)
                .then_some(scaled.round() as i64)
        })
        .collect();
    let hidden = denominator_poles(function, var);
    for segment in &analysis.graph_samples {
        for pair in segment.windows(2) {
            let (low, high) = (pair[0].0.min(pair[1].0), pair[0].0.max(pair[1].0));
            if poles.iter().any(|pole| *pole > low && *pole < high) {
                return Err(VerifyFailure::FunctionAnalysisMismatch);
            }
            if let Some(denominator) = &hidden
                && span_has_root(denominator, low, high)
            {
                return Err(VerifyFailure::FunctionAnalysisMismatch);
            }
        }
        for (x, y) in segment {
            if x.unsigned_abs() > fixed_eval::LIMIT as u64
                || y.unsigned_abs() > fixed_eval::LIMIT as u64
            {
                return Err(VerifyFailure::FunctionAnalysisMismatch);
            }
            let expected = fixed_eval::eval(function, var, *x)
                .map_err(|_| VerifyFailure::FunctionAnalysisMismatch)?;
            if (i128::from(*y) - i128::from(expected)).abs() > 2 {
                return Err(VerifyFailure::FunctionAnalysisMismatch);
            }
        }
    }
    Ok(())
}

fn denominator_poles(function: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let (_, denom) = rational_eval::fraction(function)?;
    let uni = rational_eval::univariate(&denom, var)?;
    let top = uni.keys().next_back().copied().unwrap_or(0);
    let mut coeffs = vec![Rat::zero(); top as usize + 1];
    for (degree, value) in uni {
        if !value.b().is_zero() {
            return None;
        }
        coeffs[degree as usize] = value.a().clone();
    }
    UniPoly::from_coeffs(coeffs).ok()
}

fn span_has_root(denominator: &UniPoly, low: i64, high: i64) -> bool {
    let (start, end) = (low.min(high), low.max(high));
    if start == end {
        return false;
    }
    let (Some(low_rat), Some(high_rat)) = (fixed_rat(start), fixed_rat(end)) else {
        return false;
    };
    matches!(
        sturm::real_root_count_in(denominator, &low_rat, &high_rat),
        Ok(count) if count > 0
    )
}

fn fixed_rat(sample: i64) -> Option<Rat> {
    Rat::from_i64(sample)
        .checked_div(&Rat::from_i64(fixed_eval::SCALE))
        .ok()
}
