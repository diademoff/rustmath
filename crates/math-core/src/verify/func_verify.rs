//! Independent M4 function-analysis certificates: intercepts, parity,
//! extrema, inflection points, and deterministic graph samples.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Confidence, Expr, ExtremumKind, Parity, RelOp, Step, SymbolId, VerifyFailure,
};

use super::domain_check::substitute_expr;
use super::func_verify_samples::{check_asymptotes, check_samples};
use super::m4_support::{gate, sign_of};
use super::obligations::VerificationContext;
use super::{diff, domain_check, eval};

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for the `FunctionAnalysisCheck` obligation.
pub(super) fn check_func_analysis(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    gate(func(ctx, step), step)
}

fn func(ctx: &VerificationContext<'_>, _step: &Step) -> Check {
    let analysis = match ctx.answer {
        Some(Answer::FunctionAnalysis(value)) => value,
        _ => return Err(VerifyFailure::FunctionAnalysisMismatch),
    };
    let function =
        function_expr(ctx.original_problem).ok_or(VerifyFailure::FunctionAnalysisMismatch)?;
    let var = analysis.var.clone();
    check_domain_constraints(&function, analysis)?;
    check_intercepts(&function, &var, analysis)?;
    check_parity(&function, &var, analysis.parity)?;
    let derivative = diff::differentiate(&function, &var)
        .map_err(|_| VerifyFailure::FunctionAnalysisMismatch)?;
    let second = diff::differentiate(&derivative, &var)
        .map_err(|_| VerifyFailure::FunctionAnalysisMismatch)?;
    check_points(&derivative, &var, &analysis.critical_points)?;
    check_points(&second, &var, &analysis.inflection_points)?;
    check_extrema(
        &function,
        &var,
        &derivative,
        &second,
        analysis.extrema.as_slice(),
    )?;
    check_asymptotes(ctx, &function, &var, analysis.asymptotes.as_slice())?;
    check_samples(&function, &var, analysis)?;
    Ok(Confidence::Proved)
}

fn function_expr(problem: &Expr) -> Option<Expr> {
    match problem {
        Expr::Rel(RelOp::Eq, left, right) => {
            if matches!(left.as_ref(), Expr::Symbol(_))
                && !matches!(right.as_ref(), Expr::Symbol(_))
            {
                Some(right.as_ref().clone())
            } else if matches!(right.as_ref(), Expr::Symbol(_))
                && !matches!(left.as_ref(), Expr::Symbol(_))
            {
                Some(left.as_ref().clone())
            } else {
                None
            }
        }
        other => Some(other.clone()),
    }
}

fn check_domain_constraints(
    function: &Expr,
    analysis: &crate::ast::FunctionAnalysis,
) -> Result<(), VerifyFailure> {
    domain_check::check_domain(&analysis.domain, function, function)
}

fn check_intercepts(
    function: &Expr,
    var: &SymbolId,
    analysis: &crate::ast::FunctionAnalysis,
) -> Result<(), VerifyFailure> {
    for intercept in &analysis.x_intercepts {
        if !value_is(function, var, intercept, &Expr::int(0)) {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    }
    let at_zero = substitute_expr(function, var, &Expr::int(0));
    let value = eval::constant_value(&at_zero);
    match (analysis.y_intercept.as_ref(), value) {
        (Some(claimed), Some(actual)) => {
            if eval::constant_value(claimed) != Some(actual) {
                return Err(VerifyFailure::FunctionAnalysisMismatch);
            }
        }
        (None, None) => {}
        _ => return Err(VerifyFailure::FunctionAnalysisMismatch),
    }
    Ok(())
}

fn value_is(function: &Expr, var: &SymbolId, point: &Expr, target: &Expr) -> bool {
    let value = substitute_expr(function, var, point);
    matches!(eval::constant_value(&value), Some(coefficient) if coefficient.is_zero() && target == &Expr::int(0))
        || eval::equivalent(&value, target)
}

fn negate(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

fn check_parity(function: &Expr, var: &SymbolId, parity: Parity) -> Result<(), VerifyFailure> {
    let reflected = substitute_expr(function, var, &negate(&Expr::Symbol(var.clone())));
    let even = eval::equivalent(&reflected, function);
    let odd = eval::equivalent(&reflected, &negate(function));
    let ok = match parity {
        Parity::Even => even,
        Parity::Odd => odd,
        Parity::Neither => !even && !odd,
    };
    if ok {
        Ok(())
    } else {
        Err(VerifyFailure::FunctionAnalysisMismatch)
    }
}

fn check_points(derivative: &Expr, var: &SymbolId, points: &[Expr]) -> Result<(), VerifyFailure> {
    for point in points {
        if !value_is(derivative, var, point, &Expr::int(0)) {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    }
    Ok(())
}

fn check_extrema(
    function: &Expr,
    var: &SymbolId,
    first: &Expr,
    second: &Expr,
    extrema: &[crate::ast::Extremum],
) -> Result<(), VerifyFailure> {
    for extremum in extrema {
        if !value_is(first, var, &extremum.x, &Expr::int(0)) {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
        if !value_is(function, var, &extremum.x, &extremum.y) {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
        let curvature = substitute_expr(second, var, &extremum.x);
        let sign = sign_of(&curvature);
        let ok = match extremum.kind {
            ExtremumKind::LocalMin => {
                sign == Some(Ordering::Greater)
                    || (sign == Some(Ordering::Equal) && sign_change(first, var, &extremum.x, true))
            }
            ExtremumKind::LocalMax => {
                sign == Some(Ordering::Less)
                    || (sign == Some(Ordering::Equal)
                        && sign_change(first, var, &extremum.x, false))
            }
        };
        if !ok {
            return Err(VerifyFailure::FunctionAnalysisMismatch);
        }
    }
    Ok(())
}

fn sign_change(first: &Expr, var: &SymbolId, point: &Expr, minimum: bool) -> bool {
    let left = Expr::add(vec![
        point.clone(),
        Expr::mul(vec![Expr::int(-1), Expr::int(1)]),
    ]);
    let right = Expr::add(vec![point.clone(), Expr::int(1)]);
    let left = sign_of(&substitute_expr(first, var, &left));
    let right = sign_of(&substitute_expr(first, var, &right));
    if minimum {
        matches!(left, Some(Ordering::Less)) && matches!(right, Some(Ordering::Greater))
    } else {
        matches!(left, Some(Ordering::Greater)) && matches!(right, Some(Ordering::Less))
    }
}
