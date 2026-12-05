//! M4 classification stubs: detect pending M4 nodes and option conflicts.

use crate::ast::{AnalysisMode, Expr, FuncKind, MathConst, MethodId, Opts, Unsupported};

use super::classifier::{Classification, ProblemKind};
use super::poly_extract;
use super::{combinatorics, complex};

/// Returns the pending M4 topic when `expr` needs an M4 solver.
pub(super) fn pending_topic(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Sum { .. } => Some("m4_pending: series"),
        Expr::Matrix(_) | Expr::Det(_) => Some("m4_pending: matrices"),
        Expr::FuncCall { .. } => Some("m4_pending: ode"),
        Expr::Func(FuncKind::Factorial | FuncKind::Choose | FuncKind::Perm, _) => {
            Some("m4_pending: combinatorics")
        }
        Expr::Func(FuncKind::Re | FuncKind::Im | FuncKind::Conj | FuncKind::Arg, _)
        | Expr::Const(MathConst::I) => Some("m4_pending: complex"),
        Expr::Pow(base, exponent) => pending_topic(base).or_else(|| pending_topic(exponent)),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) | Expr::Func(_, items) => {
            items.iter().find_map(pending_topic)
        }
        Expr::Rel(_, left, right) => pending_topic(left).or_else(|| pending_topic(right)),
        Expr::Deriv { body, .. } => pending_topic(body),
        Expr::Limit { body, point, .. } => pending_topic(body).or_else(|| pending_topic(point)),
        Expr::Integral { body, bounds, .. } => pending_topic(body).or_else(|| {
            bounds
                .as_ref()
                .and_then(|(lower, upper)| pending_topic(lower).or_else(|| pending_topic(upper)))
        }),
        Expr::EvalBar {
            body, lower, upper, ..
        } => pending_topic(body)
            .or_else(|| pending_topic(lower))
            .or_else(|| pending_topic(upper)),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) | Expr::Opaque(_) => None,
    }
}

/// Returns the pending-M4 or conflict error for the selected options.
pub(super) fn options_error(opts: &Opts) -> Option<Unsupported> {
    if let Some(mode) = opts.analysis_mode() {
        if opts.area_mode() {
            return Some(Unsupported::OutOfScope(
                if mode == AnalysisMode::ConicSection {
                    "area_conic_conflict"
                } else {
                    "area_m4_conflict"
                },
            ));
        }
        if opts.deriv_order().is_some() {
            return Some(Unsupported::OutOfScope("deriv_order_m4_conflict"));
        }
        return Some(Unsupported::OutOfScope(match mode {
            AnalysisMode::ConicSection => "m4_pending: conics",
            AnalysisMode::FunctionProperties => "m4_pending: function_analysis",
            AnalysisMode::ComplexPolar => "m4_pending: complex",
        }));
    }
    if opts.allow_complex() {
        return Some(Unsupported::OutOfScope("m4_pending: complex"));
    }
    None
}

/// Runs M4-06 classification first, then falls back to the pending-topic gate.
pub(super) fn classify_or_pending(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<Classification>, Unsupported> {
    if let Some(result) = classify_complex_comb(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::matrix::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::ode::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::series::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::conics::classify(input, opts) {
        return result.map(Some);
    }
    if let Some(result) = super::functions::classify(input, opts) {
        return result.map(Some);
    }
    match pending_or_conflict(input, opts) {
        Some(error) => Err(error),
        None => Ok(None),
    }
}

/// Routes M4-06 complex and combinatorics inputs to their problem kinds.
///
/// Returns `None` when the input belongs to another pipeline.
pub(super) fn classify_complex_comb(
    input: &Expr,
    opts: &Opts,
) -> Option<Result<Classification, Unsupported>> {
    if let Some(method) = opts.method() {
        return forced_method(input, opts, method);
    }
    if opts.analysis_mode() == Some(AnalysisMode::ComplexPolar)
        && complex::contains_complex(input)
        && input.free_symbols().is_empty()
        && !matches!(input, Expr::Rel(_, _, _))
    {
        return Some(Ok(expression_kind(
            input,
            ProblemKind::ComplexComb(MethodId::ComplexPolar),
        )));
    }
    if opts.allow_complex()
        && let Some(classification) = poly_roots_auto(input, opts)
    {
        return Some(Ok(classification));
    }
    if !matches!(input, Expr::Rel(_, _, _)) && input.free_symbols().is_empty() {
        if complex::contains_complex(input) {
            return Some(Ok(expression_kind(
                input,
                ProblemKind::ComplexComb(MethodId::ComplexArith),
            )));
        }
        if combinatorics::contains_comb(input) {
            return Some(Ok(expression_kind(
                input,
                ProblemKind::ComplexComb(MethodId::CombinatoricsEval),
            )));
        }
    }
    None
}

fn forced_method(
    input: &Expr,
    opts: &Opts,
    method: MethodId,
) -> Option<Result<Classification, Unsupported>> {
    match method {
        MethodId::ComplexArith => Some(Ok(expression_kind(
            input,
            ProblemKind::ComplexComb(MethodId::ComplexArith),
        ))),
        MethodId::ComplexPolar => Some(Ok(expression_kind(
            input,
            ProblemKind::ComplexComb(MethodId::ComplexPolar),
        ))),
        MethodId::ComplexPolyRoots => Some(poly_roots_forced(input, opts)),
        MethodId::CombinatoricsEval => Some(Ok(expression_kind(
            input,
            ProblemKind::ComplexComb(MethodId::CombinatoricsEval),
        ))),
        MethodId::BinomialExpansion => Some(Ok(expression_kind(
            input,
            ProblemKind::ComplexComb(MethodId::BinomialExpansion),
        ))),
        _ => None,
    }
}

fn expression_kind(input: &Expr, kind: ProblemKind) -> Classification {
    Classification {
        problem: input.clone(),
        kind,
        target_vars: Vec::new(),
        target: None,
    }
}

/// Infers the polynomial target of a forced complex-roots method.
fn poly_roots_forced(input: &Expr, opts: &Opts) -> Result<Classification, Unsupported> {
    let mismatch = || Unsupported::OutOfScope("method_problem_mismatch");
    let Expr::Rel(crate::ast::RelOp::Eq, _, _) = input else {
        return Err(mismatch());
    };
    let target = opts.target_var().cloned().or_else(|| {
        let symbols = input.free_symbols();
        (symbols.len() == 1)
            .then(|| symbols.into_iter().next())
            .flatten()
    });
    let Some(var) = target else {
        return Err(mismatch());
    };
    Ok(Classification {
        problem: input.clone(),
        kind: ProblemKind::ComplexPolyRoots { var: var.clone() },
        target_vars: vec![var.clone()],
        target: Some(var),
    })
}

/// Auto-detects degree `2..=8` polynomial equations when complex roots apply.
fn poly_roots_auto(input: &Expr, opts: &Opts) -> Option<Classification> {
    let Expr::Rel(crate::ast::RelOp::Eq, _, _) = input else {
        return None;
    };
    let target = opts.target_var().cloned().or_else(|| {
        let symbols = input.free_symbols();
        (symbols.len() == 1)
            .then(|| symbols.into_iter().next())
            .flatten()
    })?;
    let coefficients = poly_extract::polynomial_coefficients(input, &target).ok()??;
    let degree = poly_extract::degree_of(&coefficients);
    if !(2..=8).contains(&degree) {
        return None;
    }
    Some(Classification {
        problem: input.clone(),
        kind: ProblemKind::ComplexPolyRoots {
            var: target.clone(),
        },
        target_vars: vec![target.clone()],
        target: Some(target),
    })
}

/// Old pending-topic gate, now reached only for non-M4-06 inputs.
fn pending_or_conflict(input: &Expr, opts: &Opts) -> Option<Unsupported> {
    if let Some(reason) = pending_topic(input) {
        if opts.area_mode() {
            return Some(Unsupported::OutOfScope("area_m4_conflict"));
        }
        if opts.deriv_order().is_some() {
            return Some(Unsupported::OutOfScope(if reason == "m4_pending: ode" {
                "ode_deriv_order_conflict"
            } else {
                "deriv_order_m4_conflict"
            }));
        }
        return Some(Unsupported::OutOfScope(reason));
    }
    options_error(opts)
}
