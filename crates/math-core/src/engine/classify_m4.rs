//! M4 classification stubs: detect pending M4 nodes and option conflicts.

use crate::ast::{AnalysisMode, Expr, FuncKind, MathConst, Opts, Unsupported};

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

/// Combines node detection with the option conflict matrix.
pub(super) fn pending_or_conflict(input: &Expr, opts: &Opts) -> Option<Unsupported> {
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
