//! M3 classification gate: calculus and trigonometric problems are deferred.

use crate::ast::{Expr, FuncKind, Opts, Unsupported};

/// Returns the M3 out-of-scope error for an input, if it belongs to M3.
pub(super) fn out_of_scope(input: &Expr, opts: &Opts) -> Option<Unsupported> {
    if opts.area_mode() || opts.deriv_order().is_some() {
        return Some(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    if contains_calculus(input) {
        return Some(Unsupported::OutOfScope("calculus_pending_m3"));
    }
    if contains_transcendental(input) {
        return Some(if matches!(input, Expr::Rel(_, _, _)) {
            Unsupported::OutOfScope("mixed_transcendental_equation")
        } else {
            Unsupported::OutOfScope("calculus_pending_m3")
        });
    }
    None
}

fn contains_calculus(expr: &Expr) -> bool {
    match expr {
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            true
        }
        Expr::Pow(base, exponent) => contains_calculus(base) || contains_calculus(exponent),
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            items.iter().any(contains_calculus)
        }
        Expr::Func(_, args) => args.iter().any(contains_calculus),
        Expr::Rel(_, left, right) => contains_calculus(left) || contains_calculus(right),
        _ => false,
    }
}

fn contains_transcendental(expr: &Expr) -> bool {
    match expr {
        Expr::Func(kind, _) if is_transcendental(*kind) => true,
        Expr::Pow(base, exponent) => {
            contains_transcendental(base) || contains_transcendental(exponent)
        }
        Expr::Mul(items) | Expr::Add(items) | Expr::System(items) => {
            items.iter().any(contains_transcendental)
        }
        Expr::Func(_, args) => args.iter().any(contains_transcendental),
        Expr::Rel(_, left, right) => {
            contains_transcendental(left) || contains_transcendental(right)
        }
        _ => false,
    }
}

fn is_transcendental(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
            | FuncKind::Asin
            | FuncKind::Acos
            | FuncKind::Atan
            | FuncKind::Acot
            | FuncKind::Asec
            | FuncKind::Acsc
            | FuncKind::Sinh
            | FuncKind::Cosh
            | FuncKind::Tanh
            | FuncKind::Coth
            | FuncKind::Sech
            | FuncKind::Csch
            | FuncKind::Asinh
            | FuncKind::Acosh
            | FuncKind::Atanh
            | FuncKind::Acoth
            | FuncKind::Asech
            | FuncKind::Acsch
            | FuncKind::Sign
    )
}
