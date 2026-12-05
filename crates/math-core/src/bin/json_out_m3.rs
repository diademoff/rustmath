//! M3 calculus JSON serialization and CLI argument helpers.

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, ConditionalBranch, DivergenceKind, Expr, FuncKind, LimitDir, SymbolId, Unsupported,
};
use serde_json::{Value, json};

use crate::json_out::{base_set_name, completeness_name, expr_json, method_name};

/// Maps all M3 trigonometric, hyperbolic, inverse, and sign functions to JSON names.
pub fn func_name_m3(kind: FuncKind) -> &'static str {
    use FuncKind as F;
    match kind {
        F::Sin => "sin",
        F::Cos => "cos",
        F::Tan => "tan",
        F::Cot => "cot",
        F::Sec => "sec",
        F::Csc => "csc",
        F::Asin => "asin",
        F::Acos => "acos",
        F::Atan => "atan",
        F::Acot => "acot",
        F::Asec => "asec",
        F::Acsc => "acsc",
        F::Sinh => "sinh",
        F::Cosh => "cosh",
        F::Tanh => "tanh",
        F::Coth => "coth",
        F::Sech => "sech",
        F::Csch => "csch",
        F::Asinh => "asinh",
        F::Acosh => "acosh",
        F::Atanh => "atanh",
        F::Acoth => "acoth",
        F::Asech => "asech",
        F::Acsch => "acsch",
        F::Sign => "sign",
        _ => "unknown",
    }
}

/// Serializes M3 calculus AST nodes (`Deriv`, `Limit`, `Integral`, `EvalBar`).
pub fn calculus_expr_json(expr: &Expr) -> Value {
    match expr {
        Expr::Deriv { body, var, order } => json!({
            "deriv": {
                "body": expr_json(body),
                "var": var.as_ref().map(|v| v.as_str()),
                "order": order,
            }
        }),
        Expr::Limit {
            body,
            var,
            point,
            dir,
        } => json!({
            "limit": {
                "body": expr_json(body),
                "var": var.as_ref().map(|v| v.as_str()),
                "point": expr_json(point),
                "dir": limit_dir_name(*dir),
            }
        }),
        Expr::Integral { body, var, bounds } => json!({
            "integral": {
                "body": expr_json(body),
                "var": var.as_ref().map(|v| v.as_str()),
                "bounds": bounds.as_ref().map(|(lo, hi)| json!({
                    "lower": expr_json(lo),
                    "upper": expr_json(hi),
                })),
            }
        }),
        Expr::EvalBar {
            body,
            var,
            lower,
            upper,
        } => json!({
            "eval_bar": {
                "body": expr_json(body),
                "var": var.as_ref().map(|v| v.as_str()),
                "lower": expr_json(lower),
                "upper": expr_json(upper),
            }
        }),
        _ => json!({ "unknown": expr.to_string() }),
    }
}

fn limit_dir_name(dir: LimitDir) -> &'static str {
    match dir {
        LimitDir::Both => "both",
        LimitDir::Left => "left",
        LimitDir::Right => "right",
        _ => "unknown",
    }
}

/// Parses `--deriv-order <N>` as an unsigned derivative order.
pub fn parse_deriv_order(raw: &str) -> Result<u8, String> {
    raw.trim()
        .parse::<u8>()
        .map_err(|_| format!("invalid --deriv-order value {raw:?}"))
}

/// Formats `DivergenceKind` for human-readable CLI output.
pub fn divergence_text(kind: DivergenceKind) -> &'static str {
    match kind {
        DivergenceKind::PosInfinity => "+∞",
        DivergenceKind::NegInfinity => "-∞",
        DivergenceKind::DoesNotExist => "does not exist",
        _ => "diverges",
    }
}

/// Formats an [`Answer`] for human-readable CLI output.
pub fn answer_text(answer: &Answer) -> String {
    match answer {
        Answer::Expr(expr) => expr.to_string(),
        Answer::RootSet {
            roots,
            completeness,
        } => {
            let items = roots
                .iter()
                .map(|r| {
                    if r.multiplicity > 1 {
                        format!("{} (multiplicity {})", r.expr, r.multiplicity)
                    } else {
                        r.expr.to_string()
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "{{{items}}} (completeness: {})",
                completeness_name(*completeness)
            )
        }
        Answer::NoSolution { base_set } => {
            format!("no solution in {}", base_set_name(*base_set))
        }
        Answer::Identity(_) => "identity on the active domain".to_owned(),
        Answer::IntervalSet { var, intervals } => format!(
            "{} ∈ {}",
            var,
            intervals
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" ∪ ")
        ),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        } => system_text(assignments, free_vars),
        Answer::Conditional { branches } => branches
            .iter()
            .map(branch_text)
            .collect::<Vec<_>>()
            .join("; "),
        Answer::Antiderivative { expr, constant, .. } => format!("{expr} + {constant}"),
        Answer::Diverges { kind } => divergence_text(*kind).to_owned(),
        other => crate::json_out_m4::answer_text_m4(other).unwrap_or("unknown".to_owned()),
    }
}

fn system_text(assignments: &BTreeMap<SymbolId, Expr>, free_vars: &[SymbolId]) -> String {
    let assigned = assignments
        .iter()
        .map(|(var, value)| format!("{var} = {value}"))
        .collect::<Vec<_>>();
    if free_vars.is_empty() {
        return assigned.join(", ");
    }
    let free = format!(
        "free: {}",
        free_vars
            .iter()
            .map(SymbolId::as_str)
            .collect::<Vec<_>>()
            .join(", ")
    );
    if assigned.is_empty() {
        free
    } else {
        format!("{} ({free})", assigned.join(", "))
    }
}

fn branch_text(branch: &ConditionalBranch) -> String {
    let answer = answer_text(&branch.answer);
    if branch.condition.is_empty() {
        format!("otherwise: {answer}")
    } else {
        format!("if {}: {answer}", branch.condition)
    }
}

/// Formats an [`Unsupported`] error for human-readable CLI output.
pub fn unsupported_text(error: &Unsupported) -> String {
    match error {
        Unsupported::OutOfScope(reason) => format!("out of scope: {reason}"),
        Unsupported::NeedsAssumption { reason, symbols } => {
            let names = symbols
                .iter()
                .map(SymbolId::as_str)
                .collect::<Vec<_>>()
                .join(", ");
            format!("needs assumption: {reason} ({names})")
        }
        Unsupported::StepLimitExceeded { method, limit } => format!(
            "step limit exceeded: {} (limit {limit})",
            method_name(*method)
        ),
        Unsupported::VerificationFailed { rule, failure } => {
            format!("verification failed at {}: {failure:?}", rule.as_str())
        }
        Unsupported::ParseFailure(parse) => format!("parse error: {parse}"),
        _ => "unsupported problem".to_owned(),
    }
}
