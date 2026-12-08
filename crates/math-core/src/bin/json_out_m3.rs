//! M3 calculus JSON serialization and CLI argument helpers.

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, ConditionalBranch, DivergenceKind, Expr, FuncKind, IntegralSubst, LimitDir,
    LimitStepKind, Obligation, SymbolId, Unsupported,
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
#[allow(clippy::too_many_lines)]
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
        Answer::PeriodicSet { var, families, .. } => format!(
            "{} = {}",
            var,
            families
                .iter()
                .map(|family| format!("{} + {}*{}", family.base, family.period, family.param))
                .collect::<Vec<_>>()
                .join(" or ")
        ),
        Answer::PeriodicIntervalSet { var, intervals } => format!(
            "{} ∈ {}",
            var,
            intervals
                .iter()
                .map(|interval| {
                    let lower = format!(
                        "{}{} + {}*{}",
                        if interval.lower_closed { "[" } else { "(" },
                        interval.lower,
                        interval.period,
                        interval.param
                    );
                    let upper = format!(
                        "{} + {}*{}{}",
                        interval.upper,
                        interval.period,
                        interval.param,
                        if interval.upper_closed { "]" } else { ")" }
                    );
                    format!("{lower}, {upper}")
                })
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

/// Names the compositional M3 step obligations; `None` for other obligations.
pub fn obligation_name_m3(obligation: &Obligation) -> Option<&'static str> {
    Some(match obligation {
        Obligation::TrigIdentity => "trig_identity",
        Obligation::DerivStep => "deriv_step",
        Obligation::IntegralStep { .. } => "integral_step",
        Obligation::AntiderivativeBackSubst { .. } => "antiderivative_back_subst",
        Obligation::LimitStep { .. } => "limit_step",
        Obligation::FtcEvalBar => "ftc_eval_bar",
        _ => return None,
    })
}

/// Serializes the compositional M3 step obligation payloads.
pub fn obligation_json_m3(obligation: &Obligation) -> Option<Value> {
    Some(match obligation {
        Obligation::IntegralStep { subst } => json!({
            "kind": "integral_step",
            "subst": subst.as_ref().map(integral_subst_json),
        }),
        Obligation::AntiderivativeBackSubst { var, expr } => json!({
            "kind": "antiderivative_back_subst",
            "var": var.as_str(),
            "expr": expr_json(expr),
        }),
        Obligation::LimitStep { kind } => json!({
            "kind": "limit_step",
            "step": limit_step_name(kind),
        }),
        _ => return None,
    })
}

fn integral_subst_json(subst: &IntegralSubst) -> Value {
    match subst {
        IntegralSubst::Forward { var, expr } => json!({
            "direction": "forward",
            "var": var.as_str(),
            "expr": expr_json(expr),
        }),
        IntegralSubst::Backward { var, expr } => json!({
            "direction": "backward",
            "var": var.as_str(),
            "expr": expr_json(expr),
        }),
        _ => json!({ "direction": "unknown" }),
    }
}

fn limit_step_name(kind: &LimitStepKind) -> &'static str {
    match kind {
        LimitStepKind::Algebraic => "algebraic",
        LimitStepKind::LHopital => "lhopital",
        LimitStepKind::Subst { .. } => "subst",
        LimitStepKind::ExpLogLift => "exp_log_lift",
        _ => "unknown",
    }
}

/// Serializes an M4 `OdeStep` obligation with full expression payloads.
pub fn ode_step_json(
    dependent: &SymbolId,
    independent: &SymbolId,
    kind: &math_core::ast::OdeStepKind,
) -> Value {
    use math_core::ast::OdeStepKind as K;
    let mut map = serde_json::Map::new();
    map.insert("kind".to_owned(), json!("ode_step"));
    map.insert("dependent".to_owned(), json!(dependent.as_str()));
    map.insert("independent".to_owned(), json!(independent.as_str()));
    map.insert("step".to_owned(), json!(kind.as_str()));
    match kind {
        K::Algebraic { scale } => {
            map.insert("scale".to_owned(), json!(scale.as_ref().map(expr_json)));
        }
        K::IntegratingFactor { mu } => {
            map.insert("mu".to_owned(), expr_json(mu));
        }
        K::Separate { divisor } => {
            map.insert("divisor".to_owned(), expr_json(divisor));
        }
        K::CharPolyHomogeneous { y_h } => {
            map.insert("y_h".to_owned(), expr_json(y_h));
        }
        K::Superposition { y_h, y_p } => {
            map.insert("y_h".to_owned(), expr_json(y_h));
            map.insert("y_p".to_owned(), expr_json(y_p));
        }
        K::IntegrateBothSides | K::ExpLift | _ => {}
    }
    Value::Object(map)
}
