//! Deterministic JSON rendering for the `math-core` headless CLI.
//!
//! This module belongs to the binary only: the `math-core` library stays free
//! of CLI formatting and serialization concerns. M2 answer shapes live in
//! `json_out_m2`.
use math_core::ParseError;
use math_core::ast::{
    AlternativeSolution, BaseSet, BranchReport, Completeness, Confidence, Domain, Expr, Obligation,
    Report, Solution, Step, Unsupported,
};
use serde_json::{Value, json};

pub use crate::json_out_m2::{
    answer_json, constraint_json, failure_json, method_name, obligation_name,
};

pub const EXIT_OK: u8 = 0;
pub const EXIT_USAGE: u8 = 1;
pub const EXIT_UNSUPPORTED: u8 = 2;
pub const EXIT_VERIFICATION: u8 = 3;

pub fn base_set_name(base_set: BaseSet) -> &'static str {
    match base_set {
        BaseSet::Real => "real",
        BaseSet::Complex => "complex",
        BaseSet::Integer => "integer",
        _ => "unknown",
    }
}

pub fn completeness_name(completeness: Completeness) -> &'static str {
    match completeness {
        Completeness::Complete => "complete",
        Completeness::SoundOnly => "sound_only",
        _ => "unknown",
    }
}

pub fn confidence_name(confidence: Confidence) -> &'static str {
    match confidence {
        Confidence::Proved => "proved",
        Confidence::Numeric => "numeric",
        _ => "unknown",
    }
}

pub fn render(value: &Value) -> String {
    serde_json::to_string_pretty(value).unwrap_or_else(|_| "{}".to_owned())
}

pub fn expr_json(expr: &Expr) -> Value {
    match expr {
        Expr::Int(value) => json!({ "int": value.to_string() }),
        Expr::Rat(value) => json!({
            "rat": { "num": value.numer().to_string(), "den": value.denom().to_string() }
        }),
        Expr::Const(value) => json!({ "const": literal_name(*value) }),
        Expr::Symbol(value) => json!({ "symbol": value.as_str() }),
        Expr::Pow(base, exponent) => json!({
            "pow": { "base": expr_json(base), "exp": expr_json(exponent) }
        }),
        Expr::Mul(items) => json!({ "mul": items.iter().map(expr_json).collect::<Vec<_>>() }),
        Expr::Add(items) => json!({ "add": items.iter().map(expr_json).collect::<Vec<_>>() }),
        Expr::Func(kind, args) => json!({
            "func": { "kind": func_name(*kind), "args": args.iter().map(expr_json).collect::<Vec<_>>() }
        }),
        Expr::Rel(op, left, right) => json!({
            "rel": { "op": op.as_str(), "lhs": expr_json(left), "rhs": expr_json(right) }
        }),
        Expr::System(items) => json!({
            "system": items.iter().map(expr_json).collect::<Vec<_>>()
        }),
        Expr::Opaque(node) => json!({ "opaque": node.to_string() }),
        Expr::Deriv { .. } | Expr::Limit { .. } | Expr::Integral { .. } | Expr::EvalBar { .. } => {
            crate::json_out_m3::calculus_expr_json(expr)
        }
        Expr::Sum { .. } | Expr::Matrix(_) | Expr::Det(_) | Expr::FuncCall { .. } => {
            crate::json_out_m4::expr_json_m4(expr).unwrap_or(json!({ "unknown": expr.to_string() }))
        }
        _ => json!({ "unknown": expr.to_string() }),
    }
}

fn literal_name(value: math_core::ast::MathConst) -> &'static str {
    match value {
        math_core::ast::MathConst::Pi => "pi",
        math_core::ast::MathConst::E => "e",
        math_core::ast::MathConst::I => "i",
        math_core::ast::MathConst::Infinity => "inf",
        _ => "unknown",
    }
}

fn func_name(value: math_core::ast::FuncKind) -> &'static str {
    use math_core::ast::FuncKind as F;
    match value {
        F::Sqrt => "sqrt",
        F::Abs => "abs",
        F::Root => "root",
        F::Ln => "ln",
        F::Log10 => "log10",
        F::Log => "log",
        other => {
            let name = crate::json_out_m3::func_name_m3(other);
            if name == "unknown" {
                crate::json_out_m4::func_name_m4(other)
            } else {
                name
            }
        }
    }
}

pub fn domain_json(domain: &Domain) -> Value {
    let constraints = domain
        .constraints
        .iter()
        .map(constraint_json)
        .collect::<Vec<_>>();
    json!({ "base_set": base_set_name(domain.base_set), "constraints": constraints })
}

pub fn step_json(index: usize, step: &Step, verify_ok: Option<bool>) -> Value {
    json!({
        "index": index,
        "rule": step.rule.as_str(),
        "before": step.before.to_string(),
        "after": step.after.to_string(),
        "obligation": obligation_json(&step.obligation),
        "confidence": confidence_name(step.confidence),
        "verify_ok": verify_ok.unwrap_or(false),
        "args": step.args.iter().map(expr_json).collect::<Vec<_>>(),
    })
}

fn obligation_json(obligation: &Obligation) -> Value {
    match obligation {
        Obligation::EqScale { factor } => {
            json!({ "kind": "eq_scale", "factor": expr_json(factor) })
        }
        Obligation::RootIsolation { degree } => {
            json!({ "kind": "root_isolation", "degree": degree })
        }
        _ => crate::json_out_m2::obligation_json(obligation),
    }
}

fn steps_json(steps: &[Step], report: &Report, offset: usize) -> Value {
    let rendered = steps
        .iter()
        .enumerate()
        .map(|(index, step)| {
            let ok = report
                .step_reports
                .get(offset + index)
                .map(|entry| entry.failure.is_none());
            step_json(index, step, ok)
        })
        .collect();
    Value::Array(rendered)
}

pub fn solution_json(solution: &Solution, report: &Report, input: &str) -> Value {
    let plan = solution
        .steps
        .iter()
        .map(|step| step.rule.as_str())
        .collect::<Vec<_>>();
    let mut offset = solution.steps.len();
    let mut alternatives = Vec::with_capacity(solution.alternatives.len());
    for alternative in &solution.alternatives {
        alternatives.push(alternative_json(alternative, report, offset));
        offset += alternative.steps.len();
    }
    let mut payload = json!({
        "status": if report.passed() { "solved" } else { "verification_failed" },
        "input": input,
        "problem": solution.problem.to_string(),
        "method": method_name(solution.method),
        "plan": plan,
        "steps": steps_json(&solution.steps, report, 0),
        "answer": answer_json(&solution.answer),
        "alternatives": alternatives,
        "domain": domain_json(&solution.domain),
        "verified": report.passed(),
    });
    if report.overall_confidence() == Some(Confidence::Numeric) {
        payload["confidence"] = json!(confidence_name(Confidence::Numeric));
    }
    add_branch_reports(&mut payload, report);
    payload
}

fn alternative_json(alternative: &AlternativeSolution, report: &Report, offset: usize) -> Value {
    json!({
        "method": method_name(alternative.method),
        "steps": steps_json(&alternative.steps, report, offset),
        "answer": answer_json(&alternative.answer),
        "domain": domain_json(&alternative.domain),
        "confidence": confidence_name(alternative.confidence),
    })
}

pub fn report_json(report: &Report, input: &str) -> Value {
    let step_reports = report
        .step_reports
        .iter()
        .map(step_report_json)
        .collect::<Vec<_>>();
    let failures = report
        .cross_step_failures
        .iter()
        .map(failure_json)
        .collect::<Vec<_>>();
    let mut payload = json!({
        "input": input,
        "verified": report.passed(),
        "step_reports": step_reports,
        "cross_step_failures": failures,
    });
    if report.overall_confidence() == Some(Confidence::Numeric) {
        payload["confidence"] = json!("numeric");
    }
    add_branch_reports(&mut payload, report);
    payload
}

fn add_branch_reports(payload: &mut Value, report: &Report) {
    if !report.branch_reports.is_empty() {
        payload["branch_reports"] = Value::Array(
            report
                .branch_reports
                .iter()
                .map(branch_report_json)
                .collect(),
        );
    }
}

fn branch_report_json(report: &BranchReport) -> Value {
    let steps = report
        .step_reports
        .iter()
        .map(|step| {
            json!({
                "step_index": step.step_index,
                "rule": step.rule.as_str(),
                "confidence": step.confidence.map(confidence_name),
                "failure": step.failure.as_ref().map(failure_json),
            })
        })
        .collect::<Vec<_>>();
    json!({
        "branch_index": report.branch_index,
        "step_reports": steps,
        "cross_step_failures": report.cross_step_failures.iter().map(failure_json).collect::<Vec<_>>(),
    })
}

fn step_report_json(entry: &math_core::ast::StepReport) -> Value {
    json!({
        "step_index": entry.step_index,
        "rule": entry.rule.as_str(),
        "confidence": entry.confidence.map(confidence_name),
        "failure": entry.failure.as_ref().map(failure_json),
    })
}

pub fn parse_error_json(input: &str, error: &ParseError) -> Value {
    json!({
        "status": "parse_error",
        "input": input,
        "error": {
            "kind": "parse_error",
            "code": error.code,
            "byte_offset": error.byte_offset,
            "message": error.message,
        },
        "verified": false,
    })
}

pub fn usage_error_json(message: &str) -> Value {
    json!({
        "status": "usage_error",
        "error": { "kind": "usage_error", "message": message },
        "verified": false,
    })
}

pub fn unsupported_json(input: &str, error: &Unsupported) -> (Value, u8) {
    match error {
        Unsupported::ParseFailure(parse) => (parse_error_json(input, parse), EXIT_USAGE),
        Unsupported::VerificationFailed { rule, failure } => (
            json!({
                "status": "verification_failed",
                "input": input,
                "error": {
                    "kind": "verification_failed",
                    "rule": rule.as_str(),
                    "failure": failure_json(failure),
                },
                "verified": false,
            }),
            EXIT_VERIFICATION,
        ),
        Unsupported::OutOfScope(reason) => (
            unsupported_payload(input, json!({ "kind": "out_of_scope", "reason": reason })),
            EXIT_UNSUPPORTED,
        ),
        Unsupported::NeedsAssumption { reason, symbols } => (
            unsupported_payload(
                input,
                json!({
                    "kind": "needs_assumption",
                    "reason": reason,
                    "symbols": symbols.iter().map(|symbol| symbol.as_str()).collect::<Vec<_>>(),
                }),
            ),
            EXIT_UNSUPPORTED,
        ),
        Unsupported::StepLimitExceeded { method, limit } => (
            unsupported_payload(
                input,
                json!({
                    "kind": "step_limit_exceeded",
                    "method": method_name(*method),
                    "limit": limit,
                }),
            ),
            EXIT_UNSUPPORTED,
        ),
        _ => (
            unsupported_payload(input, json!({ "kind": "unknown" })),
            EXIT_UNSUPPORTED,
        ),
    }
}

fn unsupported_payload(input: &str, error: Value) -> Value {
    json!({ "status": "unsupported", "input": input, "error": error, "verified": false })
}
