//! Deterministic JSON rendering for the `math-core` headless CLI.
//!
//! This module belongs to the binary only: the `math-core` library stays free
//! of CLI formatting and serialization concerns.
use math_core::ParseError;
use math_core::ast::{
    AlternativeSolution, Answer, BaseSet, Completeness, Confidence, Constraint, Domain, Expr,
    MethodId, Obligation, Report, Solution, Step, Unsupported, VerifyFailure,
};
use serde_json::{Value, json};

pub const EXIT_OK: u8 = 0;
pub const EXIT_USAGE: u8 = 1;
pub const EXIT_UNSUPPORTED: u8 = 2;
pub const EXIT_VERIFICATION: u8 = 3;

pub fn method_name(method: MethodId) -> &'static str {
    match method {
        MethodId::ArithmeticStandard => "arithmetic_standard",
        MethodId::LinearStandard => "linear_standard",
        MethodId::QuadraticFormula => "quadratic_formula",
        MethodId::QuadraticFactoring => "quadratic_factoring",
        _ => "unknown",
    }
}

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

pub fn obligation_name(obligation: &Obligation) -> &'static str {
    match obligation {
        Obligation::ExprIdentity => "expr_identity",
        Obligation::EqAddSub => "eq_add_sub",
        Obligation::EqScale { .. } => "eq_scale",
        Obligation::Substitution => "substitution",
        Obligation::RootIsolation { .. } => "root_isolation",
        Obligation::NoSolutionProof => "no_solution_proof",
        Obligation::IdentityProof => "identity_proof",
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
        Expr::Opaque(node) => json!({ "opaque": node.to_string() }),
        _ => json!({ "unknown": expr.to_string() }),
    }
}

fn literal_name(value: math_core::ast::MathConst) -> &'static str {
    match value {
        math_core::ast::MathConst::Pi => "pi",
        math_core::ast::MathConst::E => "e",
        math_core::ast::MathConst::I => "i",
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
        _ => "unknown",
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

fn constraint_json(constraint: &Constraint) -> Value {
    match constraint {
        Constraint::NonZero(expr) => json!({ "kind": "nonzero", "expr": expr_json(expr) }),
        Constraint::NonNegative(expr) => json!({ "kind": "nonnegative", "expr": expr_json(expr) }),
        Constraint::Positive(expr) => json!({ "kind": "positive", "expr": expr_json(expr) }),
        _ => json!({ "kind": "unknown" }),
    }
}

pub fn answer_json(answer: &Answer) -> Value {
    match answer {
        Answer::Expr(expr) => json!({ "kind": "expr", "expr": expr_json(expr) }),
        Answer::RootSet {
            roots,
            completeness,
        } => json!({
            "kind": "root_set",
            "roots": roots.iter().map(|root| json!({
                "expr": expr_json(&root.expr),
                "multiplicity": root.multiplicity,
            })).collect::<Vec<_>>(),
            "completeness": completeness_name(*completeness),
        }),
        Answer::NoSolution { base_set } => json!({
            "kind": "no_solution", "base_set": base_set_name(*base_set)
        }),
        Answer::Identity(domain) => json!({ "kind": "identity", "domain": domain_json(domain) }),
        _ => json!({ "kind": "unknown" }),
    }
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
        _ => json!({ "kind": obligation_name(obligation) }),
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
    json!({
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
    })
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
    json!({
        "input": input,
        "verified": report.passed(),
        "step_reports": step_reports,
        "cross_step_failures": failures,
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

pub fn failure_json(failure: &VerifyFailure) -> Value {
    match failure {
        VerifyFailure::NonZeroResidual => json!({ "kind": "non_zero_residual" }),
        VerifyFailure::MissingDomainGuard(constraint) => json!({
            "kind": "missing_domain_guard", "constraint": constraint_json(constraint)
        }),
        VerifyFailure::FactorNotProvablyNonZero(expr) => json!({
            "kind": "factor_not_provably_nonzero", "expr": expr_json(expr)
        }),
        VerifyFailure::InvalidRoot(expr) => {
            json!({ "kind": "invalid_root", "expr": expr_json(expr) })
        }
        VerifyFailure::VietaMismatch => json!({ "kind": "vieta_mismatch" }),
        VerifyFailure::StepChainBroken { index } => json!({
            "kind": "step_chain_broken", "index": index
        }),
        VerifyFailure::OpaqueNotVerifiable => json!({ "kind": "opaque_not_verifiable" }),
        VerifyFailure::NoSolutionUnproved => json!({ "kind": "no_solution_unproved" }),
        VerifyFailure::IdentityUnproved => json!({ "kind": "identity_unproved" }),
        _ => json!({ "kind": "unknown" }),
    }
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
