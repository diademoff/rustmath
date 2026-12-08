//! M2 answer and report rendering for the headless CLI.

use std::collections::BTreeMap;

use math_core::ast::{
    AlternativeReport, Answer, Bound, ConditionalBranch, Confidence, Constraint, Endpoint, Expr,
    InjectiveKind, Interval, MatrixStepKind, MethodId, Obligation, Report, StepReport, SymbolId,
    VerifyFailure,
};
use serde_json::{Value, json};

use crate::json_out::{add_branch_reports, branch_report_json, confidence_name};

pub fn method_name(method: MethodId) -> &'static str {
    method.as_str()
}

pub fn parse_method(name: &str) -> Result<MethodId, String> {
    MethodId::from_str_name(name).ok_or_else(|| format!("unknown method {name:?}"))
}

#[rustfmt::skip]
pub fn obligation_name(obligation: &Obligation) -> &'static str {
    match obligation {
        Obligation::ExprIdentity => "expr_identity", Obligation::EqAddSub => "eq_add_sub",
        Obligation::EqScale { .. } => "eq_scale", Obligation::Substitution => "substitution",
        Obligation::RootIsolation { .. } => "root_isolation",
        Obligation::NoSolutionProof => "no_solution_proof",
        Obligation::IdentityProof => "identity_proof",
        Obligation::InequalityPreserved { .. } => "inequality_preserved",
        Obligation::ImplicationStep => "implication_step",
        Obligation::ApplyInjective { .. } => "apply_injective",
        Obligation::DomainFilter { .. } => "domain_filter",
        Obligation::IntervalSignProof => "interval_sign_proof",
        Obligation::ParametricCaseSplit => "parametric_case_split",
        Obligation::SystemEquivStep => "system_equiv_step",
        Obligation::SystemSubstitution => "system_substitution",
        Obligation::MatrixStep { .. } => "matrix_step",
        Obligation::DerivativeCheck => "derivative_check",
        Obligation::AntiderivativeCheck => "antiderivative_check",
        Obligation::LimitCheck => "limit_check",
        Obligation::DefiniteIntegralCheck => "definite_integral_check",
        Obligation::AreaCheck => "area_check",
        Obligation::NumberTheoryCheck => "number_theory_check",
        Obligation::NonlinearSystemProof => "nonlinear_system_proof",
        other => crate::json_out_m3::obligation_name_m3(other)
            .unwrap_or_else(|| crate::json_out_m4::obligation_name_m4(other)),
    }
}

pub fn obligation_json(obligation: &Obligation) -> Value {
    match obligation {
        Obligation::InequalityPreserved { scale, flipped } => json!({
            "kind": "inequality_preserved",
            "scale": scale.as_ref().map(crate::json_out::expr_json),
            "flipped": flipped,
        }),
        Obligation::ApplyInjective { kind } => json!({
            "kind": "apply_injective",
            "injective": injective_name(*kind),
        }),
        Obligation::DomainFilter { discarded } => json!({
            "kind": "domain_filter",
            "discarded": discarded.iter().map(crate::json_out::expr_json).collect::<Vec<_>>(),
        }),
        Obligation::MatrixStep { kind } => json!({
            "kind": "matrix_step",
            "step": matrix_step_name(*kind),
        }),
        Obligation::NumberTheoryCheck => json!({ "kind": "number_theory_check" }),
        other => crate::json_out_m3::obligation_json_m3(other)
            .or_else(|| crate::json_out_m4::obligation_json_m4(other))
            .unwrap_or(json!({ "kind": obligation_name(obligation) })),
    }
}

pub fn constraint_json(constraint: &Constraint) -> Value {
    match constraint {
        Constraint::NonZero(expr) => {
            json!({ "kind": "nonzero", "expr": crate::json_out::expr_json(expr) })
        }
        Constraint::NonNegative(expr) => {
            json!({ "kind": "nonnegative", "expr": crate::json_out::expr_json(expr) })
        }
        Constraint::Positive(expr) => {
            json!({ "kind": "positive", "expr": crate::json_out::expr_json(expr) })
        }
        Constraint::Negative(expr) => {
            json!({ "kind": "negative", "expr": crate::json_out::expr_json(expr) })
        }
        Constraint::Zero(expr) => {
            json!({ "kind": "zero", "expr": crate::json_out::expr_json(expr) })
        }
        _ => json!({ "kind": "unknown" }),
    }
}

#[allow(clippy::too_many_lines)]
pub fn answer_json(answer: &Answer) -> Value {
    match answer {
        Answer::Expr(expr) => json!({ "kind": "expr", "expr": crate::json_out::expr_json(expr) }),
        Answer::RootSet {
            roots,
            completeness,
        } => json!({
            "kind": "root_set",
            "roots": root_json(roots),
            "completeness": crate::json_out::completeness_name(*completeness),
        }),
        Answer::NoSolution { base_set } => json!({
            "kind": "no_solution", "base_set": crate::json_out::base_set_name(*base_set),
        }),
        Answer::Identity(domain) => json!({
            "kind": "identity", "domain": crate::json_out::domain_json(domain),
        }),
        Answer::IntervalSet { var, intervals } => json!({
            "kind": "interval_set",
            "var": var.as_str(),
            "intervals": intervals.iter().map(interval_json).collect::<Vec<_>>(),
        }),
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness,
        } => json!({
            "kind": "system_solution",
            "assignments": assignment_json(assignments),
            "free_vars": free_vars.iter().map(SymbolId::as_str).collect::<Vec<_>>(),
            "completeness": crate::json_out::completeness_name(*completeness),
        }),
        Answer::Conditional { branches } => json!({
            "kind": "conditional",
            "branches": branches.iter().map(branch_json).collect::<Vec<_>>(),
        }),
        Answer::Antiderivative {
            expr,
            var,
            constant,
        } => json!({
            "kind": "antiderivative",
            "expr": crate::json_out::expr_json(expr),
            "var": var.as_str(),
            "constant": constant.as_str(),
        }),
        Answer::Diverges { kind } => json!({
            "kind": "diverges",
            "divergence": divergence_name(*kind),
        }),
        Answer::PeriodicSet { var, families, .. } => json!({
            "kind": "periodic_set",
            "var": var.as_str(),
            "families": families.iter().map(|family| json!({
                "base": crate::json_out::expr_json(&family.base),
                "period": crate::json_out::expr_json(&family.period),
                "param": family.param.as_str(),
            })).collect::<Vec<_>>(),
        }),
        Answer::PeriodicIntervalSet { var, intervals } => json!({
            "kind": "periodic_interval_set",
            "var": var.as_str(),
            "intervals": intervals.iter().map(|interval| json!({
                "lower": crate::json_out::expr_json(&interval.lower),
                "upper": crate::json_out::expr_json(&interval.upper),
                "lower_closed": interval.lower_closed,
                "upper_closed": interval.upper_closed,
                "period": crate::json_out::expr_json(&interval.period),
                "param": interval.param.as_str(),
            })).collect::<Vec<_>>(),
        }),
        Answer::SolutionTuples { vars, tuples, .. } => json!({
            "kind": "solution_tuples",
            "vars": vars.iter().map(SymbolId::as_str).collect::<Vec<_>>(),
            "tuples": tuples.iter().map(assignment_json).collect::<Vec<_>>(),
        }),
        other => crate::json_out_m4::answer_json_m4(other).unwrap_or(json!({ "kind": "unknown" })),
    }
}

fn root_json(roots: &[math_core::ast::Root]) -> Vec<Value> {
    roots
        .iter()
        .map(|root| {
            json!({
                "expr": crate::json_out::expr_json(&root.expr),
                "multiplicity": root.multiplicity,
            })
        })
        .collect()
}

fn assignment_json(assignments: &BTreeMap<SymbolId, Expr>) -> Vec<Value> {
    assignments
        .iter()
        .map(|(var, value)| {
            json!({ "var": var.as_str(), "value": crate::json_out::expr_json(value) })
        })
        .collect()
}

fn branch_json(branch: &ConditionalBranch) -> Value {
    let guards = branch
        .condition
        .guards()
        .iter()
        .map(|guard| {
            json!({
                "op": guard.op().as_str(),
                "lhs": crate::json_out::expr_json(guard.lhs()),
            })
        })
        .collect::<Vec<_>>();
    json!({
        "condition": branch.condition.to_string(),
        "guards": guards,
        "answer": answer_json(&branch.answer),
        "domain": crate::json_out::domain_json(&branch.domain),
        "confidence": crate::json_out::confidence_name(branch.confidence),
    })
}

fn interval_json(interval: &Interval) -> Value {
    json!({
        "lower": bound_json(interval.lower()),
        "upper": bound_json(interval.upper()),
        "display": interval.to_string(),
    })
}

fn bound_json(bound: &Bound) -> Value {
    let mut value = match bound.endpoint() {
        Endpoint::NegInf => json!({ "kind": "neg_inf" }),
        Endpoint::PosInf => json!({ "kind": "pos_inf" }),
        Endpoint::Finite(expr) => {
            json!({ "kind": "finite", "value": crate::json_out::expr_json(expr) })
        }
        _ => json!({ "kind": "unknown" }),
    };
    value["inclusive"] = json!(bound.is_inclusive());
    value
}

#[rustfmt::skip]
pub fn failure_json(failure: &VerifyFailure) -> Value {
    match failure {
        VerifyFailure::NonZeroResidual => json!({ "kind": "non_zero_residual" }),
        VerifyFailure::MissingDomainGuard(constraint) => json!({ "kind": "missing_domain_guard", "constraint": constraint_json(constraint) }),
        VerifyFailure::FactorNotProvablyNonZero(expr) => json!({ "kind": "factor_not_provably_nonzero", "expr": crate::json_out::expr_json(expr) }),
        VerifyFailure::InvalidRoot(expr) => json!({ "kind": "invalid_root", "expr": crate::json_out::expr_json(expr) }),
        VerifyFailure::VietaMismatch => json!({ "kind": "vieta_mismatch" }),
        VerifyFailure::StepChainBroken { index } => json!({ "kind": "step_chain_broken", "index": index }),
        VerifyFailure::NoOpTransform => json!({ "kind": "no_op_transform" }),
        VerifyFailure::InvalidConclusion => json!({ "kind": "invalid_conclusion" }),
        VerifyFailure::OpaqueNotVerifiable => json!({ "kind": "opaque_not_verifiable" }),
        VerifyFailure::NoSolutionUnproved => json!({ "kind": "no_solution_unproved" }),
        VerifyFailure::IdentityUnproved => json!({ "kind": "identity_unproved" }),
        VerifyFailure::InequalityDirectionInvalid => json!({ "kind": "inequality_direction_invalid" }),
        VerifyFailure::IntervalSignMismatch => json!({ "kind": "interval_sign_mismatch" }),
        VerifyFailure::UnfilteredImplication => json!({ "kind": "unfiltered_implication" }),
        VerifyFailure::ExtraneousRootKept(expr) => json!({ "kind": "extraneous_root_kept", "expr": crate::json_out::expr_json(expr) }),
        VerifyFailure::ValidRootDiscarded(expr) => json!({ "kind": "valid_root_discarded", "expr": crate::json_out::expr_json(expr) }),
        VerifyFailure::ParametricPartitionIncomplete => json!({ "kind": "parametric_partition_incomplete" }),
        VerifyFailure::ParametricBranchInvalid { branch_index } => json!({ "kind": "parametric_branch_invalid", "branch_index": branch_index }),
        VerifyFailure::SystemResidualNonZero { equation_index } => json!({ "kind": "system_residual_nonzero", "equation_index": equation_index }),
        VerifyFailure::SystemRankMismatch => json!({ "kind": "system_rank_mismatch" }),
        VerifyFailure::NonlinearTupleMismatch => json!({ "kind": "nonlinear_tuple_mismatch" }),
        VerifyFailure::BudgetExceeded(code) => json!({ "kind": "budget_exceeded", "code": code }),
        VerifyFailure::DerivativeMismatch => json!({ "kind": "derivative_mismatch" }),
        VerifyFailure::ImplicitDerivMismatch => json!({ "kind": "implicit_deriv_mismatch" }),
        VerifyFailure::TaylorMismatch => json!({ "kind": "taylor_mismatch" }),
        VerifyFailure::AntiderivativeMismatch => json!({ "kind": "antiderivative_mismatch" }),
        VerifyFailure::LimitMismatch => json!({ "kind": "limit_mismatch" }),
        VerifyFailure::DefiniteIntegralDiscontinuity => json!({ "kind": "definite_integral_discontinuity" }),
        VerifyFailure::DefiniteIntegralMismatch => json!({ "kind": "definite_integral_mismatch" }),
        VerifyFailure::AreaPartitionIncomplete => json!({ "kind": "area_partition_incomplete" }),
        VerifyFailure::NumericCheckFailed => json!({ "kind": "numeric_check_failed" }),
        VerifyFailure::FalseProvedDowngrade => json!({ "kind": "false_proved_downgrade" }),
        other => crate::json_out_m4::failure_json_m4(other).unwrap_or(json!({ "kind": "unknown" })),
    }
}

fn divergence_name(kind: math_core::ast::DivergenceKind) -> &'static str {
    match kind {
        math_core::ast::DivergenceKind::PosInfinity => "pos_infinity",
        math_core::ast::DivergenceKind::NegInfinity => "neg_infinity",
        math_core::ast::DivergenceKind::DoesNotExist => "does_not_exist",
        _ => "unknown",
    }
}

fn matrix_step_name(kind: MatrixStepKind) -> &'static str {
    match kind {
        MatrixStepKind::AugmentIdentity => "augment_identity",
        MatrixStepKind::AugmentSystem => "augment_system",
        MatrixStepKind::RowOp => "row_op",
        MatrixStepKind::ExtractSystem => "extract_system",
        _ => "unknown",
    }
}

fn injective_name(kind: InjectiveKind) -> &'static str {
    match kind {
        InjectiveKind::ExpSameBase => "exp_same_base",
        InjectiveKind::ExpTakeLog => "exp_take_log",
        InjectiveKind::LogSameBase => "log_same_base",
        InjectiveKind::LogLift => "log_lift",
        InjectiveKind::OddRoot => "odd_root",
        _ => "unknown",
    }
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
    if !report.alternative_reports.is_empty() {
        payload["alternative_reports"] = Value::Array(
            report
                .alternative_reports
                .iter()
                .map(alternative_report_json)
                .collect(),
        );
    }
    payload
}

fn alternative_report_json(report: &AlternativeReport) -> Value {
    let steps = report
        .step_reports
        .iter()
        .map(step_report_json)
        .collect::<Vec<_>>();
    let failures = report
        .cross_step_failures
        .iter()
        .map(failure_json)
        .collect::<Vec<_>>();
    let mut payload = json!({ "step_reports": steps, "cross_step_failures": failures });
    if !report.branch_reports.is_empty() {
        payload["branch_reports"] = Value::Array(
            report
                .branch_reports
                .iter()
                .map(branch_report_json)
                .collect(),
        );
    }
    payload
}

fn step_report_json(entry: &StepReport) -> Value {
    json!({
        "step_index": entry.step_index,
        "rule": entry.rule.as_str(),
        "confidence": entry.confidence.map(confidence_name),
        "failure": entry.failure.as_ref().map(failure_json),
    })
}
