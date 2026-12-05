//! M2 answer and report rendering for the headless CLI.

use std::collections::BTreeMap;

use math_core::ast::{
    Answer, Bound, ConditionalBranch, Constraint, Endpoint, Expr, InjectiveKind, Interval,
    MethodId, Obligation, SymbolId, VerifyFailure,
};
use serde_json::{Value, json};

macro_rules! method_catalog {
    ($($name:literal => $variant:ident),+ $(,)?) => {
        pub fn method_name(method: MethodId) -> &'static str {
            match method {
                $(MethodId::$variant => $name,)+
                _ => "unknown",
            }
        }

        pub fn parse_method(name: &str) -> Result<MethodId, String> {
            match name {
                $($name => Ok(MethodId::$variant),)+
                other => Err(format!("unknown method {other:?}")),
            }
        }
    };
}

#[rustfmt::skip]
method_catalog!(
    "arithmetic_standard" => ArithmeticStandard, "linear_standard" => LinearStandard,
    "quadratic_formula" => QuadraticFormula, "quadratic_factoring" => QuadraticFactoring,
    "poly_standard" => PolyStandard, "poly_factoring" => PolyFactoring,
    "rational_standard" => RationalStandard, "powers_logs_standard" => PowersLogsStandard,
    "higher_poly_rational_roots" => HigherPolyRationalRoots,
    "rational_eq_standard" => RationalEqStandard,
    "radical_eq_isolate_square" => RadicalEqIsolateSquare,
    "exponential_eq_standard" => ExponentialEqStandard,
    "logarithmic_eq_standard" => LogarithmicEqStandard, "absolute_eq_split" => AbsoluteEqSplit,
    "parametric_standard" => ParametricStandard, "inequality_linear" => InequalityLinear,
    "inequality_sign_chart" => InequalitySignChart, "inequality_abs_split" => InequalityAbsSplit,
    "inequality_transcendental" => InequalityTranscendental,
    "inequality_parametric" => InequalityParametric, "system_gaussian" => SystemGaussian,
    "system_substitution" => SystemSubstitution, "system_elimination" => SystemElimination,
    "system_cramer" => SystemCramer, "system_matrix_inverse" => SystemMatrixInverse,
    "system_parametric" => SystemParametric,
    "trig_standard" => TrigStandard, "deriv_standard" => DerivStandard,
    "deriv_higher_order" => DerivHigherOrder, "limit_direct" => LimitDirect,
    "limit_algebraic" => LimitAlgebraic, "limit_lhopital" => LimitLHopital,
    "limit_taylor" => LimitTaylor, "integral_table" => IntegralTable,
    "integral_substitution" => IntegralSubstitution, "integral_by_parts" => IntegralByParts,
    "integral_partial_fractions" => IntegralPartialFractions,
    "integral_definite" => IntegralDefinite, "integral_improper" => IntegralImproper,
    "area_split_zeros" => AreaSplitZeros,
);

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
        Obligation::DerivativeCheck => "derivative_check",
        Obligation::AntiderivativeCheck => "antiderivative_check",
        Obligation::LimitCheck => "limit_check",
        Obligation::DefiniteIntegralCheck => "definite_integral_check",
        Obligation::AreaCheck => "area_check",
        _ => "unknown",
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
        _ => json!({ "kind": obligation_name(obligation) }),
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
        _ => json!({ "kind": "unknown" }),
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
        VerifyFailure::BudgetExceeded(code) => json!({ "kind": "budget_exceeded", "code": code }),
        VerifyFailure::DerivativeMismatch => json!({ "kind": "derivative_mismatch" }),
        VerifyFailure::AntiderivativeMismatch => json!({ "kind": "antiderivative_mismatch" }),
        VerifyFailure::LimitMismatch => json!({ "kind": "limit_mismatch" }),
        VerifyFailure::DefiniteIntegralDiscontinuity => json!({ "kind": "definite_integral_discontinuity" }),
        VerifyFailure::DefiniteIntegralMismatch => json!({ "kind": "definite_integral_mismatch" }),
        VerifyFailure::AreaPartitionIncomplete => json!({ "kind": "area_partition_incomplete" }),
        VerifyFailure::NumericCheckFailed => json!({ "kind": "numeric_check_failed" }),
        VerifyFailure::FalseProvedDowngrade => json!({ "kind": "false_proved_downgrade" }),
        _ => json!({ "kind": "unknown" }),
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
