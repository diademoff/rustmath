//! Snake_case deserializers for the closed topic, phase and method vocabularies.

use serde::Deserialize;
use serde::Deserializer;
use serde::de;

use crate::ast::{MethodId, PhaseId, TopicId};

pub(crate) fn de_topic<'de, D: Deserializer<'de>>(deserializer: D) -> Result<TopicId, D::Error> {
    let text = String::deserialize(deserializer)?;
    let topic = match text.as_str() {
        "arithmetic" => TopicId::Arithmetic,
        "linear_equations" => TopicId::LinearEquations,
        "quadratic_equations" => TopicId::QuadraticEquations,
        "polynomials" => TopicId::Polynomials,
        "rational_expressions" => TopicId::RationalExpressions,
        "powers_and_logs" => TopicId::PowersAndLogs,
        "rational_equations" => TopicId::RationalEquations,
        "radical_equations" => TopicId::RadicalEquations,
        "exponential_equations" => TopicId::ExponentialEquations,
        "logarithmic_equations" => TopicId::LogarithmicEquations,
        "absolute_equations" => TopicId::AbsoluteEquations,
        "parametric_equations" => TopicId::ParametricEquations,
        "inequalities" => TopicId::Inequalities,
        "linear_systems" => TopicId::LinearSystems,
        "trigonometry" => TopicId::Trigonometry,
        "limits" => TopicId::Limits,
        "derivatives" => TopicId::Derivatives,
        "integrals" => TopicId::Integrals,
        "area_under_curve" => TopicId::AreaUnderCurve,
        other => return Err(de::Error::custom(format!("unknown topic {other:?}"))),
    };
    Ok(topic)
}

pub(crate) fn de_phase<'de, D: Deserializer<'de>>(deserializer: D) -> Result<PhaseId, D::Error> {
    let text = String::deserialize(deserializer)?;
    let phase = match text.as_str() {
        "normalize_expr" => PhaseId::NormalizeExpr,
        "eval_exact_arith" => PhaseId::EvalExactArith,
        "reduce_fractions" => PhaseId::ReduceFractions,
        "final_canonical" => PhaseId::FinalCanonical,
        "normalize_sides" => PhaseId::NormalizeSides,
        "move_vars_left" => PhaseId::MoveVarsLeft,
        "move_consts_right" => PhaseId::MoveConstsRight,
        "combine_like_terms" => PhaseId::CombineLikeTerms,
        "divide_leading_coeff" => PhaseId::DivideLeadingCoeff,
        "normalize_standard_form" => PhaseId::NormalizeStandardForm,
        "identify_coeffs" => PhaseId::IdentifyCoeffs,
        "compute_discriminant" => PhaseId::ComputeDiscriminant,
        "apply_quadratic_formula" => PhaseId::ApplyQuadraticFormula,
        "simplify_radicals" => PhaseId::SimplifyRadicals,
        "factor_quadratic" => PhaseId::FactorQuadratic,
        "zero_product_split" => PhaseId::ZeroProductSplit,
        "solve_linear_factors" => PhaseId::SolveLinearFactors,
        "verify_answer" => PhaseId::VerifyAnswer,
        "collect_domain" => PhaseId::CollectDomain,
        "combine_fractions" => PhaseId::CombineFractions,
        "factor_polynomial" => PhaseId::FactorPolynomial,
        "clear_denominators" => PhaseId::ClearDenominators,
        "isolate_radical" => PhaseId::IsolateRadical,
        "raise_both_sides" => PhaseId::RaiseBothSides,
        "isolate_abs" => PhaseId::IsolateAbs,
        "split_cases" => PhaseId::SplitCases,
        "align_exp_base" => PhaseId::AlignExpBase,
        "substitute_exponential" => PhaseId::SubstituteExponential,
        "apply_log_rules" => PhaseId::ApplyLogRules,
        "apply_injective" => PhaseId::ApplyInjective,
        "build_sign_chart" => PhaseId::BuildSignChart,
        "filter_domain_roots" => PhaseId::FilterDomainRoots,
        "analyze_parameters" => PhaseId::AnalyzeParameters,
        "eliminate_variable" => PhaseId::EliminateVariable,
        "compute_determinants" => PhaseId::ComputeDeterminants,
        "invert_matrix" => PhaseId::InvertMatrix,
        "back_substitute" => PhaseId::BackSubstitute,
        "trig_evaluate" => PhaseId::TrigEvaluate,
        "differentiate_step" => PhaseId::DifferentiateStep,
        "limit_substitute" => PhaseId::LimitSubstitute,
        "limit_simplify" => PhaseId::LimitSimplify,
        "limit_apply_lhopital" => PhaseId::LimitApplyLHopital,
        "limit_expand_series" => PhaseId::LimitExpandSeries,
        "integrate_step" => PhaseId::IntegrateStep,
        "integrate_back_sub" => PhaseId::IntegrateBackSub,
        "integrate_eval_bounds" => PhaseId::IntegrateEvalBounds,
        "split_at_zeros" => PhaseId::SplitAtZeros,
        other => return Err(de::Error::custom(format!("unknown phase {other:?}"))),
    };
    Ok(phase)
}

pub(crate) fn de_methods<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Vec<MethodId>, D::Error> {
    let names = Vec::<String>::deserialize(deserializer)?;
    names
        .iter()
        .map(|name| match name.as_str() {
            "arithmetic_standard" => Ok(MethodId::ArithmeticStandard),
            "linear_standard" => Ok(MethodId::LinearStandard),
            "quadratic_formula" => Ok(MethodId::QuadraticFormula),
            "quadratic_factoring" => Ok(MethodId::QuadraticFactoring),
            "poly_standard" => Ok(MethodId::PolyStandard),
            "poly_factoring" => Ok(MethodId::PolyFactoring),
            "rational_standard" => Ok(MethodId::RationalStandard),
            "powers_logs_standard" => Ok(MethodId::PowersLogsStandard),
            "higher_poly_rational_roots" => Ok(MethodId::HigherPolyRationalRoots),
            "rational_eq_standard" => Ok(MethodId::RationalEqStandard),
            "radical_eq_isolate_square" => Ok(MethodId::RadicalEqIsolateSquare),
            "exponential_eq_standard" => Ok(MethodId::ExponentialEqStandard),
            "logarithmic_eq_standard" => Ok(MethodId::LogarithmicEqStandard),
            "absolute_eq_split" => Ok(MethodId::AbsoluteEqSplit),
            "parametric_standard" => Ok(MethodId::ParametricStandard),
            "inequality_linear" => Ok(MethodId::InequalityLinear),
            "inequality_sign_chart" => Ok(MethodId::InequalitySignChart),
            "inequality_abs_split" => Ok(MethodId::InequalityAbsSplit),
            "inequality_transcendental" => Ok(MethodId::InequalityTranscendental),
            "inequality_parametric" => Ok(MethodId::InequalityParametric),
            "system_gaussian" => Ok(MethodId::SystemGaussian),
            "system_substitution" => Ok(MethodId::SystemSubstitution),
            "system_elimination" => Ok(MethodId::SystemElimination),
            "system_cramer" => Ok(MethodId::SystemCramer),
            "system_matrix_inverse" => Ok(MethodId::SystemMatrixInverse),
            "system_parametric" => Ok(MethodId::SystemParametric),
            "trig_standard" => Ok(MethodId::TrigStandard),
            "deriv_standard" => Ok(MethodId::DerivStandard),
            "deriv_higher_order" => Ok(MethodId::DerivHigherOrder),
            "limit_direct" => Ok(MethodId::LimitDirect),
            "limit_algebraic" => Ok(MethodId::LimitAlgebraic),
            "limit_lhopital" => Ok(MethodId::LimitLHopital),
            "limit_taylor" => Ok(MethodId::LimitTaylor),
            "integral_table" => Ok(MethodId::IntegralTable),
            "integral_substitution" => Ok(MethodId::IntegralSubstitution),
            "integral_by_parts" => Ok(MethodId::IntegralByParts),
            "integral_partial_fractions" => Ok(MethodId::IntegralPartialFractions),
            "integral_definite" => Ok(MethodId::IntegralDefinite),
            "integral_improper" => Ok(MethodId::IntegralImproper),
            "area_split_zeros" => Ok(MethodId::AreaSplitZeros),
            other => Err(de::Error::custom(format!("unknown method {other:?}"))),
        })
        .collect()
}
