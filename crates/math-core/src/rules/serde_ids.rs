//! Snake_case deserializers for the closed topic, phase and method vocabularies.

use serde::Deserialize;
use serde::Deserializer;
use serde::de;

use crate::ast::{MatrixStepKind, MethodId, PhaseId, TopicId};

/// Parses one matrix step flavor used by `ObligationKind::MatrixStep`.
pub(crate) fn de_matrix_step<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<MatrixStepKind>, D::Error> {
    let text = String::deserialize(deserializer)?;
    let kind = match text.as_str() {
        "augment_identity" => MatrixStepKind::AugmentIdentity,
        "augment_system" => MatrixStepKind::AugmentSystem,
        "row_op" => MatrixStepKind::RowOp,
        "extract_system" => MatrixStepKind::ExtractSystem,
        other => return Err(de::Error::custom(format!("unknown matrix step {other:?}"))),
    };
    Ok(Some(kind))
}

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
        "complex_numbers" => TopicId::ComplexNumbers,
        "combinatorics" => TopicId::Combinatorics,
        "matrices_vectors" => TopicId::MatricesVectors,
        "series" => TopicId::Series,
        "conic_sections" => TopicId::ConicSections,
        "function_properties" => TopicId::FunctionProperties,
        "diff_equations" => TopicId::DiffEquations,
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
        "taylor_expand" => PhaseId::TaylorExpand,
        "integrate_step" => PhaseId::IntegrateStep,
        "integrate_back_sub" => PhaseId::IntegrateBackSub,
        "integrate_eval_bounds" => PhaseId::IntegrateEvalBounds,
        "split_at_zeros" => PhaseId::SplitAtZeros,
        "apply_vieta" => PhaseId::ApplyVieta,
        "complete_square" => PhaseId::CompleteSquare,
        other => {
            return de_m4_phase(other)
                .ok_or_else(|| de::Error::custom(format!("unknown phase {other:?}")));
        }
    };
    Ok(phase)
}

/// Resolves the M4 phase names added for complex, combinatorics, matrix,
/// series, conic, function and ODE rules.
fn de_m4_phase(text: &str) -> Option<PhaseId> {
    Some(match text {
        "complex_normalize" => PhaseId::ComplexNormalize,
        "complex_to_polar" => PhaseId::ComplexToPolar,
        "comb_evaluate" => PhaseId::CombEvaluate,
        "binomial_expand" => PhaseId::BinomialExpand,
        "matrix_reduce" => PhaseId::MatrixReduce,
        "matrix_char_poly" => PhaseId::MatrixCharPoly,
        "matrix_nullspace" => PhaseId::MatrixNullspace,
        "vector_compute" => PhaseId::VectorCompute,
        "sum_closed_form" => PhaseId::SumClosedForm,
        "series_test_convergence" => PhaseId::SeriesTestConvergence,
        "series_find_radius" => PhaseId::SeriesFindRadius,
        "conic_complete_square" => PhaseId::ConicCompleteSquare,
        "func_study_property" => PhaseId::FuncStudyProperty,
        "ode_solve_general" => PhaseId::OdeSolveGeneral,
        "ode_apply_ivp" => PhaseId::OdeApplyIvp,
        "ode_system_solve" => PhaseId::OdeSystemSolve,
        "laplace_direct" => PhaseId::LaplaceDirect,
        "laplace_inverse" => PhaseId::LaplaceInverse,
        _ => return None,
    })
}

pub(crate) fn de_methods<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Vec<MethodId>, D::Error> {
    let names = Vec::<String>::deserialize(deserializer)?;
    names
        .iter()
        .map(|name| {
            MethodId::from_str_name(name)
                .ok_or_else(|| de::Error::custom(format!("unknown method {name:?}")))
        })
        .collect()
}
