//! Ordered M2 phase plans and method candidates.

use crate::ast::{Expr, MethodId, PhaseId, Unsupported};

use super::classifier::ProblemKind;
use super::poly_extract;

#[allow(clippy::too_many_lines)]
pub(super) fn m2_phases(method: MethodId) -> &'static [PhaseId] {
    if let Some(phases) = transcendental_phases(method) {
        return phases;
    }
    if let Some(phases) = inequality_phases(method) {
        return phases;
    }
    if let Some(phases) = system_phases(method) {
        return phases;
    }
    match method {
        MethodId::PolyStandard => &[
            PhaseId::CollectDomain,
            PhaseId::NormalizeExpr,
            PhaseId::EvalExactArith,
            PhaseId::FinalCanonical,
        ],
        MethodId::PolyFactoring => &[
            PhaseId::NormalizeExpr,
            PhaseId::FactorPolynomial,
            PhaseId::FactorPolynomial,
            PhaseId::FinalCanonical,
        ],
        MethodId::RationalStandard => &[
            PhaseId::CollectDomain,
            PhaseId::CombineFractions,
            PhaseId::ReduceFractions,
            PhaseId::FinalCanonical,
        ],
        MethodId::PowersLogsStandard => &[
            PhaseId::CollectDomain,
            PhaseId::SimplifyRadicals,
            PhaseId::NormalizeExpr,
            PhaseId::SimplifyRadicals,
            PhaseId::ApplyLogRules,
            PhaseId::FinalCanonical,
        ],
        MethodId::HigherPolyRationalRoots => &[
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorPolynomial,
            PhaseId::ApplyInjective,
            PhaseId::ZeroProductSplit,
            PhaseId::VerifyAnswer,
        ],
        MethodId::RationalEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::ClearDenominators,
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorPolynomial,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::RadicalEqIsolateSquare => &[
            PhaseId::CollectDomain,
            PhaseId::IsolateRadical,
            PhaseId::RaiseBothSides,
            PhaseId::NormalizeStandardForm,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::ParametricStandard => &[
            PhaseId::CollectDomain,
            PhaseId::NormalizeStandardForm,
            PhaseId::AnalyzeParameters,
        ],
        // Remaining M2 methods are classified and planned in later M2 tasks.
        _ => &[],
    }
}

fn system_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::SystemGaussian | MethodId::SystemSubstitution | MethodId::SystemElimination => &[
            PhaseId::NormalizeSides,
            PhaseId::EliminateVariable,
            PhaseId::BackSubstitute,
            PhaseId::VerifyAnswer,
        ],
        MethodId::SystemCramer => &[
            PhaseId::NormalizeSides,
            PhaseId::ComputeDeterminants,
            PhaseId::VerifyAnswer,
        ],
        MethodId::SystemMatrixInverse => &[
            PhaseId::NormalizeSides,
            PhaseId::InvertMatrix,
            PhaseId::VerifyAnswer,
        ],
        MethodId::SystemParametric => &[
            PhaseId::NormalizeSides,
            PhaseId::ComputeDeterminants,
            PhaseId::AnalyzeParameters,
        ],
        MethodId::SystemNonlinear => &[PhaseId::VerifyAnswer],
        _ => return None,
    })
}

fn inequality_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::InequalityLinear => &[
            PhaseId::NormalizeSides,
            PhaseId::MoveVarsLeft,
            PhaseId::MoveConstsRight,
            PhaseId::CombineLikeTerms,
            PhaseId::DivideLeadingCoeff,
            PhaseId::BuildSignChart,
        ],
        MethodId::InequalitySignChart => &[
            PhaseId::CollectDomain,
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorPolynomial,
            PhaseId::BuildSignChart,
        ],
        MethodId::InequalityAbsSplit => &[PhaseId::BuildSignChart],
        MethodId::InequalityTranscendental => &[PhaseId::BuildSignChart],
        MethodId::InequalityParametric => &[PhaseId::AnalyzeParameters],
        MethodId::InequalitySystem => &[PhaseId::BuildSignChart],
        _ => return None,
    })
}

fn transcendental_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::ExponentialEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::SubstituteExponential,
            PhaseId::FactorPolynomial,
            PhaseId::AlignExpBase,
            PhaseId::ApplyInjective,
            PhaseId::MoveVarsLeft,
            PhaseId::MoveConstsRight,
            PhaseId::CombineLikeTerms,
            PhaseId::DivideLeadingCoeff,
            PhaseId::NormalizeSides,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::LogarithmicEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::ApplyLogRules,
            PhaseId::ApplyInjective,
            PhaseId::MoveVarsLeft,
            PhaseId::MoveConstsRight,
            PhaseId::CombineLikeTerms,
            PhaseId::DivideLeadingCoeff,
            PhaseId::NormalizeStandardForm,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::AbsoluteEqSplit => &[
            PhaseId::IsolateAbs,
            PhaseId::SplitCases,
            PhaseId::FilterDomainRoots,
        ],
        _ => return None,
    })
}

/// Returns the candidate M2 methods for a kind, or `None` for non-M2 kinds.
pub(super) fn candidate_methods(
    kind: &ProblemKind,
    problem: &Expr,
) -> Result<Option<Vec<MethodId>>, Unsupported> {
    let methods = match kind {
        ProblemKind::RationalEq { .. } => vec![MethodId::RationalEqStandard],
        ProblemKind::RadicalEq { .. } => vec![MethodId::RadicalEqIsolateSquare],
        ProblemKind::ExponentialEq { .. } => vec![MethodId::ExponentialEqStandard],
        ProblemKind::LogarithmicEq { .. } => vec![MethodId::LogarithmicEqStandard],
        ProblemKind::AbsoluteEq { .. } => vec![MethodId::AbsoluteEqSplit],
        ProblemKind::ParametricEq { .. } => vec![MethodId::ParametricStandard],
        ProblemKind::LinearIneq { .. } => vec![MethodId::InequalityLinear],
        ProblemKind::PolyIneq { .. } | ProblemKind::RationalIneq { .. } => {
            vec![MethodId::InequalitySignChart]
        }
        ProblemKind::AbsIneq { .. } => {
            vec![
                MethodId::InequalityAbsSplit,
                MethodId::InequalityTranscendental,
            ]
        }
        ProblemKind::TranscendentalIneq { .. } => vec![MethodId::InequalityTranscendental],
        ProblemKind::ParametricIneq { .. } => vec![MethodId::InequalityParametric],
        ProblemKind::IneqSystem { .. } => vec![MethodId::InequalitySystem],
        ProblemKind::PolynomialExpr { var } => {
            if poly_extract::has_nontrivial_factorization(problem, var).unwrap_or(false) {
                vec![MethodId::PolyStandard, MethodId::PolyFactoring]
            } else {
                vec![MethodId::PolyStandard]
            }
        }
        ProblemKind::RationalExpr { .. } => vec![MethodId::RationalStandard],
        ProblemKind::PowersLogsExpr => vec![MethodId::PowersLogsStandard],
        _ => return Ok(None),
    };
    Ok(Some(methods))
}
