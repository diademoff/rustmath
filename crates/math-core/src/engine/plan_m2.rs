//! Ordered M2 phase plans for transcendental, inequality and system methods.

use crate::ast::{MethodId, PhaseId};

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
            PhaseId::NormalizeExpr,
            PhaseId::EvalExactArith,
            PhaseId::FinalCanonical,
        ],
        MethodId::PolyFactoring => &[
            PhaseId::NormalizeExpr,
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
        MethodId::ParametricStandard => {
            &[PhaseId::NormalizeStandardForm, PhaseId::AnalyzeParameters]
        }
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
            PhaseId::NormalizeSides,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::LogarithmicEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::ApplyLogRules,
            PhaseId::ApplyInjective,
            PhaseId::NormalizeSides,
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
