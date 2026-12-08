//! Ordered M3 phase plans and method candidates.

use crate::ast::{MethodId, PhaseId};

use super::classifier::ProblemKind;

/// Returns the candidate M3 methods for a kind, or `None` for non-M3 kinds.
pub(super) fn candidate_methods(kind: &ProblemKind) -> Option<Vec<MethodId>> {
    Some(match kind {
        ProblemKind::Derivative { order, .. } if *order <= 1 => vec![MethodId::DerivStandard],
        ProblemKind::Derivative { .. } => vec![MethodId::DerivHigherOrder],
        ProblemKind::ImplicitDerivative { .. } => vec![MethodId::DerivImplicit],
        ProblemKind::Gradient { .. } => vec![MethodId::DerivStandard],
        ProblemKind::TaylorExpansion { .. } => vec![MethodId::TaylorExpand],
        ProblemKind::Limit { .. } => vec![
            MethodId::LimitDirect,
            MethodId::LimitAlgebraic,
            MethodId::LimitLHopital,
            MethodId::LimitTaylor,
        ],
        ProblemKind::TrigExpr => vec![MethodId::TrigStandard],
        ProblemKind::TrigEq { .. } => vec![MethodId::TrigEquation],
        ProblemKind::TrigIneq { .. } => vec![MethodId::TrigInequality],
        ProblemKind::IndefiniteIntegral { .. } => vec![
            MethodId::IntegralTable,
            MethodId::IntegralSubstitution,
            MethodId::IntegralByParts,
            MethodId::IntegralPartialFractions,
        ],
        ProblemKind::DefiniteIntegral { .. } => {
            vec![MethodId::IntegralDefinite, MethodId::IntegralImproper]
        }
        ProblemKind::EvalBar { .. } => vec![MethodId::IntegralDefinite],
        ProblemKind::AreaUnderCurve { .. } => vec![MethodId::AreaSplitZeros],
        _ => return None,
    })
}

pub(super) fn m3_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::TrigStandard => &[PhaseId::TrigEvaluate],
        MethodId::TrigEquation | MethodId::TrigInequality => &[PhaseId::BuildSignChart],
        MethodId::DerivStandard | MethodId::DerivImplicit | MethodId::DerivHigherOrder => {
            &[PhaseId::DifferentiateStep]
        }
        MethodId::TaylorExpand => &[PhaseId::TaylorExpand],
        MethodId::LimitDirect => &[PhaseId::LimitSubstitute],
        MethodId::LimitAlgebraic => &[PhaseId::LimitSimplify],
        MethodId::LimitLHopital => &[PhaseId::LimitApplyLHopital],
        MethodId::LimitTaylor => &[PhaseId::LimitExpandSeries],
        MethodId::IntegralTable
        | MethodId::IntegralSubstitution
        | MethodId::IntegralByParts
        | MethodId::IntegralPartialFractions => &[PhaseId::IntegrateStep],
        MethodId::IntegralDefinite | MethodId::IntegralImproper => &[PhaseId::IntegrateEvalBounds],
        MethodId::AreaSplitZeros => &[PhaseId::SplitAtZeros],
        _ => return None,
    })
}
