//! Ordered M3 phase plans and method candidates.

use crate::ast::{MethodId, PhaseId};

use super::classifier::ProblemKind;

/// Returns the candidate M3 methods for a kind, or `None` for non-M3 kinds.
pub(super) fn candidate_methods(kind: &ProblemKind) -> Option<Vec<MethodId>> {
    Some(match kind {
        ProblemKind::Derivative { order, .. } if *order <= 1 => vec![MethodId::DerivStandard],
        ProblemKind::Derivative { .. } => vec![MethodId::DerivHigherOrder],
        ProblemKind::TrigExpr => vec![MethodId::TrigStandard],
        _ => return None,
    })
}

pub(super) fn m3_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::TrigStandard => &[PhaseId::TrigEvaluate],
        MethodId::DerivStandard | MethodId::DerivHigherOrder => &[PhaseId::DifferentiateStep],
        _ => return None,
    })
}
