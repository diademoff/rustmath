//! Thin dispatch for the M4-06 complex and combinatorics methods.

#![forbid(unsafe_code)]

use crate::ast::{MethodId, PhaseId};

use super::classifier::ProblemKind;

const ARITH: &[PhaseId] = &[PhaseId::ComplexNormalize, PhaseId::VerifyAnswer];
const POLAR: &[PhaseId] = &[PhaseId::ComplexToPolar, PhaseId::VerifyAnswer];
const ROOTS: &[PhaseId] = &[PhaseId::ComplexNormalize, PhaseId::VerifyAnswer];
const EVAL: &[PhaseId] = &[PhaseId::CombEvaluate, PhaseId::VerifyAnswer];
const EXPAND: &[PhaseId] = &[PhaseId::BinomialExpand, PhaseId::VerifyAnswer];

/// Returns the candidate methods for an M4-06 problem kind, if applicable.
pub(crate) fn candidate_methods(kind: &ProblemKind) -> Option<Vec<MethodId>> {
    match kind {
        ProblemKind::ComplexComb(method) => Some(vec![*method]),
        ProblemKind::ComplexPolyRoots { .. } => Some(vec![MethodId::ComplexPolyRoots]),
        _ => None,
    }
}

/// Returns the ordered phase list for an M4-06 method, if applicable.
pub(crate) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    match method {
        MethodId::ComplexArith => Some(ARITH),
        MethodId::ComplexPolar => Some(POLAR),
        MethodId::ComplexPolyRoots => Some(ROOTS),
        MethodId::CombinatoricsEval => Some(EVAL),
        MethodId::BinomialExpansion => Some(EXPAND),
        _ => None,
    }
}
