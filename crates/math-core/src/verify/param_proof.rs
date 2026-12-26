//! Parameter proof metadata common to full solutions, alternatives and subproofs.
use super::obligations::VerificationContext;
use crate::ast::{Answer, Confidence, MethodId, Step, VerifyFailure};

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    method: MethodId,
    confidence: Confidence,
    steps: &[Step],
) -> Option<VerifyFailure> {
    if method == MethodId::InequalityParametric
        && steps.iter().any(|s| {
            matches!(
                s.rule.as_str(),
                "ineq_system_intersect" | "ineq_system_empty"
            )
        })
    {
        return Some(VerifyFailure::InvalidConclusion);
    }
    let query = steps.iter().find(|step| {
        matches!(
            step.rule.as_str(),
            "param_v43_quad_solve"
                | "param_v43_trans_query"
                | "param_rad_abs_query"
                | "param_v43_sys_deriv_solve"
        )
    })?;
    let expected = if query.rule.as_str() == "param_rad_abs_query"
        && matches!(ctx.answer, Some(Answer::RootSet { .. }))
    {
        MethodId::ParametricStandard
    } else {
        MethodId::InequalityParametric
    };
    (steps.len() != 1 || method != expected || confidence != Confidence::Proved)
        .then_some(VerifyFailure::InvalidConclusion)
}
