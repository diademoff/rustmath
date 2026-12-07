//! Verification of `StepDetail::SubProof` payloads.

use std::collections::BTreeMap;

use crate::ast::{Answer, Confidence, Expr, RelOp, SubProof, SubProofRole, VerifyFailure};

use super::super::obligations::{self, VerificationContext};
use super::DetailOutcome;

/// Recursively verifies a compact sub-proof and its role binding.
pub(super) fn verify(
    _ctx: &VerificationContext<'_>,
    proof: &SubProof,
    depth: usize,
) -> DetailOutcome {
    if !super::super::tcb_gates::substep_depth_allowed(depth + 1) {
        return (
            None,
            vec![VerifyFailure::BudgetExceeded("substep_depth")],
            BTreeMap::new(),
        );
    }
    let mut failures = Vec::new();
    if !role_shape_ok(proof.role, &proof.problem, &proof.answer) {
        failures.push(VerifyFailure::InvalidStepDetail("subproof_role_mismatch"));
    }
    let subctx = sub_context(proof);
    let (reports, mut cross_failures) =
        obligations::verify_steps_at_depth(&subctx, &proof.steps, depth + 1);
    failures.append(&mut cross_failures);
    if let Some(failure) = super::super::solution::check_answer(&proof.steps, &proof.answer) {
        failures.push(failure);
    }
    if let Some(failure) = super::super::solution::implication_closure(&proof.problem, &proof.steps)
    {
        failures.push(failure);
    }
    let confidence = fold_confidence(proof.confidence, &reports);
    for report in &reports {
        if !report.passed() {
            failures.push(
                report
                    .failure
                    .clone()
                    .unwrap_or(VerifyFailure::InvalidStepDetail("subproof_step_failed")),
            );
        }
    }
    if proof.confidence == Confidence::Proved
        && reports
            .iter()
            .any(|report| report.effective_confidence() == Some(Confidence::Numeric))
    {
        failures.push(VerifyFailure::FalseProvedDowngrade);
    }
    let confidence = if failures.is_empty() {
        confidence
    } else {
        None
    };
    (confidence, failures, BTreeMap::new())
}

fn sub_context<'a>(proof: &'a SubProof) -> VerificationContext<'a> {
    VerificationContext {
        original_problem: &proof.problem,
        target_var: proof.target_vars.first(),
        target_vars: &proof.target_vars,
        active_domain: &proof.domain,
        answer: Some(&proof.answer),
        anchor_first_step: true,
        prior_bindings: BTreeMap::new(),
    }
}

fn fold_confidence(claimed: Confidence, reports: &[crate::ast::StepReport]) -> Option<Confidence> {
    let mut total = Some(claimed);
    for report in reports {
        total = total.and_then(|value| {
            report
                .effective_confidence()
                .map(|inner| value.combine(inner))
        });
    }
    total
}

fn role_shape_ok(role: SubProofRole, problem: &Expr, answer: &Answer) -> bool {
    let equation = matches!(problem, Expr::Rel(_, _, _));
    match role {
        SubProofRole::FactorBranch => {
            matches!(problem, Expr::Rel(RelOp::Eq, _, _))
                && matches!(answer, Answer::RootSet { .. })
        }
        SubProofRole::ReducedEquation => {
            equation
                && matches!(
                    answer,
                    Answer::RootSet { .. } | Answer::NoSolution { .. } | Answer::Expr(_)
                )
        }
        SubProofRole::HigherOrderDeriv => matches!(problem, Expr::Deriv { .. }),
        SubProofRole::IntegralRemainder | SubProofRole::DefinitePrimitive => {
            matches!(problem, Expr::Integral { .. } | Expr::EvalBar { .. })
        }
        SubProofRole::PartialFracSystem => matches!(problem, Expr::System(_)),
        SubProofRole::SystemEliminated => matches!(problem, Expr::System(_) | Expr::Rel(_, _, _)),
        SubProofRole::SystemMatrixInv => {
            equation || matches!(problem, Expr::System(_) | Expr::Matrix(_))
        }
        SubProofRole::OdeCharPoly | SubProofRole::OdeIvp => {
            equation || matches!(problem, Expr::System(_))
        }
        SubProofRole::EigenCharPoly => {
            equation || matches!(problem, Expr::Det(_) | Expr::System(_))
        }
        SubProofRole::SeriesTestLimit => matches!(problem, Expr::Limit { .. }),
    }
}
