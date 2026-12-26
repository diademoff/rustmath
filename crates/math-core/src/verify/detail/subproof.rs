//! Verification of `StepDetail::SubProof` payloads.

use std::collections::BTreeMap;

use crate::ast::{Answer, Confidence, Expr, RelOp, Step, SubProof, SubProofRole, VerifyFailure};

use super::super::obligations::{self, VerificationContext};
use super::DetailOutcome;

/// Recursively verifies a compact sub-proof and its role binding.
pub(super) fn verify(parent: Option<&Step>, proof: &SubProof, depth: usize) -> DetailOutcome {
    if !super::super::tcb_gates::substep_depth_allowed(depth + 1) {
        return (
            None,
            vec![VerifyFailure::BudgetExceeded("substep_depth")],
            BTreeMap::new(),
        );
    }
    let mut failures = Vec::new();
    if !role_shape_ok(parent, proof) {
        failures.push(VerifyFailure::InvalidStepDetail("subproof_role_mismatch"));
    }
    let subctx = sub_context(proof);
    failures.extend(super::super::param_proof::check(
        &subctx,
        proof.method,
        proof.confidence,
        &proof.steps,
    ));
    let (reports, mut cross_failures) =
        obligations::verify_steps_at_depth(&subctx, &proof.steps, depth + 1);
    failures.append(&mut cross_failures);
    if let Some(failure) =
        super::super::solution::check_answer(&proof.steps, &proof.answer, proof.domain.base_set)
    {
        failures.push(failure);
    }
    if let Some(failure) = super::super::solution::implication_closure(&proof.problem, &proof.steps)
    {
        failures.push(failure);
    }
    verify_branches(proof, depth, &mut failures);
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
    let confidence = failures.is_empty().then_some(confidence).flatten();
    let bindings = verified_subproof_bindings(proof, confidence, &failures);
    (confidence, failures, bindings)
}

fn verify_branches(proof: &SubProof, depth: usize, failures: &mut Vec<VerifyFailure>) {
    if let Answer::Conditional { branches } = &proof.answer {
        let (branch_reports, branch_failures) =
            super::super::param_verify::verify_conditional_at_depth(
                &proof.problem,
                &proof.target_vars,
                branches,
                &proof.domain,
                depth + 1,
            );
        failures.extend(branch_failures);
        if proof.confidence == Confidence::Proved
            && branch_reports
                .iter()
                .flat_map(|b| &b.step_reports)
                .any(|r| r.effective_confidence() == Some(Confidence::Numeric))
        {
            failures.push(VerifyFailure::FalseProvedDowngrade);
        }
    }
}

fn verified_subproof_bindings(
    proof: &SubProof,
    confidence: Option<Confidence>,
    failures: &[VerifyFailure],
) -> BTreeMap<crate::ast::SymbolId, Expr> {
    let mut bindings = BTreeMap::new();
    if failures.is_empty()
        && confidence == Some(Confidence::Proved)
        && matches!(
            proof.role,
            SubProofRole::ReducedEquation | SubProofRole::SystemEliminated
        )
    {
        bindings.insert(
            crate::ast::SymbolId::new("__subproof_verified"),
            proof.problem.clone(),
        );
    }
    bindings
}

fn sub_context<'a>(proof: &'a SubProof) -> VerificationContext<'a> {
    VerificationContext {
        original_problem: &proof.problem,
        target_var: proof.target_vars.first(),
        target_vars: &proof.target_vars,
        active_domain: &proof.domain,
        answer: Some(&proof.answer),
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

fn derivative_matches(step: &Step, problem: &Expr, answer: &Answer) -> bool {
    let (Expr::Deriv { body, var, order }, Answer::Expr(value)) = (&step.before, answer) else {
        return false;
    };
    if !matches!(problem, Expr::Deriv { body: b, var: v, order: 1 } if b == body && v == var) {
        return false;
    }
    match order {
        0 => false,
        1 => &step.after == value,
        _ => matches!(&step.after, Expr::Deriv { body: b, var: v, order: n }
            if b.as_ref() == value && v == var && *n == order - 1),
    }
}

fn role_shape_ok(parent: Option<&Step>, proof: &SubProof) -> bool {
    let (problem, answer) = (&proof.problem, &proof.answer);
    let equation = matches!(problem, Expr::Rel(_, _, _));
    match proof.role {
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
        SubProofRole::HigherOrderDeriv => {
            parent.is_some_and(|step| derivative_matches(step, problem, answer))
        }
        SubProofRole::IntegralRemainder | SubProofRole::DefinitePrimitive => {
            matches!(problem, Expr::Integral { .. } | Expr::EvalBar { .. })
        }
        SubProofRole::PartialFracSystem => partial_frac_bound(parent, proof),
        SubProofRole::SystemEliminated => {
            matches!(problem, Expr::System(_) | Expr::Rel(_, _, _))
                || super::super::ineq_union_verify::is_union(problem)
        }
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

/// Independently verifies that a partial-fraction coefficient sub-proof solves its
/// system, satisfies any numerator identity line, and matches the parent integrand.
fn partial_frac_bound(parent: Option<&Step>, proof: &SubProof) -> bool {
    let (
        Expr::System(equations),
        Answer::SystemSolution {
            assignments,
            free_vars,
            ..
        },
    ) = (&proof.problem, &proof.answer)
    else {
        return false;
    };
    if equations.is_empty() || !free_vars.is_empty() || assignments.is_empty() {
        return false;
    }
    let subst = |expr: &Expr| {
        let mut out = expr.clone();
        for (sym, val) in assignments {
            out = super::super::domain_check::substitute_expr(&out, sym, val);
        }
        out
    };
    for eq in equations {
        let Expr::Rel(RelOp::Eq, lhs, rhs) = eq else {
            return false;
        };
        if !super::super::eval::equivalent(&subst(lhs), &subst(rhs)) {
            return false;
        }
    }
    if let Some(first) = proof.steps.first()
        && let Some(crate::ast::StepDetail::Calculations(lines)) = &first.detail
        && let Some(line) = lines.first()
        && let (Some(rem), Some(rhs)) = (&line.lhs, line.chain.first())
        && rhs
            .free_symbols()
            .iter()
            .any(|s| assignments.contains_key(s))
        && !super::super::eval::equivalent(rem, &subst(rhs))
    {
        return false;
    }
    if let Some(step) = parent {
        let (Expr::Integral { body: orig, .. }, Expr::Integral { body: decomp, .. }) =
            (&step.before, &step.after)
        else {
            return false;
        };
        if !super::super::eval::equivalent(orig, decomp) {
            return false;
        }
    }
    true
}
