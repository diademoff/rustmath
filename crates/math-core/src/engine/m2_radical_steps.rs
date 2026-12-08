//! Granular radical-raise substeps and reduced-equation sub-proofs.
//!
//! Every intermediate line is re-checked here with the independent verifier
//! before it is attached, so an unexpected shape simply falls back to the
//! single verified raise step instead of failing the whole method.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, Confidence, Domain, Expr, Obligation, Opts, RelOp, RuleId, Step, StepDetail, StepKind,
    SubProof, SubProofRole, SymbolId,
};
use crate::canon::canon_expand;
use crate::verify::{VerificationContext, verify_step};

use super::alg_eq;
use super::kernels::{KernelOutcome, KernelStep};
use super::radical_eq::{self, Form};

/// Builds the verified substep chain refining one raise-both-sides rewrite.
pub(crate) fn raise_substeps(
    problem: &Expr,
    var: &SymbolId,
    form: &Form,
    before: &Expr,
    after: &Expr,
) -> Vec<Step> {
    let targets = match form {
        Form::SingleSqrt { radicand, other } => single_targets(radicand, other, after),
        Form::TwoSqrt {
            first,
            second,
            other,
            ..
        } => two_sqrt_targets(first, second, other, after),
        Form::Root { .. } => Vec::new(),
    };
    let steps = chain_from(before, targets);
    if steps.is_empty() || !verified(problem, var, &steps) {
        return Vec::new();
    }
    steps
}

fn single_targets(
    radicand: &Expr,
    other: &Expr,
    after: &Expr,
) -> Vec<(&'static str, Expr, Obligation)> {
    let square = Expr::pow(other.clone(), Expr::int(2));
    vec![
        (
            "radical_eq_isolate_square",
            Expr::rel(RelOp::Eq, radicand.clone(), square),
            Obligation::ImplicationStep,
        ),
        ("quad_standard_form", after.clone(), Obligation::EqAddSub),
    ]
}

fn two_sqrt_targets(
    first: &Expr,
    second: &Expr,
    other: &Expr,
    after: &Expr,
) -> Vec<(&'static str, Expr, Obligation)> {
    let square = Expr::pow(other.clone(), Expr::int(2));
    let Ok(inside) = canon_expand(&Expr::add(vec![
        first.clone(),
        Expr::mul(vec![Expr::int(-1), second.clone()]),
        Expr::mul(vec![Expr::int(-1), square.clone()]),
    ])) else {
        return Vec::new();
    };
    let Ok(right) = canon_expand(&Expr::mul(vec![Expr::int(4), second.clone(), square])) else {
        return Vec::new();
    };
    let left = Expr::pow(inside, Expr::int(2));
    let squared = Expr::rel(RelOp::Eq, left.clone(), right.clone());
    let Ok(expanded_left) = canon_expand(&left) else {
        return Vec::new();
    };
    vec![
        (
            "radical_eq_isolate_square",
            squared,
            Obligation::ImplicationStep,
        ),
        (
            "poly_expand",
            Expr::rel(RelOp::Eq, expanded_left, right),
            Obligation::EqAddSub,
        ),
        ("quad_standard_form", after.clone(), Obligation::EqAddSub),
    ]
}

/// Materializes the target list, skipping visual and structural no-ops.
fn chain_from(before: &Expr, targets: Vec<(&'static str, Expr, Obligation)>) -> Vec<Step> {
    let mut steps = Vec::new();
    let mut current = before.clone();
    for (rule, target, obligation) in targets {
        if current == target || same_display(&current, &target) {
            continue;
        }
        steps.push(Step::transform(
            RuleId::new(rule),
            current.clone(),
            target.clone(),
            obligation,
            Confidence::Proved,
            Vec::new(),
        ));
        current = target;
    }
    steps
}

fn same_display(left: &Expr, right: &Expr) -> bool {
    crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

fn verified(problem: &Expr, var: &SymbolId, steps: &[Step]) -> bool {
    let mut domain = Domain::real();
    for guard in radical_eq::radical_guards(problem, var) {
        domain.insert(guard);
    }
    let ctx = VerificationContext::new(
        problem,
        Some(var),
        core::slice::from_ref(var),
        &domain,
        None,
    );
    steps
        .iter()
        .enumerate()
        .all(|(index, step)| verify_step(&ctx, step, index).passed())
}

/// Wraps the solution of an already-reduced linear or quadratic equation.
pub(crate) fn reduced_equation_step(current: &Expr, var: &SymbolId) -> Option<KernelStep> {
    let residual = super::poly_extract::equation_residual(current)?;
    let Ok(Some(poly)) = alg_eq::expression_unipoly(&residual, var) else {
        return None;
    };
    let degree = poly.degree()?;
    if !(1..=2).contains(&degree) {
        return None;
    }
    let opts = Opts::new().with_target_var(var.clone());
    let solved = super::solve(current, &opts).ok()?;
    if solved.confidence != Confidence::Proved || !matches!(&solved.answer, Answer::RootSet { .. })
    {
        return None;
    }
    let proof = SubProof {
        role: SubProofRole::ReducedEquation,
        problem: solved.problem,
        method: solved.method,
        target_vars: vec![var.clone()],
        domain: solved.domain,
        steps: solved.steps,
        answer: solved.answer,
        confidence: solved.confidence,
    };
    Some(KernelStep {
        after: current.clone(),
        obligation: Obligation::EqAddSub,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: None,
        detail: Some(StepDetail::SubProof(Box::new(proof))),
        substeps: Vec::new(),
    })
}

/// Emits the reduced-equation sub-proof before the terminal filter step.
pub(crate) fn with_reduced_subproof(
    result: KernelOutcome,
    current: &Expr,
    var: &SymbolId,
) -> KernelOutcome {
    let Some(step) = reduced_equation_step(current, var) else {
        return result;
    };
    KernelOutcome {
        step,
        answer: result.answer,
        guards: result.guards,
        extra_steps: vec![(None, result.step)],
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::parse_protocol;
    use crate::to_expr;

    fn expr(input: &str) -> Expr {
        to_expr(&parse_protocol(input).unwrap()).unwrap()
    }

    #[test]
    fn reduced_polynomial_linear_equation_is_accepted() {
        let current = expr("{-x^2+x+6=0}");
        let step = reduced_equation_step(&current, &SymbolId::new("x"));
        assert!(step.is_some());
    }

    #[test]
    fn reduced_equation_rejects_non_polynomial_current() {
        let current = expr("{root2({x+6})=x}");
        assert!(reduced_equation_step(&current, &SymbolId::new("x")).is_none());
    }
}
