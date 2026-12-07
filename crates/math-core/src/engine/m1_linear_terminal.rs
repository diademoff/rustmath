//! Terminal M1 linear answer construction retained for kernel dispatch.

use crate::ast::{Answer, Domain, Expr, Obligation, RelOp, StepKind, SymbolId, Unsupported};

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_linear_core::{root_answer, single, step};
use super::poly_extract::{self, rat_expr};

pub(crate) fn linear_final(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return constant_final(problem, current);
    };
    let Some(coefficients) = poly_extract::polynomial_coefficients(problem, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let value = poly_extract::coefficient(&coefficients, 1);
    let constant = poly_extract::coefficient(&coefficients, 0);
    if value.is_zero() {
        return constant_final(problem, current);
    }
    let root = constant
        .neg_val()
        .checked_div(&value)
        .map_err(poly_extract::num_error)?;
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(&root));
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after,
            obligation: Obligation::RootIsolation { degree: 1 },
            args: vec![rat_expr(&root)],
            kind: StepKind::Conclusion,
            rule: Some("kernel_verify_answer"),
            detail: None,
            substeps: Vec::new(),
        },
        answer: Some(root_answer(&root)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

pub(crate) fn constant_final(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = crate::canon::canon_expand(&residual)?;
    if matches!(&expanded, Expr::Int(value) if value.is_zero()) {
        return Ok(single(
            step(
                "linear_identity",
                current.clone(),
                Obligation::IdentityProof,
                Vec::new(),
                StepKind::Conclusion,
            ),
            Some(Answer::Identity(Domain::real())),
        ));
    }
    Ok(single(
        step(
            "linear_no_solution",
            current.clone(),
            Obligation::NoSolutionProof,
            Vec::new(),
            StepKind::Conclusion,
        ),
        Some(Answer::NoSolution {
            base_set: crate::ast::BaseSet::Real,
        }),
    ))
}
