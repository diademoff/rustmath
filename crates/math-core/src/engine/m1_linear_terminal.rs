//! Terminal M1 linear answer construction retained for kernel dispatch.

use crate::ast::{Answer, Domain, Expr, Obligation, RelOp, StepKind, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_linear_core::{root_answer, root_answer_from_expr, sides, single, step};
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
        return surd_linear_final(problem, current, var);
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

/// Extracts `(slope, constant)` in `QuadSurd` for a single-variable linear side `a*x + b`.
pub(super) fn surd_side_coeffs(
    side: &Expr,
    var: &SymbolId,
) -> Result<Option<(QuadSurd, QuadSurd)>, Unsupported> {
    if side.free_symbols().iter().any(|sym| sym != var) {
        return Ok(None);
    }
    let expanded = canon_expand(side)?;
    let mut terms = Vec::new();
    flatten_add(&expanded, &mut terms);
    let (mut slope, mut constant) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::zero()),
    );
    for term in terms {
        if !term.free_symbols().contains(var) {
            let Some(val) = QuadSurd::try_from_expr(&canon(term)?)? else {
                return Ok(None);
            };
            let Ok(next) = constant.checked_add(&val) else {
                return Ok(None);
            };
            constant = next;
            continue;
        }
        let Some(coeff) = linear_var_surd(term, var)? else {
            return Ok(None);
        };
        let Ok(next) = slope.checked_add(&coeff) else {
            return Ok(None);
        };
        slope = next;
    }
    Ok(Some((slope, constant)))
}

/// Extracts `(slope, constant)` of `left - right = 0` in `QuadSurd`.
pub(super) fn surd_equation_coeffs(
    equation: &Expr,
    var: &SymbolId,
) -> Result<Option<(QuadSurd, QuadSurd)>, Unsupported> {
    let Some((left, right)) = sides(equation) else {
        return Ok(None);
    };
    let (Some((la, lb)), Some((ra, rb))) =
        (surd_side_coeffs(left, var)?, surd_side_coeffs(right, var)?)
    else {
        return Ok(None);
    };
    let (Ok(a), Ok(b)) = (la.checked_sub(&ra), lb.checked_sub(&rb)) else {
        return Ok(None);
    };
    if !a.is_zero() && b.checked_div(&a).is_err() {
        return Ok(None);
    }
    Ok(Some((a, b)))
}

/// Returns `Some(0)` or `Some(1)` when an equation is linear with `QuadSurd` coefficients.
pub(crate) fn surd_linear_degree(
    equation: &Expr,
    var: &SymbolId,
) -> Result<Option<u8>, Unsupported> {
    let Some((a, _)) = surd_equation_coeffs(equation, var)? else {
        return Ok(None);
    };
    Ok(Some(u8::from(!a.is_zero())))
}

pub(super) fn surd_coeff_expr(value: &QuadSurd, var: &SymbolId) -> Result<Expr, Unsupported> {
    canon(&Expr::mul(vec![value.to_expr(), Expr::Symbol(var.clone())]))
}

pub(super) fn surd_linear_side(
    slope: &QuadSurd,
    constant: &QuadSurd,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    if slope.is_zero() {
        canon(&constant.to_expr())
    } else if constant.is_zero() {
        surd_coeff_expr(slope, var)
    } else {
        canon(&Expr::add(vec![
            surd_coeff_expr(slope, var)?,
            constant.to_expr(),
        ]))
    }
}

fn surd_linear_final(
    problem: &Expr,
    current: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((a, b)) = surd_equation_coeffs(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return constant_final(problem, current);
    }
    let Ok(neg_b) = QuadSurd::from_rat(&Rat::zero()).checked_sub(&b) else {
        return Ok(None);
    };
    let Ok(root_surd) = neg_b.checked_div(&a) else {
        return Ok(None);
    };
    let root = canon(&root_surd.to_expr())?;
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root.clone());
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after,
            obligation: Obligation::RootIsolation { degree: 1 },
            args: vec![root.clone()],
            kind: StepKind::Conclusion,
            rule: Some("kernel_verify_answer"),
            detail: None,
            substeps: Vec::new(),
        },
        answer: Some(root_answer_from_expr(&root)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn linear_var_surd(term: &Expr, var: &SymbolId) -> Result<Option<QuadSurd>, Unsupported> {
    let mut factors = Vec::new();
    flatten_mul(term, &mut factors);
    let mut coeff = QuadSurd::from_rat(&Rat::one());
    let mut seen_var = false;
    for factor in factors {
        if matches!(factor, Expr::Symbol(name) if name == var) {
            if seen_var {
                return Ok(None);
            }
            seen_var = true;
            continue;
        }
        if factor.free_symbols().contains(var) {
            return Ok(None);
        }
        let Some(val) = QuadSurd::try_from_expr(&canon(factor)?)? else {
            return Ok(None);
        };
        let Ok(next) = coeff.checked_mul(&val) else {
            return Ok(None);
        };
        coeff = next;
    }
    Ok(seen_var.then_some(coeff))
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out);
            }
        }
        other => out.push(other),
    }
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                flatten_mul(item, out);
            }
        }
        other => out.push(other),
    }
}
