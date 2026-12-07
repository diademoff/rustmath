//! Textbook M1 quadratic phase dispatch, normalization and rational factoring.

use crate::ast::{
    Answer, Expr, MethodId, Obligation, PhaseId, RelOp, StepKind, SymbolId, Unsupported,
};
use crate::num::Rat;

use super::kernels::{KernelOutcome, KernelStep};
use super::m1_quad_forms;
use super::m1_quad_steps;
use super::plan;
use super::poly_extract::{self, rat_expr};

pub(super) type Coeffs = (Rat, Rat, Rat);

pub(crate) fn is_quadratic(method: MethodId) -> bool {
    matches!(
        method,
        MethodId::QuadraticFactoring
            | MethodId::QuadraticFormula
            | MethodId::QuadraticVieta
            | MethodId::QuadraticCompletingSquare
    )
}

pub(crate) fn candidates(rational: bool) -> Vec<MethodId> {
    if rational {
        vec![
            MethodId::QuadraticFactoring,
            MethodId::QuadraticFormula,
            MethodId::QuadraticVieta,
            MethodId::QuadraticCompletingSquare,
        ]
    } else {
        vec![
            MethodId::QuadraticFormula,
            MethodId::QuadraticCompletingSquare,
        ]
    }
}

pub(crate) fn phase(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return Ok(None);
    }
    match phase {
        PhaseId::NormalizeStandardForm => normalize(method, current, var, &a, &b, &c),
        PhaseId::FactorQuadratic if method == MethodId::QuadraticFactoring => {
            factor(current, var, &a, &b, &c)
        }
        PhaseId::ZeroProductSplit if method == MethodId::QuadraticFactoring => {
            m1_quad_steps::zero_product(current, var, &a, &b, &c)
        }
        PhaseId::IdentifyCoeffs => m1_quad_steps::identify(method, current, problem, &a, &b, &c),
        PhaseId::ComputeDiscriminant if method == MethodId::QuadraticFormula => {
            m1_quad_steps::discriminant(current, problem, var)
        }
        PhaseId::ApplyQuadraticFormula if method == MethodId::QuadraticFormula => {
            m1_quad_steps::formula(current, problem, var)
        }
        PhaseId::ApplyVieta if method == MethodId::QuadraticVieta => {
            m1_quad_forms::vieta(current, problem, var, &a, &b, &c)
        }
        PhaseId::CompleteSquare if method == MethodId::QuadraticCompletingSquare => {
            m1_quad_forms::complete(current, var, &a, &b, &c)
        }
        PhaseId::SolveLinearFactors if method == MethodId::QuadraticCompletingSquare => {
            m1_quad_forms::complete_solve(current, problem, var, &a, &b, &c)
        }
        _ => Ok(None),
    }
}

pub(super) fn step(
    rule: &'static str,
    after: Expr,
    kind: StepKind,
    obligation: Obligation,
    args: Vec<Expr>,
    detail: Option<crate::ast::StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args,
        kind,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(super) fn one(step: KernelStep, answer: Option<Answer>) -> KernelOutcome {
    KernelOutcome {
        step,
        answer,
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }
}

fn chained(mut steps: Vec<KernelStep>) -> Option<KernelOutcome> {
    if steps.is_empty() {
        return None;
    }
    let first = steps.remove(0);
    Some(KernelOutcome {
        step: first,
        answer: None,
        guards: Vec::new(),
        extra_steps: steps.into_iter().map(|item| (None, item)).collect(),
    })
}

pub(super) fn div(left: &Rat, right: &Rat) -> Result<Rat, Unsupported> {
    left.checked_div(right).map_err(poly_extract::num_error)
}

fn standard_form(var: &SymbolId, a: &Rat, b: &Rat, c: &Rat) -> Expr {
    let mut terms = vec![term(var, 2, a)];
    if !b.is_zero() {
        terms.push(term(var, 1, b));
    }
    if !c.is_zero() {
        terms.push(rat_expr(c));
    }
    Expr::add(terms)
}

fn term(var: &SymbolId, degree: i64, coefficient: &Rat) -> Expr {
    let power = if degree == 1 {
        Expr::Symbol(var.clone())
    } else {
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(degree))
    };
    if coefficient.is_one() {
        power
    } else {
        Expr::mul(vec![rat_expr(coefficient), power])
    }
}

pub(super) fn monic(a: &Rat, b: &Rat, c: &Rat) -> Result<Coeffs, Unsupported> {
    if a.is_one() {
        return Ok((Rat::one(), b.clone(), c.clone()));
    }
    Ok((Rat::one(), div(b, a)?, div(c, a)?))
}

fn normalize(
    method: MethodId,
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let scale = matches!(
        method,
        MethodId::QuadraticVieta | MethodId::QuadraticCompletingSquare
    ) && !a.is_one();
    let (_, nb, nc) = monic(a, b, c)?;
    let standard = Expr::rel(RelOp::Eq, standard_form(var, a, b, c), Expr::int(0));
    let display = crate::display_ast::expr_to_display;
    let mut steps = Vec::new();
    if display(current) != display(&standard) {
        steps.push(step(
            "quad_standard_form",
            standard.clone(),
            StepKind::Transform,
            Obligation::EqAddSub,
            Vec::new(),
            None,
        ));
    }
    if scale {
        let after = Expr::rel(
            RelOp::Eq,
            standard_form(var, &Rat::one(), &nb, &nc),
            Expr::int(0),
        );
        if display(&after) != display(&standard) {
            steps.push(step(
                "quad_standard_form",
                after,
                StepKind::Transform,
                Obligation::EqScale {
                    factor: rat_expr(a),
                },
                vec![rat_expr(a)],
                None,
            ));
        }
    }
    Ok(chained(steps))
}

fn factor(
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(roots) = rational_roots(a, b, c)? else {
        return Ok(None);
    };
    let after = Expr::rel(RelOp::Eq, factored(var, a, &roots), Expr::int(0));
    if crate::display_ast::expr_to_display(&after) == crate::display_ast::expr_to_display(current) {
        return Ok(None);
    }
    Ok(Some(one(
        step(
            "quad_factor_rational",
            after,
            StepKind::Transform,
            Obligation::EqAddSub,
            roots.iter().map(|(root, _)| rat_expr(root)).collect(),
            None,
        ),
        None,
    )))
}

pub(super) fn rational_roots(
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<Vec<(Rat, u8)>>, Unsupported> {
    let discriminant = plan::discriminant(a, b, c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let Some(root) = discriminant
        .checked_exact_sqrt()
        .map_err(poly_extract::num_error)?
    else {
        return Ok(None);
    };
    Ok(Some(plan::rational_roots(a, b, &root)?))
}

fn factored(var: &SymbolId, a: &Rat, roots: &[(Rat, u8)]) -> Expr {
    if roots.len() != 1 {
        return plan::factored_product(var, a, roots);
    }
    let (root, multiplicity) = &roots[0];
    let linear = linear_factor(var, root);
    let factor = if *multiplicity == 2 {
        Expr::pow(linear, Expr::int(2))
    } else {
        linear
    };
    if a.is_one() {
        factor
    } else {
        Expr::mul(vec![rat_expr(a), factor])
    }
}

pub(super) fn linear_factor(var: &SymbolId, root: &Rat) -> Expr {
    if root.is_zero() {
        Expr::Symbol(var.clone())
    } else {
        Expr::add(vec![Expr::Symbol(var.clone()), rat_expr(&root.neg_val())])
    }
}
