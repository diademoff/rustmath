//! Deterministic kernel hooks for algorithmic plan phases.

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Domain, Expr, MethodId, Obligation, PhaseId, RelOp,
    Root, SymbolId, Unsupported,
};
use crate::canon::{canon, canon_expand};

use super::plan;
use super::poly_extract::{self, rat_expr};
use super::{
    eq_kernels, ineq_extra, ineq_param, ineq_trans, inequality, parametric, radical_eq, rational_eq,
};

/// One candidate kernel rewrite.
#[derive(Clone, Debug)]
pub(crate) struct KernelStep {
    pub(crate) after: Expr,
    pub(crate) obligation: Obligation,
    pub(crate) args: Vec<Expr>,
}

/// A kernel step plus the answer it establishes, when terminal.
#[derive(Clone, Debug)]
pub(crate) struct KernelOutcome {
    pub(crate) step: KernelStep,
    pub(crate) answer: Option<Answer>,
    pub(crate) guards: Vec<Constraint>,
}

/// Dispatches one plan phase to its kernel hook.
pub(crate) fn apply(
    phase: PhaseId,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::NormalizeExpr => expression_step(current, canon(current)?),
        PhaseId::EvalExactArith => expression_step(current, canon_expand(current)?),
        PhaseId::ReduceFractions => expression_step(current, canon(current)?),
        PhaseId::CollectDomain => collect_domain(current, problem, method, target),
        PhaseId::CombineFractions => combine_fractions(current, target),
        PhaseId::FactorPolynomial if method == MethodId::InequalitySignChart => Ok(None),
        PhaseId::FactorPolynomial => factor_polynomial(current, target),
        PhaseId::BuildSignChart => match method {
            MethodId::InequalityAbsSplit => ineq_extra::abs_solve(current, problem, target),
            MethodId::InequalityTranscendental => {
                ineq_trans::transcendental_solve(current, problem, target)
            }
            _ => inequality::build_sign_chart(method, current, problem, target),
        },
        PhaseId::ClearDenominators => eq_kernels::clear_denominators(problem, target),
        PhaseId::IsolateRadical => Ok(None),
        PhaseId::RaiseBothSides => eq_kernels::raise_both_sides(problem, target),
        PhaseId::ApplyInjective => eq_kernels::apply_injective(method, current, problem, target),
        PhaseId::FilterDomainRoots => {
            eq_kernels::filter_domain_roots(method, current, problem, target)
        }
        PhaseId::SimplifyRadicals | PhaseId::ApplyLogRules => {
            expression_step(current, canon(current)?)
        }
        PhaseId::FinalCanonical => arithmetic_final(current),
        PhaseId::NormalizeSides => expression_step(current, normalize_equation(current)?),
        PhaseId::MoveVarsLeft | PhaseId::MoveConstsRight | PhaseId::CombineLikeTerms => {
            expression_step(current, normalize_equation(current)?)
        }
        PhaseId::DivideLeadingCoeff => divide_leading(current, target),
        PhaseId::NormalizeStandardForm if method == MethodId::HigherPolyRationalRoots => Ok(None),
        PhaseId::NormalizeStandardForm => standard_form(current),
        PhaseId::AnalyzeParameters => {
            if method == MethodId::InequalityParametric {
                ineq_param::solve(current, problem, target)
            } else {
                parametric::solve(current, problem, target)
            }
        }
        PhaseId::FactorQuadratic => factor_quadratic(problem, current, target),
        PhaseId::VerifyAnswer => terminal(method, problem, current, target),
        _ => Ok(None),
    }
}

/// Dispatches one named YAML kernel.
pub(crate) fn apply_named(
    name: &str,
    rule_id: &str,
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match name {
        "ineq_linear_solve" => inequality::linear_scaling(rule_id, current, problem, target),
        "ineq_poly_sign_chart" => inequality::polynomial_final(current, problem, target),
        "ineq_rational_sign_chart" => inequality::rational_final(current, problem, target),
        "ineq_abs_solve" => ineq_extra::abs_solve(current, problem, target),
        "ineq_transcendental_solve" => ineq_trans::transcendental_solve(current, problem, target),
        "ineq_param_solve" => ineq_param::solve(current, problem, target),
        "factor_quadratic" => factor_quadratic(problem, current, target),
        "quadratic_formula_two_real"
        | "quadratic_formula_double_root"
        | "quadratic_no_real_roots" => formula_named(name, method, current, problem, target),
        "poly_expand" => expression_step(current, canon_expand(current)?),
        "poly_factor_rational_roots" => factor_polynomial(current, target),
        "rational_together" | "rational_cancel_gcd" => combine_fractions(current, target),
        "powers_logs_simplify" => expression_step(current, canon(current)?),
        "higher_poly_solve" | "rational_eq_solve" | "radical_eq_solve" | "exp_eq_solve"
        | "log_eq_solve" | "abs_eq_solve" => {
            eq_kernels::equation_solve_named(name, method, current, problem, target)
        }
        "param_eq_solve" => parametric::solve(current, problem, target),
        "compute_discriminant" | "zero_product_split" => Ok(None),
        _ => Err(Unsupported::OutOfScope("unknown_kernel")),
    }
}

fn formula_named(
    name: &str,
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
    let discriminant = plan::discriminant(&a, &b, &c)?;
    let fires = match name {
        "quadratic_formula_two_real" => !discriminant.is_negative() && !discriminant.is_zero(),
        "quadratic_formula_double_root" => discriminant.is_zero(),
        _ => discriminant.is_negative(),
    };
    if fires {
        terminal(method, problem, current, target)
    } else {
        Ok(None)
    }
}

pub(crate) fn outcome(
    after: Expr,
    obligation: Obligation,
    answer: Option<Answer>,
    args: Vec<Expr>,
) -> KernelOutcome {
    KernelOutcome {
        step: KernelStep {
            after,
            obligation,
            args,
        },
        answer,
        guards: Vec::new(),
    }
}

fn guarded_outcome(after: Expr, guards: Vec<Constraint>, args: Vec<Expr>) -> KernelOutcome {
    KernelOutcome {
        step: KernelStep {
            after,
            obligation: Obligation::ExprIdentity,
            args,
        },
        answer: None,
        guards,
    }
}

pub(crate) fn no_solution(current: &Expr) -> KernelOutcome {
    outcome(
        current.clone(),
        Obligation::NoSolutionProof,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        Vec::new(),
    )
}

fn expression_step(current: &Expr, after: Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if after == *current {
        return Ok(None);
    }
    let obligation = match current {
        Expr::Rel(RelOp::Eq, _, _) => Obligation::EqAddSub,
        Expr::Rel(_, _, _) => Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        _ => Obligation::ExprIdentity,
    };
    Ok(Some(outcome(after, obligation, None, Vec::new())))
}

fn collect_domain(
    current: &Expr,
    problem: &Expr,
    method: MethodId,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let guards = match method {
        MethodId::RationalStandard => {
            let Some(rewrite) = poly_extract::rational_rewrite(current, var)? else {
                return Ok(None);
            };
            rewrite.guards
        }
        MethodId::RationalEqStandard => rational_eq::rational_guards(problem, var)?
            .into_iter()
            .map(Constraint::non_zero)
            .collect(),
        MethodId::RadicalEqIsolateSquare => radical_eq::radical_guards(problem, var),
        MethodId::LogarithmicEqStandard => super::log_eq::log_guards(problem, var),
        _ => return Ok(None),
    };
    if guards.is_empty() {
        return Ok(None);
    }
    let obligation = if matches!(current, Expr::Rel(_, _, _)) {
        Obligation::EqAddSub
    } else {
        Obligation::ExprIdentity
    };
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation,
            args: Vec::new(),
        },
        answer: None,
        guards,
    }))
}

fn combine_fractions(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(rewrite) = poly_extract::rational_rewrite(current, var)? else {
        return Ok(None);
    };
    if rewrite.after == *current && rewrite.guards.is_empty() {
        return Ok(None);
    }
    Ok(Some(guarded_outcome(
        rewrite.after,
        rewrite.guards,
        Vec::new(),
    )))
}

fn factor_polynomial(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = poly_extract::factored_expression(current, var)? else {
        return Ok(None);
    };
    expression_step(current, after)
}

fn normalize_equation(current: &Expr) -> Result<Expr, Unsupported> {
    match current {
        Expr::Rel(RelOp::Eq, left, right) => Ok(Expr::rel(RelOp::Eq, canon(left)?, canon(right)?)),
        _ => canon(current),
    }
}

fn standard_form(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Expr::Rel(RelOp::Eq, left, right) = current else {
        return Ok(None);
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let expanded = canon_expand(&residual)?;
    expression_step(current, Expr::rel(RelOp::Eq, expanded, Expr::int(0)))
}

fn arithmetic_final(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let value = canon(current)?;
    let answer = Answer::Expr(value.clone());
    Ok(Some(outcome(
        value,
        Obligation::ExprIdentity,
        Some(answer),
        Vec::new(),
    )))
}

fn divide_leading(
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(coefficients) = poly_extract::polynomial_coefficients(current, var)? else {
        return Ok(None);
    };
    if poly_extract::coefficient(&coefficients, 1).is_zero()
        || coefficients.keys().any(|degree| *degree > 1)
    {
        return Ok(None);
    }
    let a = poly_extract::coefficient(&coefficients, 1);
    let root = poly_extract::coefficient(&coefficients, 0)
        .neg_val()
        .checked_div(&a)
        .map_err(poly_extract::num_error)?;
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), rat_expr(&root));
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(
        after,
        Obligation::EqScale {
            factor: rat_expr(&a),
        },
        None,
        Vec::new(),
    )))
}

#[rustfmt::skip]
fn terminal(
    method: MethodId,
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match method {
        MethodId::ArithmeticStandard => arithmetic_final(current),
        MethodId::LinearStandard => linear_final(problem, current, target),
        MethodId::QuadraticFactoring | MethodId::QuadraticFormula => quadratic_final(problem, current, target),
        MethodId::HigherPolyRationalRoots => eq_kernels::higher_poly_final(problem, current, target),
        _ => Ok(None),
    }
}

fn linear_final(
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
    let a = poly_extract::coefficient(&coefficients, 1);
    let b = poly_extract::coefficient(&coefficients, 0);
    if a.is_zero() {
        return constant_final(problem, current);
    }
    let root = b
        .neg_val()
        .checked_div(&a)
        .map_err(poly_extract::num_error)?;
    let root_expr = rat_expr(&root);
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: root_expr.clone(),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root_expr.clone());
    Ok(Some(outcome(
        after,
        Obligation::RootIsolation { degree: 1 },
        Some(answer),
        vec![root_expr],
    )))
}

fn constant_final(problem: &Expr, current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = canon_expand(&residual)?;
    if matches!(&expanded, Expr::Int(value) if value.is_zero()) {
        let answer = Answer::Identity(Domain::real());
        return Ok(Some(outcome(
            current.clone(),
            Obligation::IdentityProof,
            Some(answer),
            Vec::new(),
        )));
    }
    Ok(Some(no_solution(current)))
}

fn quadratic_final(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some((a, b, c)) = plan::quadratic_coefficients(problem, var)? else {
        return Ok(None);
    };
    if a.is_zero() {
        return linear_final(problem, current, Some(var));
    }
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(Some(no_solution(current)));
    }
    let roots = plan::quadratic_roots(&a, &b, &discriminant)?;
    let mut answer_roots: Vec<Root> = roots
        .iter()
        .map(|(value, multiplicity)| Root {
            expr: value.to_expr(),
            multiplicity: *multiplicity,
        })
        .collect();
    answer_roots.sort_by(|left, right| left.expr.cmp(&right.expr));
    let args = answer_roots.iter().map(|root| root.expr.clone()).collect();
    let answer = Answer::RootSet {
        roots: answer_roots,
        completeness: Completeness::Complete,
    };
    Ok(Some(outcome(
        current.clone(),
        Obligation::RootIsolation { degree: 2 },
        Some(answer),
        args,
    )))
}

fn factor_quadratic(
    problem: &Expr,
    current: &Expr,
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
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(None);
    }
    let Some(root) = discriminant
        .checked_exact_sqrt()
        .map_err(poly_extract::num_error)?
    else {
        return Ok(None);
    };
    let roots = plan::rational_roots(&a, &b, &root)?;
    let product = plan::factored_product(var, &a, &roots);
    expression_step(current, Expr::rel(RelOp::Eq, product, Expr::int(0)))
}
