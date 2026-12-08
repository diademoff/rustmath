//! Multi-solution nonlinear system kernel for substitution and Vieta families.
//!
//! The kernel emits a didactic reduction to one univariate equation plus a
//! terminal tuple answer. Every tuple is re-checked against the untouched
//! system by the independent verifier.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, PhaseId, Root,
    RuleId, Step, StepDetail, StepKind, SubProof, SubProofRole, SymbolId, Unsupported,
};

use std::collections::BTreeMap;

use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep, outcome};
use super::m2_sys_nonlinear_forms::{self, Family, Reduction};
use super::poly_extract::{num_error, rat_expr};

/// Dispatches the nonlinear system phase.
pub(crate) fn phase(
    phase: PhaseId,
    _current: &Expr,
    problem: &Expr,
    vars: &[SymbolId],
) -> Result<Option<KernelOutcome>, Unsupported> {
    if phase != PhaseId::VerifyAnswer {
        return Ok(None);
    }
    let Some(reduction) = m2_sys_nonlinear_forms::reduce(problem, vars)? else {
        return Ok(None);
    };
    if reduction.roots.is_empty() {
        return Ok(Some(no_solution_outcome(reduction)));
    }
    if reduction.tuples.is_empty() {
        return Err(Unsupported::OutOfScope("nonlinear_systems: M4"));
    }
    let rule = reduction.family.rule();
    let answer = solution_answer(&reduction, vars);
    let mut main = outcome(
        reduction.reduced.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.step.kind = StepKind::Transform;
    main.step.rule = Some(rule);
    main.guards = reduction.guards.clone();
    main.answer = Some(answer);
    main.extra_steps.push((Some(rule), final_step(&reduction)));
    Ok(Some(main))
}

fn solution_answer(reduction: &Reduction, vars: &[SymbolId]) -> Answer {
    Answer::SolutionTuples {
        vars: vars.to_vec(),
        tuples: reduction.tuples.clone(),
        completeness: Completeness::Complete,
    }
}

fn no_solution_outcome(reduction: Reduction) -> KernelOutcome {
    let rule = reduction.family.rule();
    let mut main = outcome(
        reduction.reduced.clone(),
        Obligation::NonlinearSystemProof,
        None,
        Vec::new(),
    );
    main.step.kind = StepKind::Transform;
    main.step.rule = Some(rule);
    main.guards = reduction.guards.clone();
    main.answer = Some(Answer::NoSolution {
        base_set: BaseSet::Real,
    });
    main.extra_steps.push((Some(rule), final_step(&reduction)));
    main
}

fn final_step(reduction: &Reduction) -> KernelStep {
    let mut step = outcome(
        reduction.reduced.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(reduction.var.clone())],
    )
    .step;
    step.kind = StepKind::Conclusion;
    step.rule = Some(reduction.family.rule());
    step.detail = proof(reduction).map(|proof| StepDetail::SubProof(Box::new(proof)));
    step
}

/// Builds the nested proof of the reduced univariate equation.
fn proof(reduction: &Reduction) -> Option<SubProof> {
    if reduction.degree > 2 || !reduction.guards.is_empty() {
        return None;
    }
    let (answer, obligation) = if reduction.roots.is_empty() {
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            Obligation::NoSolutionProof,
        )
    } else {
        let double = reduction.degree == 2 && reduction.roots.len() == 1;
        (
            Answer::RootSet {
                roots: reduction
                    .roots
                    .iter()
                    .map(|expr| Root {
                        expr: expr.clone(),
                        multiplicity: if double { 2 } else { 1 },
                    })
                    .collect(),
                completeness: Completeness::Complete,
            },
            Obligation::RootIsolation {
                degree: reduction.degree,
            },
        )
    };
    let step = Step::conclusion(
        RuleId::new("kernel_verify_answer"),
        reduction.reduced.clone(),
        reduction.reduced.clone(),
        obligation,
        Confidence::Proved,
        Vec::new(),
    );
    Some(SubProof {
        role: SubProofRole::ReducedEquation,
        problem: reduction.reduced.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vec![reduction.var.clone()],
        domain: Domain::real(),
        steps: vec![step],
        answer,
        confidence: Confidence::Proved,
    })
}

/// Reduces a 3x3 system with two linear equations and one nonlinear equation.
pub(crate) fn reduce_3x3(
    vars: &[SymbolId],
    residuals: &[Expr],
) -> Result<Option<Reduction>, Unsupported> {
    let mut linear = Vec::new();
    for (index, residual) in residuals.iter().enumerate() {
        if m2_sys_nonlinear_forms::linear_in(residual.clone(), vars) == Some(true) {
            linear.push(index);
        }
    }
    if linear.len() != 2 {
        return Ok(None);
    }
    let Some(target) = (0..3).find(|index| !linear.contains(index)) else {
        return Ok(None);
    };
    let mut rows = Vec::new();
    for index in &linear {
        let Some(row) = linear_row(&residuals[*index], vars)? else {
            return Ok(None);
        };
        rows.push(row);
    }
    let Some(([first, second], free)) = choose_pivots(&rows) else {
        return Ok(None);
    };
    let free_var = vars[free].clone();
    let Some((first_affine, second_affine)) = affine_pair(&rows, first, second, free, &free_var)
    else {
        return Ok(None);
    };
    let target_expr = m2_sys_nonlinear_forms::substitute(
        &m2_sys_nonlinear_forms::substitute(&residuals[target], &vars[first], &first_affine),
        &vars[second],
        &second_affine,
    );
    let solved =
        m2_sys_nonlinear_forms::solve_univariate(&target_expr, &free_var, Family::Substitution)?;
    if solved.roots.is_empty() {
        return Ok(Some(solved));
    }
    let mut tuples = Vec::new();
    for root in &solved.roots {
        let first_value = m2_sys_nonlinear_forms::simpl(&m2_sys_nonlinear_forms::substitute(
            &first_affine,
            &free_var,
            root,
        ));
        let second_value = m2_sys_nonlinear_forms::simpl(&m2_sys_nonlinear_forms::substitute(
            &second_affine,
            &free_var,
            root,
        ));
        let (Some(first_value), Some(second_value)) = (first_value, second_value) else {
            return Ok(None);
        };
        let mut tuple = BTreeMap::new();
        tuple.insert(vars[first].clone(), first_value);
        tuple.insert(vars[second].clone(), second_value);
        tuple.insert(free_var.clone(), root.clone());
        m2_sys_nonlinear_forms::push_tuple(&mut tuples, vars, tuple);
    }
    Ok(Some(Reduction { tuples, ..solved }))
}

fn linear_row(residual: &Expr, vars: &[SymbolId]) -> Result<Option<Vec<Rat>>, Unsupported> {
    let Some(poly) = MultiPoly::from_expr(residual)? else {
        return Ok(None);
    };
    let mut row = vec![Rat::zero(); vars.len() + 1];
    for (monomial, coefficient) in poly.terms() {
        let mut slot = None;
        for (var, power) in monomial {
            if *power != 1 {
                return Ok(None);
            }
            let Some(index) = vars.iter().position(|candidate| candidate == var) else {
                return Ok(None);
            };
            if slot.replace(index).is_some() {
                return Ok(None);
            }
        }
        let index = slot.unwrap_or(vars.len());
        row[index] = row[index].checked_add(coefficient).map_err(num_error)?;
    }
    row[vars.len()] = row[vars.len()].neg_val();
    Ok(Some(row))
}

fn choose_pivots(rows: &[Vec<Rat>]) -> Option<([usize; 2], usize)> {
    for first in 0..3 {
        for second in (first + 1)..3 {
            let determinant = det(
                &rows[0][first],
                &rows[0][second],
                &rows[1][first],
                &rows[1][second],
            )
            .ok()?;
            if determinant.is_zero() {
                continue;
            }
            let free = (0..3).find(|index| *index != first && *index != second)?;
            return Some(([first, second], free));
        }
    }
    None
}

fn det(a: &Rat, b: &Rat, c: &Rat, d: &Rat) -> Result<Rat, Unsupported> {
    let left = a.checked_mul(d).map_err(num_error)?;
    let right = b.checked_mul(c).map_err(num_error)?;
    left.checked_sub(&right).map_err(num_error)
}

fn affine_pair(
    rows: &[Vec<Rat>],
    first: usize,
    second: usize,
    free: usize,
    free_var: &SymbolId,
) -> Option<(Expr, Expr)> {
    let (a, b) = (&rows[0][first], &rows[0][second]);
    let (c, d) = (&rows[1][first], &rows[1][second]);
    let determinant = det(a, b, c, d).ok()?;
    let (c0, c1) = (&rows[0][3], &rows[1][3]);
    let (f0, f1) = (&rows[0][free], &rows[1][free]);
    let first_alpha = d
        .checked_mul(c0)
        .ok()?
        .checked_sub(&b.checked_mul(c1).ok()?)
        .ok()?
        .checked_div(&determinant)
        .ok()?;
    let first_beta = b
        .checked_mul(f1)
        .ok()?
        .checked_sub(&d.checked_mul(f0).ok()?)
        .ok()?
        .checked_div(&determinant)
        .ok()?;
    let second_alpha = a
        .checked_mul(c1)
        .ok()?
        .checked_sub(&c.checked_mul(c0).ok()?)
        .ok()?
        .checked_div(&determinant)
        .ok()?;
    let second_beta = c
        .checked_mul(f0)
        .ok()?
        .checked_sub(&a.checked_mul(f1).ok()?)
        .ok()?
        .checked_div(&determinant)
        .ok()?;
    Some((
        Expr::add(vec![
            rat_expr(&first_alpha),
            Expr::mul(vec![rat_expr(&first_beta), Expr::Symbol(free_var.clone())]),
        ]),
        Expr::add(vec![
            rat_expr(&second_alpha),
            Expr::mul(vec![rat_expr(&second_beta), Expr::Symbol(free_var.clone())]),
        ]),
    ))
}
