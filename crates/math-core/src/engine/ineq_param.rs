//! Parametric inequality case analysis over a single parameter.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Condition, Confidence, Constraint, Domain, Expr, Guard, MAX_CONDITIONAL_BRANCHES,
    Obligation, RelOp, RuleId, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::poly::multivar::MultiPoly;

use super::ineq_param_quad::{all_reals, no_solution, quadratic_branches, ray};
use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{case_split_detail, substitute_parameters};

pub(super) struct Branch {
    condition: Condition,
    answer: Answer,
    domain: Domain,
    obligation: Obligation,
    after: Option<Expr>,
}

fn relation(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}

pub(super) fn flip(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

fn holds(op: RelOp, sign: Ordering) -> bool {
    match op {
        RelOp::Neq => sign != Ordering::Equal,
        RelOp::Lt => sign == Ordering::Less,
        RelOp::Le => sign != Ordering::Greater,
        RelOp::Gt => sign == Ordering::Greater,
        RelOp::Ge => sign != Ordering::Less,
        RelOp::Eq => sign == Ordering::Equal,
    }
}

pub(super) fn guard(op: RelOp, poly: &MultiPoly) -> Result<Guard, Unsupported> {
    canonical_guard(op, poly.to_expr(), Expr::int(0))
}

pub(super) fn condition(guards: Vec<Guard>) -> Condition {
    Condition::from_guards(guards)
}

fn domain_of(condition: &Condition) -> Domain {
    let mut domain = Domain::real();
    for guard in condition.guards() {
        let constraint = match guard.op() {
            RelOp::Eq => Constraint::zero(guard.lhs().clone()),
            RelOp::Neq => Constraint::non_zero(guard.lhs().clone()),
            RelOp::Gt => Constraint::positive(guard.lhs().clone()),
            RelOp::Ge => Constraint::non_negative(guard.lhs().clone()),
            RelOp::Lt => Constraint::negative(guard.lhs().clone()),
            RelOp::Le => {
                Constraint::non_negative(Expr::mul(vec![Expr::int(-1), guard.lhs().clone()]))
            }
        };
        domain.insert(constraint);
    }
    domain
}

pub(super) fn branch(condition: Condition, answer: Answer, obligation: Obligation) -> Branch {
    let domain = domain_of(&condition);
    Branch {
        condition,
        answer,
        domain,
        obligation,
        after: None,
    }
}

pub(super) fn obligation_for(answer: &Answer) -> Obligation {
    if matches!(answer, Answer::NoSolution { .. }) {
        Obligation::NoSolutionProof
    } else {
        Obligation::IntervalSignProof
    }
}

fn ratio(numerator: &MultiPoly, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    if let Some(quotient) = numerator.exact_div_by(denominator)? {
        return Ok(quotient.to_expr());
    }
    let (num, den) = match denominator.terms().values().next() {
        Some(lead) if !lead.is_zero() && !lead.is_one() => {
            let inv = crate::num::Rat::one()
                .checked_div(lead)
                .map_err(super::poly_extract::num_error)?;
            (
                numerator.checked_scale(&inv)?,
                denominator.checked_scale(&inv)?,
            )
        }
        _ => (numerator.clone(), denominator.clone()),
    };
    let inverse = Expr::pow(den.to_expr(), Expr::int(-1));
    canon(&Expr::mul(vec![num.to_expr(), inverse]))
}

fn constant_answer(op: RelOp, constant: &MultiPoly, var: &SymbolId) -> Answer {
    let Some(value) = constant.as_constant() else {
        return no_solution();
    };
    let sign = if value.is_positive() {
        Ordering::Greater
    } else if value.is_negative() {
        Ordering::Less
    } else {
        Ordering::Equal
    };
    if holds(op, sign) {
        all_reals(var)
    } else {
        no_solution()
    }
}

fn zero_branches(
    op: RelOp,
    constant: &MultiPoly,
    zero: Guard,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    if constant.as_constant().is_some() {
        let answer = constant_answer(op, constant, var);
        let obligation = obligation_for(&answer);
        return Ok(vec![branch(condition(vec![zero]), answer, obligation)]);
    }
    let (hold_op, fail_op) = match op {
        RelOp::Gt => (RelOp::Gt, RelOp::Le),
        RelOp::Ge => (RelOp::Ge, RelOp::Lt),
        RelOp::Lt => (RelOp::Lt, RelOp::Ge),
        RelOp::Le => (RelOp::Le, RelOp::Gt),
        RelOp::Neq => (RelOp::Neq, RelOp::Eq),
        RelOp::Eq => (RelOp::Eq, RelOp::Neq),
    };
    let satisfies = guard(hold_op, constant)?;
    let violates = guard(fail_op, constant)?;
    Ok(vec![
        branch(
            condition(vec![zero.clone(), satisfies]),
            all_reals(var),
            Obligation::IntervalSignProof,
        ),
        branch(
            condition(vec![zero, violates]),
            no_solution(),
            Obligation::NoSolutionProof,
        ),
    ])
}

fn linear_branches(
    op: RelOp,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    if coefficient.as_constant().is_some() {
        return Ok(Vec::new());
    }
    let root = ratio(&constant.checked_neg()?, coefficient)?;
    let positive = guard(RelOp::Gt, coefficient)?;
    let negative = guard(RelOp::Lt, coefficient)?;
    let zero = guard(RelOp::Eq, coefficient)?;
    let scale = Some(coefficient.to_expr());
    let mut upper = branch(
        condition(vec![positive]),
        ray(var, op, root.clone())?,
        Obligation::InequalityPreserved {
            scale: scale.clone(),
            flipped: false,
        },
    );
    upper.after = Some(Expr::rel(op, Expr::Symbol(var.clone()), root.clone()));
    let mut lower = branch(
        condition(vec![negative]),
        ray(var, flip(op), root.clone())?,
        Obligation::InequalityPreserved {
            scale,
            flipped: true,
        },
    );
    lower.after = Some(Expr::rel(flip(op), Expr::Symbol(var.clone()), root));
    let mut branches = vec![upper, lower];
    branches.extend(zero_branches(op, constant, zero, var)?);
    Ok(branches)
}

fn finish(
    current: &Expr,
    problem: &Expr,
    mut branches: Vec<Branch>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if branches.is_empty() {
        return Ok(None);
    }
    if branches.len() > MAX_CONDITIONAL_BRANCHES {
        return Err(Unsupported::OutOfScope("conditional_branch_budget"));
    }
    branches.sort_by(|left, right| left.condition.cmp(&right.condition));
    let entries = branches
        .iter()
        .enumerate()
        .map(|(index, branch)| (branch.condition.clone(), index))
        .collect();
    let answer = Answer::Conditional {
        branches: branches
            .into_iter()
            .map(|branch| {
                let substituted = substitute_parameters(problem, &branch.condition);
                let (after, kind) = match branch.after {
                    Some(after) => (after, StepKind::Transform),
                    None => (substituted.clone(), StepKind::Conclusion),
                };
                let step = Step {
                    rule: RuleId::new("ineq_param_case_split"),
                    before: substituted,
                    after,
                    obligation: branch.obligation,
                    confidence: Confidence::Proved,
                    args: Vec::new(),
                    kind,
                    detail: None,
                    substeps: Vec::new(),
                };
                crate::ast::ConditionalBranch::new(
                    branch.condition,
                    vec![step],
                    branch.answer,
                    branch.domain,
                    Confidence::Proved,
                )
            })
            .collect(),
    };
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation: Obligation::ParametricCaseSplit,
            args: Vec::new(),
            kind: Step::default_kind_for(&Obligation::ParametricCaseSplit),
            rule: None,
            detail: Some(case_split_detail(entries)),
            substeps: Vec::new(),
        },
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

/// Solves the supported single-parameter inequality templates.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    let Some((op, left, right)) = relation(problem) else {
        return Ok(None);
    };
    if op == RelOp::Eq {
        return Ok(None);
    }
    let residual = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(None);
    };
    let coefficients = poly.coeffs_in(var);
    let degree = coefficients.keys().next_back().copied().unwrap_or(0);
    let constant = coefficients
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero);
    let branches = match degree {
        1 => {
            let Some(coefficient) = coefficients.get(&1) else {
                return Ok(None);
            };
            linear_branches(op, coefficient, &constant, var)?
        }
        2 => {
            if coefficients.get(&1).is_some_and(|value| !value.is_zero()) {
                return Ok(None);
            }
            let Some(coefficient) = coefficients.get(&2) else {
                return Ok(None);
            };
            quadratic_branches(op, coefficient, &constant, var)?
        }
        _ => return Ok(None),
    };
    finish(current, problem, branches)
}
