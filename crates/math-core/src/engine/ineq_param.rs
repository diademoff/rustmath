//! Parametric inequality case analysis over a single parameter.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Condition, Confidence, Constraint, Domain, Expr, Guard, MAX_CONDITIONAL_BRANCHES,
    Obligation, RelOp, RuleId, Step, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::poly::multivar::MultiPoly;

use super::ineq_param_quad::{
    all_reals, factored_quadratic_branches, no_solution, quadratic_branches, ray,
};
use super::kernels::{KernelOutcome, KernelStep};
use super::parametric_helpers::{case_split_detail, substitute_parameters};

pub(super) struct Branch {
    pub(super) condition: Condition,
    answer: Answer,
    pub(super) domain: Domain,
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

pub(super) fn domain_of(condition: &Condition) -> Domain {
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

pub(super) fn ratio(numerator: &MultiPoly, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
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
    let sign = if constant.is_zero() {
        Ordering::Equal
    } else if let Some(value) = constant.as_constant() {
        if value.is_positive() {
            Ordering::Greater
        } else if value.is_negative() {
            Ordering::Less
        } else {
            Ordering::Equal
        }
    } else {
        return no_solution();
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
    if constant.is_zero() || constant.as_constant().is_some() {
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

pub(super) fn zero_branches_pub(
    op: RelOp,
    constant: &MultiPoly,
    zero: Guard,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    zero_branches(op, constant, zero, var)
}

pub(super) fn linear_branches(
    op: RelOp,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    if coefficient.as_constant().is_some() {
        return Ok(Vec::new());
    }
    let root = ratio(&constant.checked_neg()?, coefficient)?;
    if let Some(branches) = factor::factored_linear_branches(op, coefficient, constant, &root, var)?
    {
        return Ok(branches);
    }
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
    let reduced_const = super::parametric::reduce_under_zero(constant, coefficient)?;
    branches.extend(zero_branches(op, &reduced_const, zero, var)?);
    Ok(branches)
}

fn ray_branch(
    cond: Condition,
    op: RelOp,
    var: &SymbolId,
    root: &Expr,
    scale: &MultiPoly,
    flipped: bool,
) -> Result<Branch, Unsupported> {
    let eff = if flipped { flip(op) } else { op };
    let mut b = branch(
        cond,
        ray(var, eff, root.clone())?,
        Obligation::InequalityPreserved {
            scale: Some(scale.to_expr()),
            flipped,
        },
    );
    b.after = Some(Expr::rel(eff, Expr::Symbol(var.clone()), root.clone()));
    Ok(b)
}

#[path = "ineq_param_factor.rs"]
mod factor;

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

#[path = "ineq_param_system.rs"]
mod system;

fn solve_quadratic_branches(
    op: RelOp,
    a: &MultiPoly,
    b_opt: Option<&MultiPoly>,
    c: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    if let Some(linear) = b_opt.filter(|v| !v.is_zero()) {
        let factored = factored_quadratic_branches(op, a, linear, c, var)?;
        if !factored.is_empty() {
            return Ok(factored);
        }
        return super::ineq_param_quad_gen::general_quadratic_branches(op, a, linear, c, var);
    }
    let pure = quadratic_branches(op, a, c, var)?;
    if !pure.is_empty() {
        return Ok(pure);
    }
    super::ineq_param_quad_gen::general_quadratic_branches(op, a, &MultiPoly::zero(), c, var)
}
fn constant_lead_linear(
    op: RelOp,
    k: &crate::num::Rat,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if k.is_zero() {
        return Ok(None);
    }
    let flipped = k.is_negative();
    let eff = if flipped { flip(op) } else { op };
    let root = ratio(&constant.checked_neg()?, coefficient)?;
    let answer = ray(var, eff, root.clone())?;
    let isolated = Expr::rel(eff, Expr::Symbol(var.clone()), root);
    let scale = Some(coefficient.to_expr());
    let first = KernelStep {
        after: isolated.clone(),
        obligation: Obligation::InequalityPreserved { scale, flipped },
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: None,
        detail: None,
        substeps: Vec::new(),
    };
    let final_step = KernelStep {
        after: isolated,
        obligation: Obligation::IntervalSignProof,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: None,
        detail: None,
        substeps: Vec::new(),
    };
    Ok(Some(KernelOutcome {
        step: first,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: vec![(None, final_step)],
    }))
}

fn with_ineq_prefix(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    degree: u32,
    coefficients: &std::collections::BTreeMap<u32, MultiPoly>,
    mut result: KernelOutcome,
) -> KernelOutcome {
    let ordered = (0..=degree)
        .map(|index| {
            coefficients
                .get(&index)
                .cloned()
                .unwrap_or_else(MultiPoly::zero)
        })
        .collect::<Vec<_>>();
    if let Some(prefix) =
        super::param_steps::inequality_prefix(current, problem, var, degree, &ordered)
    {
        let terminal = core::mem::replace(&mut result.step, prefix);
        result.extra_steps.push((None, terminal));
    }
    result
}

/// Solves the supported single-parameter inequality templates.
pub(crate) fn solve(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else { return Ok(None) };
    if let Expr::System(rows) = problem {
        return system::intersection(rows, var).map_or(Ok(None), |b| finish(current, problem, b));
    }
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
        let Some(abs_branches) = super::ineq_param_abs::branches(problem, var)? else {
            return Ok(None);
        };
        return finish(current, problem, abs_branches);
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
            if let Some(k) = coefficient.as_constant() {
                return constant_lead_linear(op, k, coefficient, &constant, var);
            }
            linear_branches(op, coefficient, &constant, var)?
        }
        2 => {
            let Some(coefficient) = coefficients.get(&2) else {
                return Ok(None);
            };
            solve_quadratic_branches(op, coefficient, coefficients.get(&1), &constant, var)?
        }
        _ => return Ok(None),
    };
    let Some(result) = finish(current, problem, branches)? else {
        return Ok(None);
    };
    Ok(Some(with_ineq_prefix(
        current,
        problem,
        var,
        degree,
        &coefficients,
        result,
    )))
}
