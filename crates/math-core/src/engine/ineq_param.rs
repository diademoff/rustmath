//! Parametric inequality case analysis over a single parameter.

use core::cmp::Ordering;

use crate::ast::{
    Answer, BaseSet, Bound, Condition, Confidence, Constraint, Domain, Expr, FuncKind, Guard,
    Interval, MAX_CONDITIONAL_BRANCHES, Obligation, RelOp, RuleId, Step, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::interval::canonical_guard;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::kernels::{KernelOutcome, KernelStep};
use super::poly_extract::num_error;

struct Branch {
    condition: Condition,
    answer: Answer,
    domain: Domain,
}

fn relation(expr: &Expr) -> Option<(RelOp, &Expr, &Expr)> {
    match expr {
        Expr::Rel(op, left, right) => Some((*op, left, right)),
        _ => None,
    }
}

fn flip(op: RelOp) -> RelOp {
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

fn no_solution() -> Answer {
    Answer::NoSolution {
        base_set: BaseSet::Real,
    }
}

fn all_reals(var: &SymbolId) -> Answer {
    answer(var, vec![Interval::all_reals()])
}

fn answer(var: &SymbolId, intervals: Vec<Interval>) -> Answer {
    Answer::IntervalSet {
        var: var.clone(),
        intervals,
    }
}

fn point(var: &SymbolId, value: Expr) -> Answer {
    answer(var, vec![Interval::point(value)])
}

fn rays(var: &SymbolId, value: Expr) -> Result<Answer, Unsupported> {
    Ok(answer(
        var,
        vec![
            Interval::new(Bound::neg_inf(), Bound::open(value.clone()))?,
            Interval::new(Bound::open(value), Bound::pos_inf())?,
        ],
    ))
}

fn outside(var: &SymbolId, value: Expr, inside: bool) -> Result<Answer, Unsupported> {
    let lower = Expr::mul(vec![Expr::int(-1), value.clone()]);
    let (first, second) = if inside {
        (Bound::open(lower), Bound::open(value))
    } else {
        (Bound::closed(lower), Bound::closed(value))
    };
    Ok(answer(
        var,
        vec![
            Interval::new(Bound::neg_inf(), first)?,
            Interval::new(second, Bound::pos_inf())?,
        ],
    ))
}

fn segment(var: &SymbolId, value: Expr, closed: bool) -> Result<Answer, Unsupported> {
    let lower = Expr::mul(vec![Expr::int(-1), value.clone()]);
    let (first, second) = if closed {
        (Bound::closed(lower), Bound::closed(value))
    } else {
        (Bound::open(lower), Bound::open(value))
    };
    Ok(answer(var, vec![Interval::new(first, second)?]))
}

fn ray(var: &SymbolId, op: RelOp, value: Expr) -> Result<Answer, Unsupported> {
    Ok(match op {
        RelOp::Lt => answer(
            var,
            vec![Interval::new(Bound::neg_inf(), Bound::open(value))?],
        ),
        RelOp::Le => answer(
            var,
            vec![Interval::new(Bound::neg_inf(), Bound::closed(value))?],
        ),
        RelOp::Gt => answer(
            var,
            vec![Interval::new(Bound::open(value), Bound::pos_inf())?],
        ),
        RelOp::Ge => answer(
            var,
            vec![Interval::new(Bound::closed(value), Bound::pos_inf())?],
        ),
        RelOp::Neq => rays(var, value)?,
        RelOp::Eq => point(var, value),
    })
}

fn guard(op: RelOp, poly: &MultiPoly) -> Result<Guard, Unsupported> {
    canonical_guard(op, poly.to_expr(), Expr::int(0))
}

fn condition(guards: Vec<Guard>) -> Condition {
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

fn branch(condition: Condition, answer: Answer) -> Branch {
    let domain = domain_of(&condition);
    Branch {
        condition,
        answer,
        domain,
    }
}

fn sqrt_expr(value: &MultiPoly) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![value.to_expr()])
}

fn quadratic_answer(
    op: RelOp,
    region: Ordering,
    shift: &MultiPoly,
    var: &SymbolId,
) -> Result<Answer, Unsupported> {
    let root = sqrt_expr(shift);
    Ok(match region {
        Ordering::Less => {
            if matches!(op, RelOp::Gt | RelOp::Ge | RelOp::Neq) {
                all_reals(var)
            } else {
                no_solution()
            }
        }
        Ordering::Equal => match op {
            RelOp::Gt | RelOp::Neq => rays(var, Expr::int(0))?,
            RelOp::Ge => all_reals(var),
            RelOp::Le => point(var, Expr::int(0)),
            RelOp::Lt | RelOp::Eq => no_solution(),
        },
        Ordering::Greater => match op {
            RelOp::Gt => outside(var, root, true)?,
            RelOp::Ge => outside(var, root, false)?,
            RelOp::Lt => segment(var, root, false)?,
            RelOp::Le => segment(var, root, true)?,
            RelOp::Neq => {
                let lower = Expr::mul(vec![Expr::int(-1), root.clone()]);
                answer(
                    var,
                    vec![
                        Interval::new(Bound::neg_inf(), Bound::open(lower.clone()))?,
                        Interval::new(Bound::open(lower), Bound::open(root.clone()))?,
                        Interval::new(Bound::open(root), Bound::pos_inf())?,
                    ],
                )
            }
            RelOp::Eq => no_solution(),
        },
    })
}

fn quadratic_branches(
    op: RelOp,
    coefficient: &MultiPoly,
    constant: &MultiPoly,
    var: &SymbolId,
) -> Result<Vec<Branch>, Unsupported> {
    let Some(scale) = coefficient.as_constant() else {
        return Ok(Vec::new());
    };
    if scale.is_zero() {
        return Ok(Vec::new());
    }
    let (op, abs_scale, scaled_const) = if scale.is_negative() {
        (flip(op), scale.neg_val(), constant.checked_neg()?)
    } else {
        (op, scale.clone(), constant.clone())
    };
    let inverse = Rat::one().checked_div(&abs_scale).map_err(num_error)?;
    let shift = scaled_const.checked_neg()?.checked_scale(&inverse)?;
    let negative = guard(RelOp::Lt, &shift)?;
    let zero = guard(RelOp::Eq, &shift)?;
    let positive = guard(RelOp::Gt, &shift)?;
    Ok(vec![
        branch(
            condition(vec![negative]),
            quadratic_answer(op, Ordering::Less, &shift, var)?,
        ),
        branch(
            condition(vec![zero]),
            quadratic_answer(op, Ordering::Equal, &shift, var)?,
        ),
        branch(
            condition(vec![positive]),
            quadratic_answer(op, Ordering::Greater, &shift, var)?,
        ),
    ])
}

fn ratio(numerator: &MultiPoly, denominator: &MultiPoly) -> Result<Expr, Unsupported> {
    let inverse = Expr::pow(denominator.to_expr(), Expr::int(-1));
    canon(&Expr::mul(vec![numerator.to_expr(), inverse]))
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
        return Ok(vec![branch(
            condition(vec![zero]),
            constant_answer(op, constant, var),
        )]);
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
        branch(condition(vec![zero.clone(), satisfies]), all_reals(var)),
        branch(condition(vec![zero, violates]), no_solution()),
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
    let mut branches = vec![
        branch(condition(vec![positive]), ray(var, op, root.clone())?),
        branch(condition(vec![negative]), ray(var, flip(op), root)?),
    ];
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
    let answer = Answer::Conditional {
        branches: branches
            .into_iter()
            .map(|branch| {
                let step = Step {
                    rule: RuleId::new("ineq_param_case_split"),
                    before: problem.clone(),
                    after: problem.clone(),
                    obligation: Obligation::InequalityPreserved {
                        scale: None,
                        flipped: false,
                    },
                    confidence: Confidence::Proved,
                    args: Vec::new(),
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
        },
        answer: Some(answer),
        guards: Vec::new(),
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
