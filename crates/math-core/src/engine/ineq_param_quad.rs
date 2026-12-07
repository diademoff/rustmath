//! Quadratic parametric inequality answers and branch splitting.

use core::cmp::Ordering;

use crate::ast::{Answer, Bound, Expr, FuncKind, Interval, RelOp, SymbolId, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::ineq_param::{Branch, branch, condition, flip, guard, obligation_for};
use super::poly_extract::num_error;

pub(super) fn no_solution() -> Answer {
    Answer::NoSolution {
        base_set: crate::ast::BaseSet::Real,
    }
}

pub(super) fn all_reals(var: &SymbolId) -> Answer {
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

pub(super) fn ray(var: &SymbolId, op: RelOp, value: Expr) -> Result<Answer, Unsupported> {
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

pub(super) fn quadratic_branches(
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
        quadratic_branch(vec![negative], op, Ordering::Less, &shift, var)?,
        quadratic_branch(vec![zero], op, Ordering::Equal, &shift, var)?,
        quadratic_branch(vec![positive], op, Ordering::Greater, &shift, var)?,
    ])
}

fn quadratic_branch(
    guards: Vec<crate::ast::Guard>,
    op: RelOp,
    region: Ordering,
    shift: &MultiPoly,
    var: &SymbolId,
) -> Result<Branch, Unsupported> {
    let answer = quadratic_answer(op, region, shift, var)?;
    let obligation = obligation_for(&answer);
    Ok(branch(condition(guards), answer, obligation))
}
