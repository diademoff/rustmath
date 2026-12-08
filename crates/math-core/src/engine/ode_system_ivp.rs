//! Initial-value application for 2x2 linear ODE systems.

use std::collections::BTreeMap;

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::ode;
use super::ode_system::SystemProblem;

fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}

pub(super) fn solve_initial(
    problem: &SystemProblem,
    assignments: BTreeMap<SymbolId, Expr>,
    constants: &[SymbolId],
) -> Result<BTreeMap<SymbolId, Expr>, Unsupported> {
    if problem.initial.len() != 2 || constants.len() != 2 {
        return Ok(assignments);
    }
    let zero = Expr::int(0);
    let mut rows = Vec::new();
    for index in 0..2 {
        let Some(expr) = assignments.get(&problem.dependent[index]) else {
            return Ok(assignments);
        };
        let at_zero = canon(&ode::substitute(expr, &problem.independent, &zero))?;
        let Some((_, claimed)) = problem.initial.iter().find(|(i, _)| *i == index) else {
            return Ok(assignments);
        };
        rows.push(canon(&Expr::add(vec![
            at_zero,
            Expr::mul(vec![Expr::int(-1), claimed.clone()]),
        ]))?);
    }
    let Some((a1, b1, r1)) = linear_row(&rows[0], constants) else {
        return Ok(assignments);
    };
    let Some((a2, b2, r2)) = linear_row(&rows[1], constants) else {
        return Ok(assignments);
    };
    let det = a1
        .checked_mul(&b2)
        .and_then(|left| {
            b1.checked_mul(&a2)
                .and_then(|right| left.checked_sub(&right))
        })
        .map_err(num_error)?;
    if det.is_zero() {
        return Ok(assignments);
    }
    let c1 = r1
        .checked_mul(&b2)
        .and_then(|left| {
            b1.checked_mul(&r2)
                .and_then(|right| left.checked_sub(&right))
        })
        .and_then(|value| value.checked_div(&det))
        .map_err(num_error)?;
    let c2 = a1
        .checked_mul(&r2)
        .and_then(|left| {
            r1.checked_mul(&a2)
                .and_then(|right| left.checked_sub(&right))
        })
        .and_then(|value| value.checked_div(&det))
        .map_err(num_error)?;
    let mut result = BTreeMap::new();
    for (name, value) in assignments {
        let value = ode::substitute(&value, &constants[0], &ode::number(&c1));
        let value = ode::substitute(&value, &constants[1], &ode::number(&c2));
        result.insert(name, canon(&value)?);
    }
    Ok(result)
}

fn linear_row(expr: &Expr, constants: &[SymbolId]) -> Option<(Rat, Rat, Rat)> {
    let (first, rest) = ode::split_linear(expr, &Expr::Symbol(constants[0].clone()))?;
    let (second, rest) = ode::split_linear(&rest, &Expr::Symbol(constants[1].clone()))?;
    let constant = ode::rat(&rest)?;
    Some((ode::rat(&first)?, ode::rat(&second)?, constant.neg_val()))
}
