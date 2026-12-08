//! Cauchy initial-value application for first- and second-order solutions.

use crate::ast::{Expr, OdeForm, OdeSolution, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;

use super::deriv_rules;
use super::ode::{self, OdeProblem};

pub(super) fn apply(solution: &OdeSolution, problem: &OdeProblem) -> Option<OdeSolution> {
    let value = relation_value(&solution.relation, &problem.dependent)?;
    let (point, initial) = condition(&problem.conditions, &problem.dependent, 0)?;
    let at_point = canon(&ode::substitute(&value, &problem.independent, &point)).ok()?;
    let first = solution.constants.first()?;
    let mut result = solution.clone();
    result.form = OdeForm::Particular;
    result.constants.clear();
    if problem.order == 1 {
        let c1 = solve_one(&at_point, &initial, first)?;
        let substituted = ode::substitute(&value, first, &c1);
        let rhs = canon(&super::ode_ivp::normalize_product(&substituted)).ok()?;
        // If the IVP selects a valid singular equilibrium branch, it is no longer excluded.
        if result.singular_solutions.contains(&rhs) {
            result.excluded_values.retain(|excluded| excluded != &rhs);
        }
        result.relation = Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), rhs);
        return Some(result);
    }
    let second = solution.constants.get(1)?;
    let (point2, slope) = condition(&problem.conditions, &problem.dependent, 1)?;
    let derivative = deriv_rules::differentiate(&value, &problem.independent)
        .ok()
        .map(|(expr, _)| expr)?;
    let at_slope = canon(&ode::substitute(&derivative, &problem.independent, &point2)).ok()?;
    let (c1, c2) = solve_two(&at_point, &initial, &at_slope, &slope, first, second)?;
    let substituted = ode::substitute(&ode::substitute(&value, first, &c1), second, &c2);
    result.relation = Expr::rel(
        RelOp::Eq,
        Expr::Symbol(problem.dependent.clone()),
        canon(&super::ode_ivp::normalize_product(&substituted)).ok()?,
    );
    Some(result)
}

fn relation_value(relation: &Expr, dependent: &SymbolId) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, left, right) = relation else {
        return None;
    };
    if matches!(left.as_ref(), Expr::Symbol(name) if name == dependent) {
        Some(right.as_ref().clone())
    } else if matches!(right.as_ref(), Expr::Symbol(name) if name == dependent) {
        Some(left.as_ref().clone())
    } else {
        None
    }
}

fn condition(conditions: &[Expr], dependent: &SymbolId, order: u8) -> Option<(Expr, Expr)> {
    for condition in conditions {
        let Expr::Rel(RelOp::Eq, left, right) = condition else {
            continue;
        };
        for (call, value) in [
            (left.as_ref(), right.as_ref()),
            (right.as_ref(), left.as_ref()),
        ] {
            if let Expr::FuncCall {
                name,
                order: current,
                args,
            } = call
                && name == dependent
                && *current == order
                && let [point] = args.as_slice()
            {
                return Some((point.clone(), value.clone()));
            }
        }
    }
    None
}

fn solve_one(expr: &Expr, value: &Expr, constant: &SymbolId) -> Option<Expr> {
    let marker = Expr::Symbol(constant.clone());
    if let Some((coefficient, rest)) = ode::split_linear(expr, &marker) {
        return solve_linear(&coefficient, &rest, value);
    }
    let (numerator, denominator) = rational_parts(expr)?;
    let equation = canon(&Expr::add(vec![
        numerator,
        Expr::mul(vec![Expr::int(-1), value.clone(), denominator]),
    ]))
    .ok()?;
    let (coefficient, rest) = ode::split_linear(&equation, &marker)?;
    solve_linear(&coefficient, &rest, &Expr::int(0))
}

fn rational_parts(expr: &Expr) -> Option<(Expr, Expr)> {
    let items = match expr {
        Expr::Mul(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    let mut numerator = Vec::new();
    let mut denominator = Vec::new();
    for item in items {
        if let Expr::Pow(base, exponent) = item
            && let Some(power) = ode::rat(exponent)
            && power.is_integer()
            && power.is_negative()
        {
            let magnitude = power.neg_val();
            denominator.push(Expr::pow(base.as_ref().clone(), ode::number(&magnitude)));
        } else {
            numerator.push(item.clone());
        }
    }
    Some((
        Expr::mul(numerator),
        if denominator.is_empty() {
            Expr::int(1)
        } else {
            Expr::mul(denominator)
        },
    ))
}

fn solve_linear(coefficient: &Expr, rest: &Expr, value: &Expr) -> Option<Expr> {
    if ode::is_zero(coefficient) {
        return None;
    }
    let numerator = Expr::add(vec![
        value.clone(),
        Expr::mul(vec![Expr::int(-1), rest.clone()]),
    ]);
    let inverse = match coefficient {
        Expr::Pow(base, exponent) => Expr::pow(
            base.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), exponent.as_ref().clone()]),
        ),
        other => match ode::rat(other) {
            Some(value) => ode::number(&value.checked_recip().ok()?),
            None => Expr::pow(other.clone(), Expr::int(-1)),
        },
    };
    let solution = Expr::mul(vec![numerator, inverse]);
    canon(&solution).ok()
}

fn solve_two(
    first: &Expr,
    value: &Expr,
    second: &Expr,
    slope: &Expr,
    c1: &SymbolId,
    c2: &SymbolId,
) -> Option<(Expr, Expr)> {
    let (a1, b1, r1) = row(first, value, c1, c2)?;
    let (a2, b2, r2) = row(second, slope, c1, c2)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&b1.checked_mul(&a2).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let c1_value = r1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&b1.checked_mul(&r2).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let c2_value = a1
        .checked_mul(&r2)
        .ok()?
        .checked_sub(&r1.checked_mul(&a2).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    Some((ode::number(&c1_value), ode::number(&c2_value)))
}

fn row(expr: &Expr, value: &Expr, c1: &SymbolId, c2: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    let (first, rest) = ode::split_linear(expr, &Expr::Symbol(c1.clone()))?;
    let (second, rest) = ode::split_linear(&rest, &Expr::Symbol(c2.clone()))?;
    let first = ode::rat(&first)?;
    let second = ode::rat(&second)?;
    let rest = ode::rat(&rest)?;
    let value = value_rat(value)?;
    let rhs = value.checked_sub(&rest).ok()?;
    Some((first, second, rhs))
}

fn value_rat(expr: &Expr) -> Option<Rat> {
    ode::rat(expr)
}
