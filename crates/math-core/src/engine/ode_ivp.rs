//! Cauchy initial-value application for first- and second-order ODE solutions.

use crate::ast::{
    Completeness, Expr, FuncKind, MathConst, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::deriv_rules;
use super::ode::{self, OdeProblem};

const C1: &str = "C1";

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
        result.relation = Expr::rel(
            RelOp::Eq,
            Expr::Symbol(problem.dependent.clone()),
            canon(&normalize_product(&substituted)).ok()?,
        );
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
        canon(&normalize_product(&substituted)).ok()?,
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

fn merge_exponentials(expr: &Expr) -> Expr {
    let Expr::Mul(items) = expr else {
        return expr.clone();
    };
    let e = Expr::constant(MathConst::E);
    let mut exponent = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if item == &e {
            exponent.push(Expr::int(1));
        } else if let Expr::Pow(base, power) = item
            && base.as_ref() == &e
        {
            exponent.push(power.as_ref().clone());
        } else {
            rest.push(item.clone());
        }
    }
    if exponent.len() > 1 {
        rest.push(Expr::pow(e, Expr::add(exponent)));
    } else if let Some(power) = exponent.pop() {
        rest.push(Expr::pow(e, power));
    }
    Expr::mul(rest)
}

pub(super) fn normalize_product(expr: &Expr) -> Expr {
    match expr {
        Expr::Add(items) => Expr::add(items.iter().map(normalize_product).collect()),
        Expr::Mul(items) => {
            let mut flat = Vec::new();
            for item in items {
                match normalize_product(item) {
                    Expr::Mul(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            if let Some(position) = flat.iter().position(|item| matches!(item, Expr::Add(_))) {
                let Expr::Add(terms) = flat.remove(position) else {
                    return Expr::mul(flat);
                };
                let rest = Expr::mul(flat);
                return Expr::add(
                    terms
                        .into_iter()
                        .map(|term| normalize_product(&Expr::mul(vec![rest.clone(), term])))
                        .collect(),
                );
            }
            let product = Expr::mul(flat);
            canon(&product)
                .map(|value| merge_exponentials(&value))
                .unwrap_or(product)
        }
        other => other.clone(),
    }
}

pub(super) fn flatten_negative_powers(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, exponent) => {
            let exponent = flatten_negative_powers(exponent);
            if let Expr::Pow(inner, inner_power) = base.as_ref()
                && let Some(product) = ode::rat(&exponent)
                    .zip(ode::rat(inner_power))
                    .and_then(|(left, right)| left.checked_mul(&right).ok())
            {
                return flatten_negative_powers(&Expr::pow(
                    inner.as_ref().clone(),
                    ode::number(&product),
                ));
            }
            if let Expr::Mul(items) = base.as_ref()
                && ode::rat(&exponent).is_some_and(|value| value.is_integer())
            {
                return Expr::mul(
                    items
                        .iter()
                        .map(|item| Expr::pow(flatten_negative_powers(item), exponent.clone()))
                        .collect(),
                );
            }
            Expr::pow(flatten_negative_powers(base), exponent)
        }
        Expr::Mul(items) => {
            let mut flat = Vec::new();
            for item in items {
                match flatten_negative_powers(item) {
                    Expr::Mul(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            Expr::mul(flat)
        }
        Expr::Add(items) => Expr::add(items.iter().map(flatten_negative_powers).collect()),
        Expr::Func(kind, args) => {
            Expr::func(*kind, args.iter().map(flatten_negative_powers).collect())
        }
        other => other.clone(),
    }
}

fn independent_power(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    match expr {
        Expr::Symbol(name) if name == var => Some(Rat::one()),
        Expr::Pow(base, exponent) => {
            let power = ode::rat(exponent)?;
            if matches!(base.as_ref(), Expr::Symbol(name) if name == var) {
                Some(power)
            } else if let Expr::Pow(inner, inner_power) = base.as_ref()
                && matches!(inner.as_ref(), Expr::Symbol(name) if name == var)
            {
                power.checked_mul(&ode::rat(inner_power)?).ok()
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn cancel_independent(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Mul(items) => {
            let mut power = Rat::zero();
            let mut rest = Vec::new();
            for item in items {
                let item = cancel_independent(item, var);
                if let Some(value) = independent_power(&item, var) {
                    power = power.checked_add(&value).unwrap_or(power);
                } else {
                    rest.push(item);
                }
            }
            if !power.is_zero() {
                rest.push(Expr::pow(Expr::Symbol(var.clone()), ode::number(&power)));
            }
            Expr::mul(rest)
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| cancel_independent(item, var))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            cancel_independent(base, var),
            cancel_independent(exponent, var),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| cancel_independent(arg, var))
                .collect(),
        ),
        other => other.clone(),
    }
}

pub(super) fn constant() -> SymbolId {
    SymbolId::new(C1)
}

pub(super) fn explicit(problem: &OdeProblem, value: Expr) -> Expr {
    Expr::rel(
        crate::ast::RelOp::Eq,
        Expr::Symbol(problem.dependent.clone()),
        value,
    )
}

pub(super) fn make_solution(
    problem: &OdeProblem,
    form: OdeForm,
    relation: Expr,
    constants: Vec<SymbolId>,
    singular: Vec<Expr>,
    excluded: Vec<Expr>,
    completeness: Completeness,
) -> OdeSolution {
    OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form,
        relation,
        constants,
        singular_solutions: singular,
        excluded_values: excluded,
        completeness,
    }
}

pub(super) fn separated_solution(
    problem: &OdeProblem,
    value: Expr,
    singular: Vec<Expr>,
) -> OdeSolution {
    make_solution(
        problem,
        OdeForm::Explicit,
        explicit(problem, value),
        vec![constant()],
        singular.clone(),
        singular,
        Completeness::SoundOnly,
    )
}

pub(super) fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}

pub(super) fn sqrt_expr(value: &Rat) -> Result<Expr, Unsupported> {
    match value.checked_exact_sqrt().map_err(num_error)? {
        Some(root) => Ok(ode::number(&root)),
        None => Ok(Expr::func(FuncKind::Sqrt, vec![ode::number(value)])),
    }
}

pub(super) fn split_power(expr: &Expr, symbol: &SymbolId) -> Option<(Expr, Rat)> {
    let target = Expr::Symbol(symbol.clone());
    match expr {
        Expr::Pow(base, exponent) if base.as_ref() == &target => {
            Some((Expr::int(1), as_rat(exponent)?))
        }
        Expr::Mul(items) => {
            let mut coefficient = Vec::new();
            let mut power = None;
            for item in items {
                match item {
                    Expr::Pow(base, exponent) if base.as_ref() == &target => {
                        if power.is_some() {
                            return None;
                        }
                        power = Some(as_rat(exponent)?);
                    }
                    other if other == &target => {
                        if power.is_some() {
                            return None;
                        }
                        power = Some(Rat::one());
                    }
                    other if ode::contains_symbol(other, symbol) => return None,
                    other => coefficient.push(other.clone()),
                }
            }
            Some((Expr::mul(coefficient), power?))
        }
        other if other == &target => Some((Expr::int(1), Rat::one())),
        _ => None,
    }
}

pub(super) fn mul(left: &Rat, right: &Rat) -> Result<Rat, Unsupported> {
    left.checked_mul(right).map_err(num_error)
}

pub(super) fn add(left: &Rat, right: &Rat) -> Result<Rat, Unsupported> {
    left.checked_add(right).map_err(num_error)
}

pub(super) fn sub(left: &Rat, right: &Rat) -> Result<Rat, Unsupported> {
    left.checked_sub(right).map_err(num_error)
}

pub(super) fn div(left: &Rat, right: &Rat) -> Result<Rat, Unsupported> {
    left.checked_div(right).map_err(num_error)
}

pub(super) fn recip(value: &Rat) -> Result<Rat, Unsupported> {
    value.checked_recip().map_err(num_error)
}
