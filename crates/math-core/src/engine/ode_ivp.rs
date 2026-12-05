//! Cauchy initial-value helpers: normalization, power flattening, and
//! explicit-solution constructors.

use crate::ast::{
    Completeness, Expr, FuncKind, MathConst, OdeForm, OdeSolution, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::ode::{self, OdeProblem};

pub(super) use super::ode_ivp_solve::apply;

const C1: &str = "C1";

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
