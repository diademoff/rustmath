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
            let product = cancel_inverse_pairs(flatten_negative_powers(&Expr::mul(flat)));
            let base = canon(&product)
                .and_then(|value| canon(&merge_exponentials(&value)))
                .unwrap_or(product);
            let base_factors = mul_factor_count(&base);
            if let Ok(merged) = super::integrate_parts::merge_powers(&base).and_then(|m| canon(&m))
                && mul_factor_count(&merged) < base_factors
            {
                return merged;
            }
            base
        }
        other => other.clone(),
    }
}

fn cancel_inverse_pairs(expr: Expr) -> Expr {
    let Expr::Mul(mut items) = expr else {
        return expr;
    };
    let mut i = 0;
    while i < items.len() {
        let mut removed = false;
        if let Expr::Pow(base, exp) = &items[i]
            && as_rat(exp).is_some_and(|r| r == Rat::from_i64(-1))
            && let Some(pos) = items
                .iter()
                .enumerate()
                .position(|(j, other)| j != i && other == base.as_ref())
        {
            let (hi, lo) = if i > pos { (i, pos) } else { (pos, i) };
            items.remove(hi);
            items.remove(lo);
            removed = true;
        }
        if !removed {
            i += 1;
        }
    }
    match items.len() {
        0 => Expr::int(1),
        1 => items.remove(0),
        _ => Expr::mul(items),
    }
}

fn mul_factor_count(expr: &Expr) -> usize {
    match expr {
        Expr::Mul(items) => items.len(),
        _ => 1,
    }
}

/// Rewrites `sin(2*x)` into `2*sin(x)*cos(x)` so linear-ODE integrating factors cancel cleanly.
pub(super) fn expand_double_sin(expr: &Expr, var: &SymbolId) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sin, args) if args.len() == 1 => {
            if let Some((slope, intercept)) = super::integrate::linear_slope(&args[0], var)
                && intercept.is_zero()
                && slope == Rat::from_i64(2)
            {
                let x = Expr::Symbol(var.clone());
                return Expr::mul(vec![
                    Expr::int(2),
                    Expr::func(FuncKind::Sin, vec![x.clone()]),
                    Expr::func(FuncKind::Cos, vec![x]),
                ]);
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(|i| expand_double_sin(i, var)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| expand_double_sin(i, var)).collect()),
        Expr::Pow(b, e) => Expr::pow(expand_double_sin(b, var), expand_double_sin(e, var)),
        other => other.clone(),
    }
}

/// Splits `base^(u(x) + v(y))` into `(base^u(x), base^v(y))` for constant `base`.
pub(super) fn separate_exp_pow(
    base: &Expr,
    exponent: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Expr, Expr)> {
    if ode::contains_symbol(base, x) || ode::contains_symbol(base, y) {
        return None;
    }
    let Expr::Add(terms) = exponent else {
        return None;
    };
    let mut x_terms = Vec::new();
    let mut y_terms = Vec::new();
    for term in terms {
        let has_x = ode::contains_symbol(term, x);
        let has_y = ode::contains_symbol(term, y);
        if has_x && has_y {
            return None;
        }
        if has_y {
            y_terms.push(term.clone());
        } else {
            x_terms.push(term.clone());
        }
    }
    if x_terms.is_empty() || y_terms.is_empty() {
        return None;
    }
    Some((
        Expr::pow(base.clone(), Expr::add(x_terms)),
        Expr::pow(base.clone(), Expr::add(y_terms)),
    ))
}

/// Factors a sum of separated terms when all terms share a common `x`-factor or `y`-factor.
pub(super) fn separate_add(items: &[Expr], x: &SymbolId, y: &SymbolId) -> Option<(Expr, Expr)> {
    if items.len() < 2 {
        return None;
    }
    let mut pairs = Vec::with_capacity(items.len());
    for item in items {
        let (fx, gy) = super::ode_first::separate(item, x, y)?;
        pairs.push((canon(&fx).ok()?, canon(&gy).ok()?));
    }
    let first_x = &pairs[0].0;
    if pairs.iter().all(|(fx, _)| fx == first_x) {
        let sum_y = Expr::add(pairs.iter().map(|(_, gy)| gy.clone()).collect());
        return Some((first_x.clone(), sum_y));
    }
    let first_y = &pairs[0].1;
    if pairs.iter().all(|(_, gy)| gy == first_y) {
        let sum_x = Expr::add(pairs.iter().map(|(fx, _)| fx.clone()).collect());
        return Some((sum_x, first_y.clone()));
    }
    // Also check opposite signs on shared `x`-factor (e.g. `e^x * e^(-y) + (-e^x) * 1`).
    let neg_x = canon(&Expr::mul(vec![Expr::int(-1), first_x.clone()])).ok()?;
    let mut signed_y = Vec::with_capacity(pairs.len());
    let mut all_match = true;
    for (fx, gy) in &pairs {
        if fx == first_x {
            signed_y.push(gy.clone());
        } else if *fx == neg_x {
            signed_y.push(Expr::mul(vec![Expr::int(-1), gy.clone()]));
        } else {
            all_match = false;
            break;
        }
    }
    if all_match {
        return Some((first_x.clone(), Expr::add(signed_y)));
    }
    None
}

/// Returns all exact real roots of `a*e^(k*var + c) + b = 0` (`Some(vec![])` if none).
pub(super) fn linear_exp_root(expr: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let Expr::Add(terms) = expr else {
        return None;
    };
    let [t1, t2] = terms.as_slice() else {
        return None;
    };
    let (exp_term, const_term) = if !ode::contains_symbol(t1, var) {
        (t2, t1)
    } else if !ode::contains_symbol(t2, var) {
        (t1, t2)
    } else {
        return None;
    };
    let b = as_rat(const_term)?;
    let (a, k, c) = linear_exp_parts(exp_term, var)?;
    if a.is_zero() || k.is_zero() {
        return None;
    }
    let rhs = b.neg_val().checked_div(&a).ok()?;
    if !rhs.is_positive() {
        return Some(Vec::new());
    }
    let ln_rhs = if rhs.is_one() {
        Expr::int(0)
    } else {
        Expr::ln(ode::number(&rhs))
    };
    let inv_k = k.checked_recip().ok()?;
    let shifted = Expr::add(vec![ln_rhs, ode::number(&c.neg_val())]);
    Some(vec![
        canon(&Expr::mul(vec![ode::number(&inv_k), shifted])).ok()?,
    ])
}

fn linear_exp_parts(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat)> {
    match expr {
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
            let (k, c) = super::integrate::linear_slope(exp, var)?;
            Some((Rat::one(), k, c))
        }
        Expr::Mul(items) => {
            let mut coeff = Rat::one();
            let mut found = None;
            for item in items {
                if ode::contains_symbol(item, var) {
                    if found.is_some() {
                        return None;
                    }
                    found = linear_exp_parts(item, var);
                    found.as_ref()?;
                } else {
                    coeff = coeff.checked_mul(&as_rat(item)?).ok()?;
                }
            }
            let (a, k, c) = found?;
            Some((coeff.checked_mul(&a).ok()?, k, c))
        }
        _ => None,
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
