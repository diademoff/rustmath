//! First-order ODE solvers: exact, separable, linear, homogeneous, Bernoulli.

use crate::ast::{Completeness, Expr, OdeForm, OdeSolution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_first_exact::{bernoulli, exact_integrating_factor, exact_natural};
use super::ode_ivp;

/// Slope-field `dy/dx` intermediate for textbook separation depth.
pub(super) fn slope_shape(problem: &OdeProblem) -> Option<Expr> {
    let (first, second) = ode::derivative_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        1,
    )?;
    let slope = Expr::mul(vec![
        Expr::int(-1),
        second.clone(),
        Expr::pow(first.clone(), Expr::int(-1)),
    ]);
    canon(&slope).ok()
}

pub(super) fn solve(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let Some((a, b)) = ode::derivative_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        1,
    ) else {
        return Ok(None);
    };
    let slope = canon(&Expr::mul(vec![
        Expr::int(-1),
        b.clone(),
        Expr::pow(a.clone(), Expr::int(-1)),
    ]))?;
    if let Some(solution) = exact_natural(&a, &b, problem)? {
        return Ok(Some(solution));
    }
    if let Some(solution) = linear(&a, &b, problem)? {
        return Ok(Some(solution));
    }
    if let Some(solution) = separable(&slope, problem)? {
        return Ok(Some(solution));
    }
    if let Some(solution) = homogeneous(&slope, problem)? {
        return Ok(Some(solution));
    }
    if let Some(solution) = bernoulli(&b, problem)? {
        return Ok(Some(solution));
    }
    exact_integrating_factor(&a, &b, problem)
}

pub(super) fn linear_rhs(p: &Expr, q: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(integral_p) = integrate::basic(p, var, 0)? else {
        return Ok(None);
    };
    let e = Expr::constant(crate::ast::MathConst::E);
    let mu = canon(&Expr::pow(e.clone(), integral_p.clone()))?;
    let integrand = match canon(q)? {
        Expr::Add(terms) => {
            let mut parts = Vec::with_capacity(terms.len());
            for term in terms {
                parts.push(ode_ivp::normalize_product(&canon(&Expr::mul(vec![
                    mu.clone(),
                    term,
                ]))?));
            }
            canon(&Expr::add(parts))?
        }
        other => ode_ivp::normalize_product(&canon(&Expr::mul(vec![mu, other]))?),
    };
    let Some(integral) = integrate::basic(&integrand, var, 0)? else {
        return Ok(None);
    };
    let inverse = Expr::pow(e, Expr::mul(vec![Expr::int(-1), integral_p]));
    let particular = ode_ivp::normalize_product(&Expr::mul(vec![integral, inverse.clone()]));
    let family =
        ode_ivp::normalize_product(&Expr::mul(vec![Expr::Symbol(ode_ivp::constant()), inverse]));
    Ok(Some(canon(&Expr::add(vec![particular, family]))?))
}

fn linear(a: &Expr, b: &Expr, problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let symbol = Expr::Symbol(problem.dependent.clone());
    let Some((p, q)) = ode::split_linear(b, &symbol) else {
        return Ok(None);
    };
    if ode::contains_symbol(&p, &problem.dependent)
        || ode::contains_symbol(&q, &problem.dependent)
        || ode::is_zero(&p)
        || ode::is_zero(&q)
    {
        return Ok(None);
    }
    let inverse = Expr::pow(a.clone(), Expr::int(-1));
    let p = Expr::mul(vec![p, inverse.clone()]);
    let q = Expr::mul(vec![Expr::int(-1), q, inverse]);
    let Some(rhs) = linear_rhs(&p, &q, &problem.independent)? else {
        return Ok(None);
    };
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Explicit,
        ode_ivp::explicit(problem, rhs),
        vec![ode_ivp::constant()],
        Vec::new(),
        Vec::new(),
        Completeness::Complete,
    )))
}

fn separate(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Expr, Expr)> {
    if !ode::contains_symbol(expr, y) {
        return Some((expr.clone(), Expr::int(1)));
    }
    if !ode::contains_symbol(expr, x) {
        return Some((Expr::int(1), expr.clone()));
    }
    match expr {
        Expr::Mul(items) => {
            let mut left = Expr::int(1);
            let mut right = Expr::int(1);
            for item in items {
                let (l, r) = separate(item, x, y)?;
                left = Expr::mul(vec![left, l]);
                right = Expr::mul(vec![right, r]);
            }
            Some((left, right))
        }
        Expr::Pow(base, exponent) => {
            if ode::contains_symbol(exponent, x) || ode::contains_symbol(exponent, y) {
                return None;
            }
            let (l, r) = separate(base, x, y)?;
            let exponent = exponent.as_ref().clone();
            Some((Expr::pow(l, exponent.clone()), Expr::pow(r, exponent)))
        }
        _ => None,
    }
}

fn separable(slope: &Expr, problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    let Some((f, g)) = separate(slope, x, y) else {
        return Ok(None);
    };
    let symbol = Expr::Symbol(y.clone());
    if let Some((a, b)) = ode::split_linear(&g, &symbol) {
        let p = Expr::mul(vec![Expr::int(-1), f.clone(), a]);
        let q = Expr::mul(vec![f, b]);
        if let Some(rhs) = linear_rhs(&p, &q, x)? {
            let singular: Vec<Expr> = ode::solve_for_symbol(&g, y).into_iter().collect();
            return Ok(Some(ode_ivp::separated_solution(problem, rhs, singular)));
        }
        return Ok(None);
    }
    if let Some((coefficient, power)) = ode_ivp::split_power(&g, y) {
        return separable_power(problem, &f, &coefficient, &power);
    }
    let Some(left) = integrate::basic(&Expr::pow(g.clone(), Expr::int(-1)), y, 0)? else {
        return Ok(None);
    };
    let Some(right) = integrate::basic(&f, x, 0)? else {
        return Ok(None);
    };
    let relation = Expr::rel(
        crate::ast::RelOp::Eq,
        Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]),
        Expr::Symbol(ode_ivp::constant()),
    );
    let singular: Vec<Expr> = ode::solve_for_symbol(&g, y).into_iter().collect();
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&relation)?,
        vec![ode_ivp::constant()],
        singular.clone(),
        singular,
        Completeness::SoundOnly,
    )))
}

fn separable_power(
    problem: &OdeProblem,
    f: &Expr,
    coefficient: &Expr,
    power: &Rat,
) -> Result<Option<OdeSolution>, Unsupported> {
    if power.is_one() || power.is_zero() {
        return Ok(None);
    }
    let Some(right) = integrate::basic(f, &problem.independent, 0)? else {
        return Ok(None);
    };
    let one_minus = Rat::one().checked_sub(power).map_err(num_error)?;
    let inverse = one_minus.checked_recip().map_err(num_error)?;
    let base = Expr::mul(vec![
        ode::number(&one_minus),
        coefficient.clone(),
        Expr::add(vec![right.clone(), Expr::Symbol(ode_ivp::constant())]),
    ]);
    let singular = if power.is_negative() {
        Vec::new()
    } else {
        vec![Expr::int(0)]
    };
    let excluded = if power.is_negative() {
        vec![Expr::int(0)]
    } else {
        Vec::new()
    };
    if inverse.is_integer() {
        let value = canon(&Expr::pow(base, ode::number(&inverse)))?;
        return Ok(Some(ode_ivp::make_solution(
            problem,
            OdeForm::Explicit,
            ode_ivp::explicit(problem, value),
            vec![ode_ivp::constant()],
            singular,
            excluded,
            Completeness::SoundOnly,
        )));
    }
    let left = Expr::mul(vec![
        Expr::pow(coefficient.clone(), Expr::int(-1)),
        ode::number(&inverse),
        Expr::pow(
            Expr::Symbol(problem.dependent.clone()),
            ode::number(&one_minus),
        ),
    ]);
    let right = Expr::add(vec![right, Expr::Symbol(ode_ivp::constant())]);
    let relation = Expr::rel(crate::ast::RelOp::Eq, left, right);
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&relation)?,
        vec![ode_ivp::constant()],
        singular,
        excluded,
        Completeness::SoundOnly,
    )))
}

fn homogeneous(slope: &Expr, problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let u = SymbolId::new("u");
    let ratio = Expr::mul(vec![
        Expr::Symbol(problem.dependent.clone()),
        Expr::pow(Expr::Symbol(problem.independent.clone()), Expr::int(-1)),
    ]);
    let scaled = Expr::mul(vec![
        Expr::Symbol(u.clone()),
        Expr::Symbol(problem.independent.clone()),
    ]);
    let substituted = canon(&ode::substitute(slope, &problem.dependent, &scaled))?;
    let substituted = canon(&ode_ivp::cancel_independent(
        &ode_ivp::flatten_negative_powers(&substituted),
        &problem.independent,
    ))?;
    if ode::contains_symbol(&substituted, &problem.independent) {
        return Ok(None);
    }
    let difference = canon(&Expr::add(vec![
        substituted,
        Expr::mul(vec![Expr::int(-1), Expr::Symbol(u.clone())]),
    ]))?;
    if ode::is_zero(&difference) {
        return Ok(None);
    }
    let Some(left) = integrate::basic(&Expr::pow(difference.clone(), Expr::int(-1)), &u, 0)? else {
        return Ok(None);
    };
    let Some(right) = integrate::basic(
        &Expr::pow(Expr::Symbol(problem.independent.clone()), Expr::int(-1)),
        &problem.independent,
        0,
    )?
    else {
        return Ok(None);
    };
    let relation = Expr::rel(
        crate::ast::RelOp::Eq,
        Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]),
        Expr::Symbol(ode_ivp::constant()),
    );
    let back = ode::substitute(&relation, &u, &ratio);
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&back)?,
        vec![ode_ivp::constant()],
        Vec::new(),
        vec![Expr::int(0)],
        Completeness::SoundOnly,
    )))
}

fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
