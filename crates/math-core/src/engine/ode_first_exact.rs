//! First-order exact and Bernoulli solvers (implicit-potential methods).

use crate::ast::{Completeness, Expr, MathConst, OdeForm, OdeSolution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::deriv_rules;
use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_first::linear_rhs;
use super::ode_ivp;

pub(super) fn bernoulli_form(
    b: &Expr,
    y: &SymbolId,
) -> Result<Option<(Expr, Expr, Rat)>, Unsupported> {
    let expanded = crate::canon::canon_expand(b)?;
    let mut p = Expr::int(0);
    let mut rest = Vec::new();
    let items = match &expanded {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    for item in items {
        if let Some((coefficient, power)) = ode_ivp::split_power(item, y)
            && power.is_one()
            && !ode::contains_symbol(&coefficient, y)
        {
            p = Expr::add(vec![p, coefficient]);
            continue;
        }
        rest.push(item.clone());
    }
    if rest.is_empty() {
        return Ok(None);
    }
    let mut power: Option<Rat> = None;
    let mut q_terms = Vec::with_capacity(rest.len());
    for item in &rest {
        let Some((coeff, item_power)) = ode_ivp::split_power(item, y) else {
            return Ok(None);
        };
        if item_power.is_one() || item_power.is_zero() || ode::contains_symbol(&coeff, y) {
            return Ok(None);
        }
        if let Some(prev) = &power
            && prev != &item_power
        {
            return Ok(None);
        }
        power = Some(item_power);
        q_terms.push(coeff);
    }
    let Some(power) = power else {
        return Ok(None);
    };
    let q = canon(&Expr::add(q_terms))?;
    Ok(Some((p, q, power)))
}

pub(super) fn bernoulli(
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let y = &problem.dependent;
    let Some((p, q, power)) = bernoulli_form(b, y)? else {
        return Ok(None);
    };
    let factor = Rat::one().checked_sub(&power).map_err(num_error)?;
    let p_linear = Expr::mul(vec![ode::number(&factor), p]);
    let q_linear = Expr::mul(vec![ode::number(&factor), Expr::int(-1), q]);
    if ode::contains_symbol(&q_linear, y) {
        return Ok(None);
    }
    let Some(v) = linear_rhs(&p_linear, &q_linear, &problem.independent)? else {
        return Ok(None);
    };
    let exponent = factor.checked_recip().map_err(num_error)?;
    let (singular, excluded) = if power.is_negative() {
        (Vec::new(), vec![Expr::int(0)])
    } else {
        (vec![Expr::int(0)], Vec::new())
    };
    if exponent.is_integer() {
        let value = Expr::pow(v, ode::number(&exponent));
        return Ok(Some(ode_ivp::make_solution(
            problem,
            OdeForm::Explicit,
            ode_ivp::explicit(problem, canon(&value)?),
            vec![ode_ivp::constant()],
            singular,
            excluded,
            Completeness::SoundOnly,
        )));
    }
    let relation = Expr::rel(
        crate::ast::RelOp::Eq,
        Expr::pow(
            Expr::Symbol(problem.dependent.clone()),
            ode::number(&factor),
        ),
        v,
    );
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

pub(super) fn exact_natural(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    if !ode::contains_symbol(a, &problem.independent)
        && !ode::contains_symbol(a, &problem.dependent)
    {
        return Ok(None);
    }
    let Some(phi) = exact_potential(a, b, problem)? else {
        return Ok(None);
    };
    implicit_solution(problem, phi)
}

pub(super) fn exact_integrating_factor(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    let (m_y, _) = deriv_rules::differentiate(b, y)?;
    let (n_x, _) = deriv_rules::differentiate(a, x)?;
    let difference = Expr::add(vec![m_y, Expr::mul(vec![Expr::int(-1), n_x])]);
    let one_var = Expr::mul(vec![
        difference.clone(),
        Expr::pow(a.clone(), Expr::int(-1)),
    ]);
    if !ode::contains_symbol(&one_var, y)
        && let Some(mu) = exact_factor(&one_var, x)?
    {
        let a = Expr::mul(vec![mu.clone(), a.clone()]);
        let b = Expr::mul(vec![mu, b.clone()]);
        if let Some(phi) = exact_potential(&a, &b, problem)? {
            return implicit_solution(problem, phi);
        }
    }
    let other = Expr::mul(vec![
        Expr::int(-1),
        difference,
        Expr::pow(b.clone(), Expr::int(-1)),
    ]);
    if !ode::contains_symbol(&other, x)
        && let Some(mu) = exact_factor(&other, y)?
    {
        let a = Expr::mul(vec![mu.clone(), a.clone()]);
        let b = Expr::mul(vec![mu, b.clone()]);
        if let Some(phi) = exact_potential(&a, &b, problem)? {
            return implicit_solution(problem, phi);
        }
    }
    Ok(None)
}

fn exact_factor(ratio: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(integral) = integrate::basic(ratio, var, 0)? else {
        return Ok(None);
    };
    Ok(Some(canon(&Expr::pow(
        Expr::constant(MathConst::E),
        integral,
    ))?))
}

pub(super) fn exact_potential(
    a: &Expr,
    b: &Expr,
    problem: &OdeProblem,
) -> Result<Option<Expr>, Unsupported> {
    let x = &problem.independent;
    let y = &problem.dependent;
    let (m_y, _) = deriv_rules::differentiate(b, y)?;
    let (n_x, _) = deriv_rules::differentiate(a, x)?;
    let residual = canon(&Expr::add(vec![m_y, Expr::mul(vec![Expr::int(-1), n_x])]))?;
    if !ode::is_zero(&residual) {
        return Ok(None);
    }
    let Some(integral_m) = integrate::basic(b, x, 0)? else {
        return Ok(None);
    };
    let (phi_y, _) = deriv_rules::differentiate(&integral_m, y)?;
    let h_prime = canon(&Expr::add(vec![
        a.clone(),
        Expr::mul(vec![Expr::int(-1), phi_y]),
    ]))?;
    let h = if ode::is_zero(&h_prime) {
        Expr::int(0)
    } else {
        let Some(value) = integrate::basic(&h_prime, y, 0)? else {
            return Ok(None);
        };
        value
    };
    Ok(Some(canon(&Expr::add(vec![integral_m, h]))?))
}

fn implicit_solution(
    problem: &OdeProblem,
    potential: Expr,
) -> Result<Option<OdeSolution>, Unsupported> {
    let relation = Expr::rel(
        crate::ast::RelOp::Eq,
        potential,
        Expr::Symbol(ode_ivp::constant()),
    );
    Ok(Some(ode_ivp::make_solution(
        problem,
        OdeForm::Implicit,
        canon(&relation)?,
        vec![ode_ivp::constant()],
        Vec::new(),
        Vec::new(),
        Completeness::SoundOnly,
    )))
}

fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
