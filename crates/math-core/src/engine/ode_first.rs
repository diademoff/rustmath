//! First-order ODE solvers: exact, separable, linear, homogeneous, Bernoulli.

use crate::ast::{Completeness, Expr, MathConst, OdeForm, OdeSolution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;

use super::deriv_rules;
use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_ivp;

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

fn linear_rhs(p: &Expr, q: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(integral_p) = integrate::basic(p, var, 0)? else {
        return Ok(None);
    };
    let e = Expr::constant(MathConst::E);
    let mu = canon(&Expr::pow(e.clone(), integral_p.clone()))?;
    let product = Expr::mul(vec![mu, q.clone()]);
    let integrand = ode_ivp::normalize_product(&canon(&product)?);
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

fn bernoulli_form(b: &Expr, y: &SymbolId) -> Result<Option<(Expr, Expr, Rat)>, Unsupported> {
    let mut p = Expr::int(0);
    let mut rest = Vec::new();
    let items = match b {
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
    let remainder = canon(&Expr::add(rest))?;
    let Some((q, power)) = ode_ivp::split_power(&remainder, y) else {
        return Ok(None);
    };
    if power.is_one() || power.is_zero() || ode::contains_symbol(&q, y) {
        return Ok(None);
    }
    Ok(Some((p, q, power)))
}

fn bernoulli(b: &Expr, problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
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

fn exact_potential(a: &Expr, b: &Expr, problem: &OdeProblem) -> Result<Option<Expr>, Unsupported> {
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
