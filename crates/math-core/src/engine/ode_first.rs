//! First-order ODE solvers: exact, separable, linear, homogeneous, Bernoulli.

use crate::ast::{Completeness, Expr, OdeForm, OdeSolution, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_first_exact::{bernoulli, exact_integrating_factor, exact_natural};
use super::ode_ivp;

/// One first-order textbook class in YAML priority order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FirstClass {
    Separable,
    Linear,
    Bernoulli,
    Homogeneous,
    Exact,
}

impl FirstClass {
    pub(super) fn rule(self) -> &'static str {
        match self {
            Self::Separable => "ode_first_separable",
            Self::Linear => "ode_first_linear",
            Self::Bernoulli => "ode_first_bernoulli",
            Self::Homogeneous => "ode_first_homogeneous",
            Self::Exact => "ode_first_exact",
        }
    }
}

/// Solves a first-order ODE with only the requested textbook class.
pub(super) fn solve_class(
    class: FirstClass,
    problem: &OdeProblem,
) -> Result<Option<OdeSolution>, Unsupported> {
    if let Some(sep) = &problem.separated_integrals {
        return match class {
            FirstClass::Separable => super::ode_integral::solve(sep, problem),
            _ => Ok(None),
        };
    }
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
    match class {
        FirstClass::Exact => {
            if let Some(solution) = exact_natural(&a, &b, problem)? {
                return Ok(Some(solution));
            }
            exact_integrating_factor(&a, &b, problem)
        }
        FirstClass::Linear => linear(&a, &b, problem),
        FirstClass::Separable => {
            if exact_natural(&a, &b, problem)?.is_some() || linear(&a, &b, problem)?.is_some() {
                return Ok(None);
            }
            separable(&slope, problem)
        }
        FirstClass::Bernoulli => {
            if ode::contains_symbol(&a, &problem.dependent)
                || ode::is_zero(&a)
                || homogeneous(&slope, problem)?.is_some()
            {
                return Ok(None);
            }
            let b_norm = canon(&Expr::mul(vec![Expr::int(-1), slope.clone()]))?;
            bernoulli(&b_norm, problem)
        }
        FirstClass::Homogeneous => {
            if exact_natural(&a, &b, problem)?.is_some() {
                return Ok(None);
            }
            homogeneous(&slope, problem)
        }
    }
}

/// Solves a first-order ODE with the first matching class.
pub(super) fn solve(
    problem: &OdeProblem,
) -> Result<Option<(FirstClass, OdeSolution)>, Unsupported> {
    let classes = [
        FirstClass::Separable,
        FirstClass::Linear,
        FirstClass::Bernoulli,
        FirstClass::Homogeneous,
        FirstClass::Exact,
    ];
    for class in classes {
        if let Some(solution) = solve_class(class, problem)? {
            return Ok(Some((class, solution)));
        }
    }
    Ok(None)
}

pub(super) fn linear_rhs(p: &Expr, q: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(integral_p) = integrate::basic(p, var, 0)? else {
        return Ok(None);
    };
    let (mu, inverse) = super::m4_ode_support::integrating_factor_pair(&integral_p, var)?;
    let integrand = match canon(q)? {
        Expr::Add(terms) => {
            let mut parts = Vec::with_capacity(terms.len());
            for term in terms {
                parts.push(ode_ivp::normalize_product(&crate::canon::canon_expand(
                    &Expr::mul(vec![mu.clone(), term]),
                )?));
            }
            canon(&Expr::add(parts))?
        }
        other => {
            ode_ivp::normalize_product(&crate::canon::canon_expand(&Expr::mul(vec![mu, other]))?)
        }
    };
    let integral = match integrate::basic(&integrand, var, 0)? {
        Some(value) => value,
        None => {
            let expanded = canon(&ode_ivp::expand_double_sin(&integrand, var))?;
            if expanded == integrand {
                return Ok(None);
            }
            let Some(value) = integrate::basic(&expanded, var, 0)? else {
                return Ok(None);
            };
            value
        }
    };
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

pub(super) fn separate(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<(Expr, Expr)> {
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
            if let Some(pair) = ode_ivp::separate_exp_pow(base, exponent, x, y) {
                return Some(pair);
            }
            if ode::contains_symbol(exponent, x) || ode::contains_symbol(exponent, y) {
                return None;
            }
            let (l, r) = separate(base, x, y)?;
            let exponent = exponent.as_ref().clone();
            Some((Expr::pow(l, exponent.clone()), Expr::pow(r, exponent)))
        }
        Expr::Add(items) => ode_ivp::separate_add(items, x, y),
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
            let roots = ode_ivp::flatten_negative_powers(&g);
            let singular: Vec<Expr> = ode::solve_for_symbol(&roots, y).into_iter().collect();
            return Ok(Some(ode_ivp::separated_solution(problem, rhs, singular)));
        }
        return Ok(None);
    }
    if let Some((coefficient, power)) = ode_ivp::split_power(&g, y) {
        return separable_power(problem, &f, &coefficient, &power);
    }
    let (f, g) = (canon(&f)?, canon(&g)?);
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
    let singular = singular_roots(&ode_ivp::flatten_negative_powers(&g), y);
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

fn singular_roots(expr: &Expr, var: &SymbolId) -> Vec<Expr> {
    let mut out = Vec::new();
    collect_singular_roots(expr, var, &mut out);
    out
}

fn collect_singular_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    if !ode::contains_symbol(expr, var) {
        return;
    }
    if let Some(root) = ode_ivp::linear_exp_root(expr, var) {
        if !out.contains(&root) {
            out.push(root);
        }
        return;
    }
    match expr {
        Expr::Mul(factors) => {
            for factor in factors {
                collect_singular_roots(factor, var, out);
            }
        }
        Expr::Pow(base, exp) => {
            if ode::rat(exp).is_some_and(|p| p.is_positive()) {
                collect_singular_roots(base, var, out);
            }
        }
        _ => {
            if let Ok(Some(poly)) = UniPoly::from_expr(expr, var) {
                for root in poly_rational_roots(&poly) {
                    if !out.contains(&root) {
                        out.push(root);
                    }
                }
            } else if let Some(root) = ode::solve_for_symbol(expr, var)
                && !ode::contains_symbol(&root, var)
                && !out.contains(&root)
            {
                out.push(root);
            }
        }
    }
}

fn poly_rational_roots(poly: &UniPoly) -> Vec<Expr> {
    let Ok((_, coeffs)) = poly.primitive_int_coeffs() else {
        return Vec::new();
    };
    let Some(mut ints) = coeffs
        .iter()
        .map(|c| c.to_i64())
        .collect::<Option<Vec<_>>>()
    else {
        return Vec::new();
    };
    let mut roots = Vec::new();
    while ints.first() == Some(&0) {
        if !roots.contains(&Expr::int(0)) {
            roots.push(Expr::int(0));
        }
        ints.remove(0);
    }
    let (Some(&c0), Some(&cn)) = (ints.first(), ints.last()) else {
        return roots;
    };
    if ints.len() < 2 || cn == 0 {
        return roots;
    }
    for p in int_divisors(c0.abs()) {
        for q in int_divisors(cn.abs()) {
            for sign in [1_i64, -1_i64] {
                let Ok(val) = Rat::new(
                    crate::num::Int::from_i64(sign * p),
                    crate::num::Int::from_i64(q),
                ) else {
                    continue;
                };
                if poly.eval_rat(&val).is_ok_and(|r| r.is_zero()) {
                    let node = ode::number(&val);
                    if !roots.contains(&node) {
                        roots.push(node);
                    }
                }
            }
        }
    }
    roots
}

fn int_divisors(n: i64) -> Vec<i64> {
    if n <= 0 {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut d = 1_i64;
    while d.saturating_mul(d) <= n {
        if n % d == 0 {
            out.push(d);
            if d != n / d {
                out.push(n / d);
            }
        }
        d += 1;
    }
    out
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
