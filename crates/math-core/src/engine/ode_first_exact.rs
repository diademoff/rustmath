//! First-order exact and Bernoulli solvers (implicit-potential methods).

use crate::ast::{
    Completeness, Expr, FuncKind, MathConst, OdeForm, OdeSolution, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::deriv_rules;
use super::integrate;
use super::ode::{self, OdeProblem};
use super::ode_first::linear_parts;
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
    let Some((mu, inverse, integral)) = linear_parts(&p_linear, &q_linear, &problem.independent)?
    else {
        return Ok(None);
    };
    let exponent = factor.checked_recip().map_err(num_error)?;
    let (singular, excluded) = if power.is_negative() {
        (Vec::new(), vec![Expr::int(0)])
    } else {
        (vec![Expr::int(0)], Vec::new())
    };
    if exponent.is_integer() {
        let value = bernoulli_explicit_value(integral, inverse, &exponent)?;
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
    // Keep the arbitrary constant isolated on the RHS so implicit differentiation eliminates C1.
    let lhs = Expr::add(vec![
        Expr::mul(vec![
            mu,
            Expr::pow(
                Expr::Symbol(problem.dependent.clone()),
                ode::number(&factor),
            ),
        ]),
        Expr::mul(vec![Expr::int(-1), integral]),
    ]);
    let relation = Expr::rel(
        crate::ast::RelOp::Eq,
        lhs,
        Expr::Symbol(ode_ivp::constant()),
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

fn bernoulli_explicit_value(
    integral: Expr,
    inverse: Expr,
    exponent: &Rat,
) -> Result<Expr, Unsupported> {
    let particular = ode_ivp::normalize_product(&Expr::mul(vec![integral, inverse.clone()]));
    let family =
        ode_ivp::normalize_product(&Expr::mul(vec![Expr::Symbol(ode_ivp::constant()), inverse]));
    let v = canon(&Expr::add(vec![particular, family]))?;
    canon(&Expr::pow(v, ode::number(exponent)))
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

/// Enumerates all exact constant roots of a separation divisor, or `None` when not finitely enumerable.
pub(super) fn singular_roots(expr: &Expr, var: &SymbolId) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    collect_singular_roots(expr, var, &mut out)?;
    Some(out)
}

fn collect_singular_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) -> Option<()> {
    if !ode::contains_symbol(expr, var) {
        return (!ode::is_zero(expr)).then_some(());
    }
    if let Some(roots) = ode_ivp::linear_exp_root(expr, var) {
        for root in roots {
            if !out.contains(&root) {
                out.push(root);
            }
        }
        return Some(());
    }
    match expr {
        Expr::Mul(factors) => {
            for factor in factors {
                collect_singular_roots(factor, var, out)?;
            }
            Some(())
        }
        Expr::Pow(base, exp) => {
            if matches!(base.as_ref(), Expr::Const(MathConst::E)) {
                return Some(());
            }
            let power = ode::rat(exp)?;
            if power.is_negative() {
                Some(())
            } else if power.is_positive() {
                collect_singular_roots(base, var, out)
            } else {
                None
            }
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            collect_singular_roots(&args[0], var, out)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            collect_singular_roots(&args[1], var, out)
        }
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            let shifted = Expr::add(vec![args[0].clone(), Expr::int(-1)]);
            collect_singular_roots(&shifted, var, out)
        }
        _ => {
            let poly = UniPoly::from_expr(expr, var).ok()??;
            let roots = poly_rational_roots(&poly);
            if crate::verify::sturm_real_root_count(&poly).ok()? > roots.len() {
                return None;
            }
            for root in roots {
                if !out.contains(&root) {
                    out.push(root);
                }
            }
            Some(())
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

fn num_error(error: crate::num::NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
