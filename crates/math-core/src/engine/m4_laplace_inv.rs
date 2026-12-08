//! Inverse Laplace transform table and rational partial fractions.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::m4_laplace::num_error;
use super::ode;
use super::ode_ivp;

pub(super) fn inverse_transform(
    body: &Expr,
    s: &SymbolId,
    t: &SymbolId,
) -> Result<Expr, Unsupported> {
    if let Expr::Add(items) = body {
        let terms = items
            .iter()
            .map(|item| inverse_transform(item, s, t))
            .collect::<Result<Vec<_>, _>>()?;
        return canon(&Expr::add(terms));
    }
    if let Some(value) = inverse_table(body, s, t)? {
        return canon(&value);
    }
    inverse_rational(body, s, t)
}

fn inverse_table(expr: &Expr, s: &SymbolId, t: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = extract_rational(expr, s)? else {
        return Ok(None);
    };
    if form.denom.degree() == Some(1) && form.numer.degree().is_none_or(|value| value == 0) {
        let root = form
            .denom
            .coeff(0)
            .neg_val()
            .checked_div(&form.denom.coeff(1));
        let root = root.map_err(num_error)?;
        let constant = form.numer.coeff(0).checked_div(&form.denom.coeff(1));
        let constant = constant.map_err(num_error)?;
        let value = Expr::mul(vec![ode::number(&constant), envelope(&root, t)]);
        return Ok(Some(value));
    }
    if form.denom.degree() == Some(2) {
        let a = form.denom.coeff(2);
        let b = form.denom.coeff(1);
        let c = form.denom.coeff(0);
        let disc = b
            .checked_mul(&b)
            .and_then(|value| {
                c.checked_mul(&Rat::from_i64(4))
                    .and_then(|four| value.checked_sub(&four))
            })
            .map_err(num_error)?;
        if !disc.is_negative() {
            return Ok(None);
        }
        let _ = a;
        return quadratic_inverse(&form.numer, &form.denom, t).map(Some);
    }
    Ok(None)
}

fn repeated_linear_inverse(
    numer: &UniPoly,
    denom: &UniPoly,
    t: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let factors = factor_unipoly(denom)?;
    let [factor] = factors.factors.as_slice() else {
        return Ok(None);
    };
    if factor.poly.degree() != Some(1) || factor.multiplicity == 0 {
        return Ok(None);
    }
    let degree = denom
        .degree()
        .ok_or(Unsupported::OutOfScope("laplace_inverse_form"))?;
    if numer.degree().is_some_and(|value| value >= degree) {
        return Ok(None);
    }
    let slope = factor.poly.coeff(1);
    let root = factor
        .poly
        .coeff(0)
        .neg_val()
        .checked_div(&slope)
        .map_err(num_error)?;
    let mut scale = Rat::one();
    for _ in 0..factor.multiplicity {
        scale = scale.checked_mul(&slope).map_err(num_error)?;
    }
    let inverse_scale = scale.checked_recip().map_err(num_error)?;
    let mut terms = Vec::new();
    let mut derivative = numer.clone();
    for index in 0..degree {
        let value = derivative.eval_rat(&root)?;
        let order = degree - index;
        let mut factorial = Rat::one();
        for factor in 1..order {
            factorial = factorial
                .checked_mul(&Rat::from_i64(factor as i64))
                .map_err(num_error)?;
        }
        let coefficient = value
            .checked_mul(&inverse_scale)
            .and_then(|v| v.checked_div(&factorial))
            .map_err(num_error)?;
        if !coefficient.is_zero() {
            terms.push(Expr::mul(vec![
                ode::number(&coefficient),
                Expr::pow(Expr::Symbol(t.clone()), Expr::int(order as i64 - 1)),
                envelope(&root, t),
            ]));
        }
        derivative = derivative.derivative()?;
    }
    if terms.is_empty() {
        return Ok(None);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

fn inverse_rational(body: &Expr, s: &SymbolId, t: &SymbolId) -> Result<Expr, Unsupported> {
    let Some(form) = extract_rational(body, s)? else {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    };
    let factors = factor_unipoly(&form.denom)?;
    if factors
        .factors
        .iter()
        .any(|factor| factor.poly.degree() != Some(1) || factor.multiplicity != 1)
    {
        if let Some(value) = repeated_linear_inverse(&form.numer, &form.denom, t)? {
            return Ok(value);
        }
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    }
    let mut terms = Vec::new();
    for factor in &factors.factors {
        let Some(degree) = factor.poly.degree() else {
            continue;
        };
        if degree != 1 {
            return Err(Unsupported::OutOfScope("laplace_inverse_form"));
        }
        let root = factor
            .poly
            .coeff(0)
            .neg_val()
            .checked_div(&factor.poly.coeff(1))
            .map_err(num_error)?;
        let numerator = form.numer.eval_rat(&root)?;
        let derivative = form.denom.derivative()?;
        let denominator = derivative.eval_rat(&root)?;
        let coefficient = numerator.checked_div(&denominator).map_err(num_error)?;
        terms.push(Expr::mul(vec![
            ode::number(&coefficient),
            envelope(&root, t),
        ]));
    }
    canon(&Expr::add(terms))
}

fn quadratic_inverse(numer: &UniPoly, denom: &UniPoly, t: &SymbolId) -> Result<Expr, Unsupported> {
    let a = denom.coeff(2);
    let b = denom.coeff(1);
    let c = denom.coeff(0);
    let inverse_a = a.checked_recip().map_err(num_error)?;
    let b = b.checked_mul(&inverse_a).map_err(num_error)?;
    let c = c.checked_mul(&inverse_a).map_err(num_error)?;
    let disc = b
        .checked_mul(&b)
        .and_then(|value| {
            c.checked_mul(&Rat::from_i64(4))
                .and_then(|four| value.checked_sub(&four))
        })
        .map_err(num_error)?;
    if !disc.is_negative() {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    }
    let two = Rat::from_i64(2);
    let alpha = b.neg_val().checked_div(&two).map_err(num_error)?;
    let beta = Expr::mul(vec![
        ode::number(&two.checked_recip().map_err(num_error)?),
        ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]);
    let m = numer.coeff(1).checked_mul(&inverse_a).map_err(num_error)?;
    let n = numer.coeff(0).checked_mul(&inverse_a).map_err(num_error)?;
    let shift = m
        .checked_mul(&alpha)
        .and_then(|value| n.checked_add(&value))
        .map_err(num_error)?;
    let envelope = envelope(&alpha, t);
    let cos = Expr::func(
        FuncKind::Cos,
        vec![Expr::mul(vec![beta.clone(), Expr::Symbol(t.clone())])],
    );
    let sin = Expr::func(
        FuncKind::Sin,
        vec![Expr::mul(vec![beta.clone(), Expr::Symbol(t.clone())])],
    );
    let cosine = Expr::mul(vec![ode::number(&m), envelope.clone(), cos]);
    let sine = Expr::mul(vec![
        ode::number(&shift),
        Expr::mul(vec![Expr::pow(beta.clone(), Expr::int(-1)), envelope, sin]),
    ]);
    canon(&Expr::add(vec![cosine, sine]))
}

fn envelope(root: &Rat, t: &SymbolId) -> Expr {
    Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(root), Expr::Symbol(t.clone())]),
    )
}
