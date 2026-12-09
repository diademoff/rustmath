//! Independent Sturm real-root counter over `poly::unipoly::UniPoly`.

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, Unsupported};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Returns `p / gcd(p, p')`, the square-free part of `p`.
pub(crate) fn square_free_part(p: &UniPoly) -> Result<UniPoly, Unsupported> {
    if p.is_zero() {
        return Ok(UniPoly::zero());
    }
    let derivative = p.derivative()?;
    let gcd = p.checked_gcd(&derivative)?;
    if gcd.is_zero() {
        return Ok(p.clone());
    }
    let (quotient, _) = p.checked_div_rem(&gcd)?;
    Ok(quotient)
}

/// Counts distinct real roots of `p`.
pub(crate) fn real_root_count(p: &UniPoly) -> Result<usize, Unsupported> {
    let chain = sturm_chain(p)?;
    let at_neg = variations(&chain, |poly| sign_at(poly, true))?;
    let at_pos = variations(&chain, |poly| sign_at(poly, false))?;
    Ok(at_neg.saturating_sub(at_pos))
}

/// Counts distinct real roots of `p` inside the open interval `(low, high)`.
pub(crate) fn real_root_count_in(p: &UniPoly, low: &Rat, high: &Rat) -> Result<usize, Unsupported> {
    if low >= high {
        return Ok(0);
    }
    let mut stripped = square_free_part(p)?;
    for endpoint in [low, high] {
        if stripped.degree().is_some_and(|d| d > 0) && stripped.eval_rat(endpoint)?.is_zero() {
            let linear = UniPoly::from_coeffs(vec![endpoint.neg_val(), Rat::one()])?;
            let (quotient, _) = stripped.checked_div_rem(&linear)?;
            stripped = quotient;
        }
    }
    let chain = sturm_chain(&stripped)?;
    let at_low = variations(&chain, |poly| sign_at_rat(poly, low))?;
    let at_high = variations(&chain, |poly| sign_at_rat(poly, high))?;
    Ok(at_low.saturating_sub(at_high))
}

/// Returns true when a multivariate polynomial is a nonzero constant or a
/// univariate polynomial with no real root at all.
pub(crate) fn poly_has_no_real_roots(poly: &MultiPoly) -> bool {
    if poly.is_zero() {
        return false;
    }
    if poly.as_constant().is_some() {
        return true;
    }
    let vars = poly
        .terms()
        .keys()
        .flat_map(|monomial| monomial.keys().cloned())
        .collect::<BTreeSet<_>>();
    if vars.len() != 1 {
        return false;
    }
    let Some(var) = vars.into_iter().next() else {
        return false;
    };
    let Ok(Some(uni)) = UniPoly::from_expr(&poly.to_expr(), &var) else {
        return false;
    };
    if uni
        .degree()
        .is_none_or(|degree| degree > crate::poly::unipoly::MAX_POLY_DEGREE)
    {
        return false;
    }
    matches!(real_root_count(&uni), Ok(0))
}

/// Returns true when `expr` is a polynomial with no real root.
pub(crate) fn expr_has_no_real_roots(expr: &Expr) -> bool {
    match MultiPoly::from_expr(expr) {
        Ok(Some(poly)) => poly_has_no_real_roots(&poly),
        _ => false,
    }
}

fn sturm_chain(p: &UniPoly) -> Result<Vec<UniPoly>, Unsupported> {
    let first = square_free_part(p)?;
    if first.is_zero() || first.degree().is_none_or(|degree| degree == 0) {
        return Ok(vec![first]);
    }
    let mut chain = vec![first.clone(), first.derivative()?];
    while let Some(last) = chain.last() {
        if last.is_zero() {
            break;
        }
        let previous = chain.len() - 2;
        let (_, remainder) = chain[previous].checked_div_rem(last)?;
        if remainder.is_zero() {
            break;
        }
        chain.push(remainder.checked_neg()?);
    }
    Ok(chain)
}

fn variations<F>(chain: &[UniPoly], sign: F) -> Result<usize, Unsupported>
where
    F: Fn(&UniPoly) -> Option<Ordering>,
{
    let mut previous: Option<Ordering> = None;
    let mut changes = 0usize;
    for poly in chain {
        let Some(current) = sign(poly) else {
            continue;
        };
        if current == Ordering::Equal {
            continue;
        }
        if let Some(previous) = previous
            && previous != current
        {
            changes += 1;
        }
        previous = Some(current);
    }
    Ok(changes)
}

fn sign_at(poly: &UniPoly, negative_infinity: bool) -> Option<Ordering> {
    let degree = poly.degree()?;
    let sign = poly.lead_sign()?;
    if negative_infinity && !degree.is_multiple_of(2) {
        Some(sign.reverse())
    } else {
        Some(sign)
    }
}

fn sign_at_rat(poly: &UniPoly, value: &Rat) -> Option<Ordering> {
    let evaluated = poly.eval_rat(value).ok()?;
    Some(evaluated.cmp(&Rat::zero()))
}

trait LeadSign {
    fn lead_sign(&self) -> Option<Ordering>;
}

impl LeadSign for UniPoly {
    fn lead_sign(&self) -> Option<Ordering> {
        let lead = self.leading_coeff()?;
        Some(lead.cmp(&Rat::zero()))
    }
}
