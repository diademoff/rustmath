//! Symbolic surd sign, coefficient and root certificates.

use std::collections::BTreeMap;

use crate::ast::{Domain, Expr, FuncKind, RelOp, Root, SymbolId, Unsupported, VerifyFailure};
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;

use super::sym_surd::{Sign, SymQuadSurd, negate, poly_of};

pub(crate) fn sign_of(domain: &Domain, poly: &MultiPoly) -> Option<Sign> {
    if poly.is_zero() {
        return Some(Sign::Zero);
    }
    if let Some(value) = poly.as_constant() {
        return Some(if value.is_positive() {
            Sign::Positive
        } else {
            Sign::Negative
        });
    }
    if let Some(sign) = atom_sign(poly) {
        return Some(sign);
    }
    for constraint in &domain.constraints {
        let (expr, base) = match constraint {
            crate::ast::Constraint::Zero(expr) => (expr, Sign::Zero),
            crate::ast::Constraint::NonZero(expr) => (expr, Sign::NonZero),
            crate::ast::Constraint::Positive(expr) => (expr, Sign::Positive),
            crate::ast::Constraint::NonNegative(expr) => (expr, Sign::NonNegative),
            crate::ast::Constraint::Negative(expr) => (expr, Sign::Negative),
        };
        let Some(known) = poly_of(expr) else { continue };
        if known == *poly {
            return Some(base);
        }
        if let Ok(Some(quotient)) = poly.exact_div_by(&known)
            && let Some(scale) = quotient.as_constant()
        {
            if scale.is_positive() {
                return Some(base);
            }
            if scale.is_negative() {
                return Some(negate(base));
            }
        }
    }
    None
}
pub(crate) fn nonzero(domain: &Domain, poly: &MultiPoly) -> bool {
    if matches!(
        sign_of(domain, poly),
        Some(Sign::Positive | Sign::Negative | Sign::NonZero)
    ) {
        return true;
    }
    domain.constraints.iter().any(|constraint| {
        let crate::ast::Constraint::NonZero(expr) = constraint else {
            return false;
        };
        poly_of(expr).is_some_and(|known| {
            !known.is_zero()
                && (known == *poly
                    || poly
                        .exact_div_by(&known)
                        .is_ok_and(|quotient| quotient.is_some()))
        })
    })
}

/// Sign of a polynomial built only from positive transcendental atoms.
fn atom_sign(poly: &MultiPoly) -> Option<Sign> {
    let mut signs = Vec::new();
    for (monomial, coefficient) in poly.terms() {
        if !monomial.keys().all(is_positive_atom) {
            return None;
        }
        if coefficient.is_zero() {
            return None;
        }
        signs.push(coefficient.is_positive());
    }
    match signs.first() {
        Some(first) if signs.iter().all(|current| current == first) => Some(if *first {
            Sign::Positive
        } else {
            Sign::Negative
        }),
        _ => None,
    }
}

fn is_positive_atom(symbol: &SymbolId) -> bool {
    matches!(symbol.as_str(), "\u{1}pi" | "\u{1}exp")
}
pub(crate) fn coeff(coeffs: &BTreeMap<u32, MultiPoly>, degree: u32) -> MultiPoly {
    coeffs.get(&degree).cloned().unwrap_or_else(MultiPoly::zero)
}
pub(crate) fn discriminant(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> Result<MultiPoly, Unsupported> {
    let square = b.checked_mul(b)?;
    let product = a.checked_mul(c)?;
    let four_ac = MultiPoly::constant(Rat::from_i64(4)).checked_mul(&product)?;
    square.checked_sub(&four_ac)
}
pub(crate) fn equation_coeffs(problem: &Expr, var: &SymbolId) -> Option<BTreeMap<u32, MultiPoly>> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    if let Some(poly) = poly_of(&difference(left, right)) {
        return Some(poly.coeffs_in(var));
    }
    let numerator = super::rational_eval::residual_numerator(left, right)?;
    coeffs_from_numerator(&numerator, var)
}

fn coeffs_from_numerator(
    poly: &super::eval::Polynomial,
    var: &SymbolId,
) -> Option<BTreeMap<u32, MultiPoly>> {
    let mut out: BTreeMap<u32, MultiPoly> = BTreeMap::new();
    for (monomial, coefficient) in poly {
        if !coefficient.b().is_zero() {
            return None;
        }
        let mut term = MultiPoly::constant(coefficient.a().clone());
        let mut power = 0_u32;
        for (symbol, exponent) in monomial {
            let exponent = u32::try_from(*exponent).ok()?;
            if symbol == var {
                power = exponent;
            } else {
                term = term
                    .checked_mul(&MultiPoly::var(symbol.clone()).checked_pow(exponent).ok()?)
                    .ok()?;
            }
        }
        let combined = match out.get(&power) {
            Some(existing) => existing.checked_add(&term).ok()?,
            None => term,
        };
        out.insert(power, combined);
    }
    Some(out)
}
pub(crate) fn inequality_coeffs(
    problem: &Expr,
    var: &SymbolId,
) -> Option<(RelOp, BTreeMap<u32, MultiPoly>)> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    Some((*op, poly_of(&difference(left, right))?.coeffs_in(var)))
}
pub(crate) fn zero_constraints(domain: &Domain) -> Vec<MultiPoly> {
    let mut zeros = domain
        .constraints
        .iter()
        .filter_map(|constraint| match constraint {
            crate::ast::Constraint::Zero(expr) => poly_of(expr),
            _ => None,
        })
        .collect::<Vec<_>>();
    let derived = zeros
        .iter()
        .filter_map(|poly| single_remaining_factor(domain, poly))
        .collect::<Vec<_>>();
    zeros.extend(derived);
    zeros
}

/// From `factor * known_nonzero = 0` derive the remaining factor is zero.
fn single_remaining_factor(domain: &Domain, poly: &MultiPoly) -> Option<MultiPoly> {
    let mut terms = poly.terms().iter();
    let (monomial, coefficient) = terms.next()?;
    if terms.next().is_some() || coefficient.is_zero() {
        return None;
    }
    let mut unknown = Vec::new();
    for var in monomial.keys() {
        let atom = MultiPoly::var(var.clone());
        if !matches!(
            sign_of(domain, &atom),
            Some(Sign::Positive | Sign::Negative | Sign::NonZero)
        ) {
            unknown.push(var.clone());
        }
    }
    let [remaining] = unknown.as_slice() else {
        return None;
    };
    Some(MultiPoly::var(remaining.clone()))
}
pub(crate) fn sym_expr(expr: &Expr) -> Option<SymQuadSurd> {
    SymQuadSurd::from_expr(expr).ok().flatten()
}
pub(crate) fn sym_of(poly: &MultiPoly) -> SymQuadSurd {
    SymQuadSurd::from_poly(poly.clone())
}
pub(crate) fn residual_at(
    coeffs: &BTreeMap<u32, MultiPoly>,
    point: &SymQuadSurd,
) -> Result<SymQuadSurd, Unsupported> {
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    let mut value = SymQuadSurd::zero();
    for current in (0..=degree).rev() {
        value = value.checked_mul(point)?;
        if let Some(poly) = coeffs.get(&current) {
            value = value.checked_add(&SymQuadSurd::from_poly(poly.clone()))?;
        }
    }
    Ok(value)
}

pub(crate) fn check_roots(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    roots: &[Root],
) -> Option<VerifyFailure> {
    roots_inner(problem, domain, var, roots).err()
}
fn roots_inner(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
    roots: &[Root],
) -> Result<(), VerifyFailure> {
    let coeffs = equation_coeffs(problem, var).ok_or(VerifyFailure::NonZeroResidual)?;
    let degree = *coeffs.keys().next_back().unwrap_or(&0);
    if degree > 2 {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let zeros = zero_constraints(domain);
    let mut values = Vec::new();
    for root in roots {
        if has_negative_radicand(&root.expr, domain) {
            return Err(VerifyFailure::InvalidRoot(root.expr.clone()));
        }
        let value =
            sym_expr(&root.expr).ok_or_else(|| VerifyFailure::InvalidRoot(root.expr.clone()))?;
        let residual = residual_at(&coeffs, &value).map_err(|_| VerifyFailure::NonZeroResidual)?;
        if !residual.is_zero_mod(&zeros).unwrap_or(false) {
            return Err(VerifyFailure::NonZeroResidual);
        }
        for _ in 0..root.multiplicity {
            values.push(value.clone());
        }
    }
    match degree {
        1 if values.len() == 1 && roots.len() == 1 && roots[0].multiplicity == 1 => {
            if nonzero(domain, &coeff(&coeffs, 1)) {
                Ok(())
            } else {
                Err(VerifyFailure::NonZeroResidual)
            }
        }
        2 => quadratic_certificate(domain, &coeffs, roots, &values),
        _ => Err(VerifyFailure::VietaMismatch),
    }
}
fn quadratic_certificate(
    domain: &Domain,
    coeffs: &BTreeMap<u32, MultiPoly>,
    roots: &[Root],
    values: &[SymQuadSurd],
) -> Result<(), VerifyFailure> {
    let (a, b, c) = (coeff(coeffs, 2), coeff(coeffs, 1), coeff(coeffs, 0));
    if !nonzero(domain, &a) {
        return Err(VerifyFailure::NonZeroResidual);
    }
    let total = roots
        .iter()
        .map(|root| u32::from(root.multiplicity))
        .sum::<u32>();
    let disc = discriminant(&a, &b, &c).map_err(|_| VerifyFailure::NonZeroResidual)?;
    match sign_of(domain, &disc) {
        Some(Sign::Positive) => {
            let distinct = !args_same(values, values.first());
            (total == 2 && values.len() == 2 && distinct && vieta(&a, &b, &c, values))
                .then_some(())
                .ok_or(VerifyFailure::VietaMismatch)
        }
        Some(Sign::Zero) => {
            let two_a = sym_of(&a).checked_mul(&sym_of(&MultiPoly::constant(Rat::from_i64(2))));
            let expected = two_a.ok().and_then(|d| {
                sym_of(&b)
                    .checked_neg()
                    .and_then(|v| v.checked_div(&d))
                    .ok()
            });
            let double_root = roots.len() == 1 && roots[0].multiplicity == 2;
            (total == 2 && double_root && values.len() == 2 && args_same(values, expected.as_ref()))
                .then_some(())
                .ok_or(VerifyFailure::VietaMismatch)
        }
        _ => Err(VerifyFailure::VietaMismatch),
    }
}
fn has_negative_radicand(expr: &Expr, domain: &Domain) -> bool {
    let negative = |radicand: &Expr| {
        poly_of(radicand).is_some_and(|rad| sign_of(domain, &rad) == Some(Sign::Negative))
    };
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            negative(&args[0]) || args.iter().any(|arg| has_negative_radicand(arg, domain))
        }
        Expr::Pow(base, exponent) => {
            let half = matches!(exponent.as_ref(), Expr::Rat(value)
                if value.numer() == Int::one() && value.denom() == Int::from_i64(2));
            (half && negative(base))
                || has_negative_radicand(base, domain)
                || has_negative_radicand(exponent, domain)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) => {
            items.iter().any(|item| has_negative_radicand(item, domain))
        }
        Expr::Rel(_, left, right) => {
            has_negative_radicand(left, domain) || has_negative_radicand(right, domain)
        }
        _ => false,
    }
}
fn args_same(values: &[SymQuadSurd], expected: Option<&SymQuadSurd>) -> bool {
    let (Some(first), Some(second), Some(expected)) = (values.first(), values.get(1), expected)
    else {
        return false;
    };
    matches!((first.checked_sub(second), first.checked_sub(expected)), (Ok(a), Ok(b)) if a.is_zero() && b.is_zero())
}
fn vieta(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly, values: &[SymQuadSurd]) -> bool {
    let (Ok(sum), Ok(product)) = (
        values[0].checked_add(&values[1]),
        values[0].checked_mul(&values[1]),
    ) else {
        return false;
    };
    let expected_sum = sym_of(b)
        .checked_neg()
        .and_then(|v| v.checked_div(&sym_of(a)));
    let expected_product = sym_of(c).checked_div(&sym_of(a));
    let (Ok(s), Ok(p)) = (expected_sum, expected_product) else {
        return false;
    };
    matches!((sum.checked_sub(&s), product.checked_sub(&p)), (Ok(ds), Ok(dp)) if ds.is_zero() && dp.is_zero())
}

fn difference(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}
#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn x() -> SymbolId {
        SymbolId::new("x")
    }
    fn sq() -> Expr {
        Expr::pow(Expr::sym("x"), Expr::int(2))
    }
    fn equals_zero(left: Expr) -> Expr {
        Expr::rel(RelOp::Eq, left, Expr::int(0))
    }
    fn root(expr: Expr, multiplicity: u8) -> Root {
        Root { expr, multiplicity }
    }
    fn zero_domain(expr: Expr) -> Domain {
        let mut domain = Domain::real();
        domain.insert(crate::ast::Constraint::zero(expr));
        domain
    }
    fn positive_domain(expr: Expr) -> Domain {
        let mut domain = Domain::real();
        domain.insert(crate::ast::Constraint::positive(expr));
        domain
    }
    fn sqrt(inner: Expr) -> Expr {
        Expr::func(FuncKind::Sqrt, vec![inner])
    }
    fn x_squared_plus_one() -> Expr {
        equals_zero(Expr::add(vec![sq(), Expr::int(1)]))
    }

    #[test]
    fn rejects_sqrt_of_negative_one_as_root() {
        let roots = [root(sqrt(Expr::int(-1)), 1)];
        assert!(check_roots(&x_squared_plus_one(), &Domain::real(), &x(), &roots).is_some());
    }

    #[test]
    fn rejects_root_set_for_negative_discriminant() {
        let p = Expr::sym("p");
        let domain = zero_domain(Expr::add(vec![
            Expr::pow(p.clone(), Expr::int(2)),
            Expr::int(1),
        ]));
        let roots = [root(p, 1)];
        assert!(check_roots(&x_squared_plus_one(), &domain, &x(), &roots).is_some());
    }

    #[test]
    fn rejects_unknown_discriminant_sign() {
        let p = Expr::sym("p");
        let problem = equals_zero(Expr::add(vec![
            sq(),
            Expr::mul(vec![Expr::int(-1), p.clone()]),
        ]));
        let roots = [
            root(Expr::mul(vec![Expr::int(-1), sqrt(p.clone())]), 1),
            root(sqrt(p), 1),
        ];
        assert!(check_roots(&problem, &Domain::real(), &x(), &roots).is_some());
    }

    #[test]
    fn accepts_symbolic_roots_with_positive_discriminant() {
        let p = Expr::sym("p");
        let problem = equals_zero(Expr::add(vec![
            sq(),
            Expr::mul(vec![Expr::int(-1), p.clone()]),
        ]));
        let roots = [
            root(Expr::mul(vec![Expr::int(-1), sqrt(p.clone())]), 1),
            root(sqrt(p.clone()), 1),
        ];
        assert!(check_roots(&problem, &positive_domain(p), &x(), &roots).is_none());
    }

    #[test]
    fn accepts_zero_discriminant_double_root() {
        let roots = [root(Expr::int(0), 2)];
        assert!(check_roots(&equals_zero(sq()), &Domain::real(), &x(), &roots).is_none());
    }

    #[test]
    fn discriminant_reports_overflow_instead_of_zero() {
        let base = Expr::pow(Expr::sym("x"), Expr::int(3_000_000_000));
        let Some(b) = MultiPoly::from_expr(&base).ok().flatten() else {
            panic!("expected polynomial");
        };
        assert!(discriminant(&MultiPoly::one(), &b, &MultiPoly::zero()).is_err());
    }
}
