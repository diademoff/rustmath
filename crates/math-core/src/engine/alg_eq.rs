//! Higher-degree polynomial and rational equation kernels for the M2 engine.

use std::collections::BTreeMap;

use crate::ast::{Expr, RelOp, Root, SymbolId, Unsupported};
use crate::canon::{canon, canon_expand};
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::plan;
use super::poly_extract::{self, num_error, rat_expr};

/// Outcome of solving a polynomial equation over the reals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PolySolution {
    /// Every real root, with multiplicity.
    Roots(Vec<Root>),
    /// No real root exists.
    NoSolution,
}

/// Real roots of one polynomial plus a flag for unrepresentable factors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RootExtraction {
    /// Roots and their multiplicities in ascending structural order.
    pub(crate) roots: Vec<(Expr, u8)>,
    /// A non-binomial factor of degree at least three has real roots.
    pub(crate) unresolved_real: bool,
}

/// Splits an equation into its two sides.
pub(crate) fn equation_parts(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => Some((left, right)),
        _ => None,
    }
}

/// Builds the exact residual `left - right`.
pub(crate) fn difference(left: &Expr, right: &Expr) -> Expr {
    Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ])
}

/// Converts a degree-to-coefficient map into a dense polynomial within the M2 degree cap.
pub(crate) fn unipoly_from_map(coefficients: &BTreeMap<u32, Rat>) -> Result<UniPoly, Unsupported> {
    let degree = coefficients.keys().next_back().copied().unwrap_or(0);
    let degree_usize = usize::try_from(degree)
        .map_err(|_| Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
    if degree_usize > crate::poly::unipoly::MAX_POLY_DEGREE {
        return Err(Unsupported::OutOfScope("equation_degree_or_form: M2"));
    }
    let mut values = vec![Rat::zero(); degree_usize + 1];
    for (power, value) in coefficients {
        let index = usize::try_from(*power)
            .map_err(|_| Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
        if index >= values.len() {
            return Err(Unsupported::OutOfScope("equation_degree_or_form: M2"));
        }
        values[index] = value.clone();
    }
    UniPoly::from_coeffs(values)
}

/// Expands an expression into a univariate polynomial in `var`.
pub(crate) fn expression_unipoly(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<UniPoly>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(expr, var)? else {
        return Ok(None);
    };
    unipoly_from_map(&coefficients).map(Some)
}

/// Expands an expression into a univariate polynomial for root finding,
/// clearing any common nonzero constant `QuadSurd` factor.
pub(crate) fn expression_root_unipoly(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<UniPoly>, Unsupported> {
    let Some((coefficients, _)) = super::surd_scale::scaled_univariate_coeffs(expr, var)? else {
        return Ok(None);
    };
    unipoly_from_map(&coefficients).map(Some)
}

/// Extracts every real root of `poly` that fits the supported exact forms.
///
/// # Errors
///
/// Propagates factoring or numeric budget failures.
pub(crate) fn real_roots(poly: &UniPoly) -> Result<RootExtraction, Unsupported> {
    let factorization = factor_unipoly(poly)?;
    let mut merged: BTreeMap<Expr, u8> = BTreeMap::new();
    let mut unresolved_real = false;
    for factor in factorization.factors {
        let multiplicity = u8::try_from(factor.multiplicity).unwrap_or(u8::MAX);
        match factor.poly.degree() {
            None | Some(0) => {}
            Some(1) => {
                let coefficient = factor.poly.coeff(1);
                let constant = factor.poly.coeff(0);
                let root = constant
                    .neg_val()
                    .checked_div(&coefficient)
                    .map_err(num_error)?;
                add_root(&mut merged, rat_expr(&root), multiplicity)?;
            }
            Some(2) => quadratic_roots(&factor.poly, multiplicity, &mut merged)?,
            Some(degree) => {
                let degree = u32::try_from(degree).unwrap_or(u32::MAX);
                match binomial_roots(degree, &factor.poly)? {
                    Some(roots) => {
                        for root in roots {
                            add_root(&mut merged, root, multiplicity)?;
                        }
                    }
                    None => {
                        let special = if degree == 4 {
                            super::m2_poly_special::quartic_roots(&factor.poly)?
                        } else {
                            None
                        };
                        if let Some(roots) = special {
                            for (root, inner) in roots {
                                add_root(&mut merged, root, multiplicity.saturating_mul(inner))?;
                            }
                        } else if crate::verify::fixtures::sturm_real_root_count(&factor.poly)? > 0
                        {
                            unresolved_real = true;
                        }
                    }
                }
            }
        }
    }
    Ok(RootExtraction {
        roots: merged.into_iter().collect(),
        unresolved_real,
    })
}

fn quadratic_roots(
    poly: &UniPoly,
    multiplicity: u8,
    merged: &mut BTreeMap<Expr, u8>,
) -> Result<(), Unsupported> {
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let discriminant = plan::discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(());
    }
    for (root, inner) in plan::quadratic_roots(&a, &b, &discriminant)? {
        add_root(merged, root.to_expr(), multiplicity.saturating_mul(inner))?;
    }
    Ok(())
}

fn add_root(
    merged: &mut BTreeMap<Expr, u8>,
    root: Expr,
    multiplicity: u8,
) -> Result<(), Unsupported> {
    let root = canon(&root)?;
    merged
        .entry(root)
        .and_modify(|value| *value = value.saturating_add(multiplicity))
        .or_insert(multiplicity);
    Ok(())
}

/// Returns the real roots of `a*(x + s)^degree + k`, when that is the form.
fn binomial_roots(degree: u32, poly: &UniPoly) -> Result<Option<Vec<Expr>>, Unsupported> {
    if degree < 3 {
        return Ok(None);
    }
    let deg_usize = usize::try_from(degree).unwrap_or(usize::MAX);
    let lead = poly.coeff(deg_usize);
    if lead.is_zero() {
        return Ok(None);
    }
    let degree_is_binomial =
        |(power, value): (usize, &Rat)| (power == 0 || power == deg_usize) || value.is_zero();
    if poly.coeffs().iter().enumerate().all(degree_is_binomial) {
        let constant = poly.coeff(0);
        if constant.is_zero() {
            return Ok(None);
        }
        return shifted_power_roots(degree, &Rat::zero(), &lead, &constant);
    }
    // Check shifted binomial `lead * (x + s)^degree + k` with `s = coeff(n-1) / (n * lead)`.
    let n_rat = Rat::from_i64(i64::from(degree));
    let shift = poly
        .coeff(deg_usize - 1)
        .checked_div(&lead.checked_mul(&n_rat).map_err(num_error)?)
        .map_err(num_error)?;
    if shift.is_zero() {
        return Ok(None);
    }
    let linear = UniPoly::from_coeffs(vec![shift.clone(), Rat::one()])?;
    let mut pow = UniPoly::one();
    for _ in 0..degree {
        pow = pow.checked_mul(&linear)?;
    }
    let scaled = pow.checked_scale(&lead)?;
    let rem = poly.checked_sub(&scaled)?;
    if rem.degree().is_some_and(|d| d > 0) {
        return Ok(None);
    }
    let k = rem.coeff(0);
    if k.is_zero() {
        return Ok(Some(vec![canon(&rat_expr(&shift.neg_val()))?]));
    }
    shifted_power_roots(degree, &shift, &lead, &k)
}

fn shifted_power_roots(
    degree: u32,
    shift: &Rat,
    lead: &Rat,
    constant: &Rat,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    let target = constant.neg_val().checked_div(lead).map_err(num_error)?;
    let root = Expr::root(Expr::int(i64::from(degree)), rat_expr(&target));
    let wrap = |r: Expr| -> Result<Expr, Unsupported> {
        if shift.is_zero() {
            canon(&r)
        } else {
            canon(&Expr::add(vec![rat_expr(&shift.neg_val()), r]))
        }
    };
    match degree % 2 {
        0 if !target.is_positive() => Ok(Some(Vec::new())),
        0 => Ok(Some(vec![
            wrap(Expr::mul(vec![Expr::int(-1), root.clone()]))?,
            wrap(root)?,
        ])),
        _ => Ok(Some(vec![wrap(root)?])),
    }
}

/// Solves a polynomial equation of degree `3..=8` with exact root forms.
///
/// # Errors
///
/// Returns `"irreducible_high_degree_poly"` when a real root cannot be written
/// in a supported exact form.
pub(crate) fn higher_poly_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<PolySolution, Unsupported> {
    let Some(coefficients) = poly_extract::polynomial_coefficients(problem, var)? else {
        return Err(Unsupported::OutOfScope("method_not_applicable"));
    };
    let poly = unipoly_from_map(&coefficients)?;
    if poly.is_zero() {
        return Err(Unsupported::OutOfScope("method_not_applicable"));
    }
    let extraction = real_roots(&poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    if extraction.roots.is_empty() {
        return Ok(PolySolution::NoSolution);
    }
    Ok(PolySolution::Roots(
        extraction
            .roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
    ))
}

/// Returns the injective odd-root rewrite `x^n = c -> x = root(n, c)`.
///
/// # Errors
///
/// Propagates canonicalization failures.
pub(crate) fn higher_poly_injective(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let Expr::Pow(base, exponent) = left else {
        return Ok(None);
    };
    if !matches!(base.as_ref(), Expr::Symbol(name) if name == var) {
        return Ok(None);
    }
    let Some(degree) = int_value(exponent) else {
        return Ok(None);
    };
    if degree < 3 || degree % 2 == 0 || !right.free_symbols().is_empty() {
        return Ok(None);
    }
    let root = canon(&Expr::root(Expr::int(degree), right.clone()))?;
    Ok(Some(Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root)))
}

fn int_value(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        _ => None,
    }
}

/// True when every guard provably evaluates to a nonzero exact value at `root`.
pub(crate) fn guards_hold(
    guards: &[Expr],
    var: &SymbolId,
    root: &Expr,
) -> Result<bool, Unsupported> {
    for guard in guards {
        let Some(value) = value_at(guard, var, root)? else {
            return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
        };
        if let Some(surd) = crate::canon::surd::QuadSurd::try_from_expr(&value)? {
            let sign = surd
                .sign_real()
                .map_err(|_| Unsupported::OutOfScope("irreducible_high_degree_poly"))?;
            if sign == core::cmp::Ordering::Equal {
                return Ok(false);
            }
            continue;
        }
        if is_zero_value(&value) {
            return Ok(false);
        }
        if let Some(div) = radical_divisor(root)
            && let Some(gpoly) = expression_unipoly(guard, var)?
            && gpoly.checked_gcd(&div)?.degree() == Some(0)
        {
            continue;
        }
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    Ok(true)
}

/// True when substituting `root` into the original equation clears it.
pub(crate) fn residual_is_zero(
    problem: &Expr,
    var: &SymbolId,
    root: &Expr,
) -> Result<bool, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(false);
    };
    let Some(value) = value_at(&difference(left, right), var, root)? else {
        return Ok(false);
    };
    if is_zero_value(&value) {
        return Ok(true);
    }
    if let Some(div) = radical_divisor(root)
        && let Some(form) = crate::poly::rational::extract_rational(&difference(left, right), var)?
        && form.numer.checked_div_rem(&div)?.1.is_zero()
        && form.denom.checked_gcd(&div)?.degree() == Some(0)
    {
        return Ok(true);
    }
    Ok(false)
}

fn radical_divisor(root: &Expr) -> Option<UniPoly> {
    let (neg, inner) = match root {
        Expr::Mul(xs) => match xs.as_slice() {
            [m, r] if *m == Expr::int(-1) => (true, r),
            _ => return None,
        },
        _ => (false, root),
    };
    let Expr::Func(crate::ast::FuncKind::Root, args) = inner else {
        return None;
    };
    let [deg, val] = args.as_slice() else {
        return None;
    };
    let n = usize::try_from(int_value(deg)?).ok()?;
    let mut rad = crate::canon::eval::as_rat(val)?;
    if !(2..=8).contains(&n) || (n % 2 == 0 && rad.is_negative()) {
        return None;
    }
    if neg && n % 2 == 1 {
        rad = rad.neg_val();
    }
    let mut coeffs = vec![Rat::zero(); n + 1];
    coeffs[0] = rad.neg_val();
    coeffs[n] = Rat::one();
    UniPoly::from_coeffs(coeffs).ok()
}

/// Substitutes `root` and canonicalizes; `None` means "not provably constant".
pub(crate) fn value_at(
    expr: &Expr,
    var: &SymbolId,
    root: &Expr,
) -> Result<Option<Expr>, Unsupported> {
    let substituted = substitute(expr, var, root, 0);
    match canon(&canon_expand(&substituted)?) {
        Ok(value) if value.free_symbols().is_empty() => Ok(Some(value)),
        _ => Ok(None),
    }
}

/// True for an exact numeric zero.
pub(crate) fn is_zero_value(value: &Expr) -> bool {
    match value {
        Expr::Int(value) => value.is_zero(),
        Expr::Rat(value) => value.is_zero(),
        _ => false,
    }
}

fn substitute(expr: &Expr, var: &SymbolId, root: &Expr, depth: usize) -> Expr {
    if depth > 128 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(name) if name == var => root.clone(),
        Expr::Pow(base, exponent) => Expr::pow(
            substitute(base, var, root, next),
            substitute(exponent, var, root, next),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, var, root, next))
                .collect(),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, var, root, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| substitute(arg, var, root, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}
