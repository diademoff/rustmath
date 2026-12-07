//! Complex polynomial roots via exact rational factorization.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, Completeness, Expr, Obligation, RelOp, Root, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::alg_eq::expression_unipoly;
use super::kernels::{KernelOutcome, outcome};
use super::plan;
use super::poly_extract::{equation_residual, num_error, rat_expr};

/// Solves one linear factor `c1*x + c0` over the rationals.
fn linear_root(poly: &UniPoly) -> Result<Expr, Unsupported> {
    let slope = poly.coeff(1);
    let constant = poly.coeff(0);
    let root = constant.neg_val().checked_div(&slope).map_err(num_error)?;
    Ok(rat_expr(&root))
}

/// Solves one irreducible quadratic factor, real or complex.
fn quad_roots(poly: &UniPoly) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let four = Rat::from_i64(4);
    let discriminant = b
        .checked_mul(&b)
        .map_err(num_error)?
        .checked_sub(
            &a.checked_mul(&c)
                .map_err(num_error)?
                .checked_mul(&four)
                .map_err(num_error)?,
        )
        .map_err(num_error)?;
    if discriminant.is_negative() {
        return complex_pair(&a, &b, &discriminant);
    }
    Ok(plan::quadratic_roots(&a, &b, &discriminant)?
        .into_iter()
        .map(|(surd, multiplicity)| (surd.to_expr(), multiplicity))
        .collect())
}

/// Builds the conjugate pair `(-b +/- i*sqrt(|D|)) / 2a`.
fn complex_pair(a: &Rat, b: &Rat, discriminant: &Rat) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let two_a = a.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let re = QuadSurd::from_rat(&b.neg_val().checked_div(&two_a).map_err(num_error)?);
    let imag = QuadSurd::from_sqrt_rat(&discriminant.neg_val())?
        .checked_div(&QuadSurd::from_rat(&two_a))?;
    let plus = super::complex::complex_expr(&re, &imag);
    let minus = super::complex::complex_expr(&re, &super::complex::neg_surd(&imag)?);
    Ok(vec![(plus, 1), (minus, 1)])
}

/// Factors the polynomial and solves every linear and quadratic factor.
fn factor_roots(poly: &UniPoly) -> Result<Vec<(Expr, u8)>, Unsupported> {
    let factorization = factor_unipoly(poly)?;
    let mut roots = Vec::new();
    for factor in &factorization.factors {
        let multiplicity = u8::try_from(factor.multiplicity)
            .map_err(|_| Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
        match factor.poly.degree() {
            None | Some(0) => {}
            Some(1) => roots.push((linear_root(&factor.poly)?, multiplicity)),
            Some(2) => {
                for (expr, inner) in quad_roots(&factor.poly)? {
                    let total = inner
                        .checked_mul(multiplicity)
                        .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
                    roots.push((expr, total));
                }
            }
            Some(_) => {
                return Err(Unsupported::OutOfScope("complex_irreducible_deg_gt_2"));
            }
        }
    }
    Ok(roots)
}

/// Emits the complete complex root set for a degree `2..=8` polynomial.
pub(crate) fn poly_roots_kernel(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(residual) = equation_residual(problem) else {
        return Ok(None);
    };
    let Some(poly) = expression_unipoly(&residual, var)? else {
        return Ok(None);
    };
    let Some(degree) = poly.degree() else {
        return Ok(None);
    };
    if !(2..=8).contains(&degree) {
        return Ok(None);
    }
    let degree_u8 =
        u8::try_from(degree).map_err(|_| Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
    let mut merged: BTreeMap<Expr, u8> = BTreeMap::new();
    for (expr, multiplicity) in factor_roots(&poly)? {
        let entry = merged.entry(expr).or_insert(0);
        *entry = entry
            .checked_add(multiplicity)
            .ok_or(Unsupported::OutOfScope("equation_degree_or_form: M2"))?;
    }
    let roots: Vec<Root> = merged
        .into_iter()
        .map(|(expr, multiplicity)| Root { expr, multiplicity })
        .collect();
    let answer = Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    };
    let mut result = outcome(
        current.clone(),
        Obligation::RootIsolation { degree: degree_u8 },
        Some(answer),
        Vec::new(),
    );
    result.step.rule = Some("complex_poly_roots");
    if let Some(first) = discriminant_step(&poly, &residual, current)? {
        let settled = first.after.clone();
        let mut last = result.step;
        last.after = settled;
        result.step = first;
        result.extra_steps = vec![(None, last)];
    }
    Ok(Some(result))
}

/// Emits the standard form and negative discriminant of a quadratic.
fn discriminant_step(
    poly: &UniPoly,
    residual: &Expr,
    current: &Expr,
) -> Result<Option<super::kernels::KernelStep>, Unsupported> {
    if poly.degree() != Some(2) {
        return Ok(None);
    }
    let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
    let discriminant = b
        .checked_mul(&b)
        .map_err(num_error)?
        .checked_sub(
            &crate::num::Rat::from_i64(4)
                .checked_mul(&a.checked_mul(&c).map_err(num_error)?)
                .map_err(num_error)?,
        )
        .map_err(num_error)?;
    let standard = crate::canon::canon_expand(residual)?;
    let standard_eq = Expr::rel(RelOp::Eq, standard, Expr::int(0));
    let detail = super::m4_complex_steps::calculation(rat_expr(&discriminant));
    if super::m4_complex_steps::meaningful(&standard_eq, current) {
        return Ok(Some(super::m4_complex_steps::algebra_step(
            standard_eq,
            detail,
            "complex_poly_roots",
        )));
    }
    Ok(Some(super::m4_series_conic_steps::conclusion(
        current.clone(),
        Obligation::EqAddSub,
        Some(detail),
        "complex_poly_roots",
    )))
}
