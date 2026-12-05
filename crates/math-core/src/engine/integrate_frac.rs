//! Rational integration by polynomial division and exact partial fractions.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{NumError, Rat};
use crate::poly::factor::factor_unipoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::systems::rref;

/// Integrates a rational function, or returns `None` for non-rational input.
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = extract_rational(body, var)? else {
        return Ok(None);
    };
    if form.numer.is_zero() {
        return Ok(Some(Expr::int(0)));
    }
    let (quotient, remainder) = form.numer.checked_div_rem(&form.denom)?;
    let mut terms = Vec::new();
    if !quotient.is_zero() {
        terms.push(integrate_poly(&quotient, var)?);
    }
    if !remainder.is_zero() {
        terms.push(fraction_part(&remainder, &form.denom, var)?);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

fn integrate_poly(poly: &UniPoly, var: &SymbolId) -> Result<Expr, Unsupported> {
    let mut coefficients = vec![Rat::zero(); poly.degree().unwrap_or(0).saturating_add(2)];
    for (index, coefficient) in poly.coeffs().iter().enumerate() {
        let divisor = Rat::from_i64(
            i64::try_from(index)
                .map_err(|_| Unsupported::OutOfScope("polynomial_degree_exceeded"))?
                + 1,
        );
        coefficients[index + 1] = coefficient.checked_div(&divisor).map_err(num)?;
    }
    canon(&UniPoly::from_coeffs(coefficients)?.to_expr(var))
}

fn fraction_part(
    remainder: &UniPoly,
    denom: &UniPoly,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let Some(degree) = denom.degree() else {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    };
    let factorization = factor_unipoly(denom)?;
    let mut linears = Vec::new();
    let mut quadratics = Vec::new();
    for factor in &factorization.factors {
        match factor.poly.degree() {
            Some(1) => {
                // Linear integration assumes monic factors from factor_unipoly.
                if !factor.poly.coeff(1).is_one() {
                    return Err(Unsupported::OutOfScope("non_monic_factor"));
                }
                for power in 1..=factor.multiplicity {
                    linears.push((factor.poly.clone(), power));
                }
            }
            Some(2) => {
                if !factor.poly.coeff(2).is_one() {
                    return Err(Unsupported::OutOfScope("non_monic_factor"));
                }
                if factor.multiplicity > 1 {
                    return Err(Unsupported::OutOfScope("repeated_irreducible_quadratic"));
                }
                quadratics.push(factor.poly.clone());
            }
            Some(other) if other >= 3 => {
                return Err(Unsupported::OutOfScope(
                    "irreducible_denominator_degree_gt_2",
                ));
            }
            _ => {}
        }
    }
    let unknown_count = linears
        .len()
        .saturating_add(quadratics.len().saturating_mul(2));
    if unknown_count != degree {
        return Err(Unsupported::OutOfScope(
            "irreducible_denominator_degree_gt_2",
        ));
    }
    let columns = basis_columns(denom, &linears, &quadratics)?;
    let solution = solve_system(remainder, &columns, degree)?;
    render_terms(&linears, &quadratics, &solution, var)
}

fn basis_columns(
    denom: &UniPoly,
    linears: &[(UniPoly, u32)],
    quadratics: &[UniPoly],
) -> Result<Vec<UniPoly>, Unsupported> {
    let mut columns = Vec::new();
    for (linear, power) in linears {
        let mut divisor = UniPoly::one();
        for _ in 0..*power {
            divisor = divisor.checked_mul(linear)?;
        }
        let (basis, _) = denom.checked_div_rem(&divisor)?;
        columns.push(basis);
    }
    let x = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()])?;
    for quadratic in quadratics {
        let (shared, _) = denom.checked_div_rem(quadratic)?;
        columns.push(shared.checked_mul(&x)?);
        columns.push(shared);
    }
    Ok(columns)
}

fn solve_system(
    remainder: &UniPoly,
    columns: &[UniPoly],
    degree: usize,
) -> Result<Vec<Rat>, Unsupported> {
    let mut rows = vec![vec![Rat::zero(); columns.len().saturating_add(1)]; degree];
    for (row_index, row) in rows.iter_mut().enumerate() {
        for (column_index, column) in columns.iter().enumerate() {
            row[column_index] = column.coeff(row_index);
        }
        row[columns.len()] = remainder.coeff(row_index);
    }
    let reduced = rref(rows, columns.len())?;
    if reduced.inconsistent || reduced.pivots.len() != columns.len() {
        return Err(Unsupported::OutOfScope("partial_fraction_system_singular"));
    }
    let mut solution = vec![Rat::zero(); columns.len()];
    for (row, column) in reduced.pivots.iter().enumerate() {
        solution[*column] = reduced.matrix[row][columns.len()].clone();
    }
    Ok(solution)
}

fn render_terms(
    linears: &[(UniPoly, u32)],
    quadratics: &[UniPoly],
    solution: &[Rat],
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let mut terms = Vec::new();
    let mut index = 0;
    for (linear, power) in linears {
        let coefficient = solution[index].clone();
        index += 1;
        if coefficient.is_zero() {
            continue;
        }
        let base = linear.to_expr(var);
        let term = if *power == 1 {
            scaled(ln_abs(base), &coefficient)
        } else {
            let exponent = i64::from(*power);
            let scale = coefficient
                .checked_div(&Rat::from_i64(1 - exponent))
                .map_err(num)?;
            scaled(Expr::pow(base, Expr::int(1 - exponent)), &scale)
        };
        terms.push(term);
    }
    for quadratic in quadratics {
        let b = solution[index].clone();
        let c = solution[index + 1].clone();
        index += 2;
        if let Some(term) = quadratic_term(&b, &c, quadratic, var)? {
            terms.push(term);
        }
    }
    canon(&Expr::add(terms))
}

fn quadratic_term(
    b: &Rat,
    c: &Rat,
    quadratic: &UniPoly,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let p = quadratic.coeff(1);
    let q = quadratic.coeff(0);
    let base = quadratic.to_expr(var);
    let mut terms = Vec::new();
    let p_squared = p.checked_mul(&p).map_err(num)?;
    let delta = Rat::from_i64(4)
        .checked_mul(&q)
        .map_err(num)?
        .checked_sub(&p_squared)
        .map_err(num)?;
    if delta.is_zero() {
        return Err(Unsupported::OutOfScope(
            "partial_fraction_denominator_unsupported",
        ));
    }
    if !b.is_zero() {
        let half = b.checked_div(&Rat::from_i64(2)).map_err(num)?;
        let log = if delta.is_positive() {
            Expr::ln(base)
        } else {
            ln_abs(base)
        };
        terms.push(scaled(log, &half));
    }
    let two_c = Rat::from_i64(2).checked_mul(c).map_err(num)?;
    let numerator = two_c
        .checked_sub(&b.checked_mul(&p).map_err(num)?)
        .map_err(num)?;
    if !numerator.is_zero() {
        terms.push(quadratic_residual(&numerator, &p, &delta, var)?);
    }
    if terms.is_empty() {
        return Ok(None);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

fn quadratic_residual(
    numerator: &Rat,
    p: &Rat,
    delta: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let shifted = Expr::add(vec![Expr::mul(vec![Expr::int(2), x]), rat_to_expr(p)]);
    if delta.is_positive() {
        let square = sqrt_expr(delta);
        let argument = Expr::mul(vec![shifted, Expr::pow(square.clone(), Expr::int(-1))]);
        return Ok(Expr::mul(vec![
            rat_to_expr(numerator),
            Expr::pow(square, Expr::int(-1)),
            Expr::func(FuncKind::Atan, vec![argument]),
        ]));
    }
    let square = sqrt_expr(&delta.neg_val());
    let scale = numerator.checked_div(&Rat::from_i64(2)).map_err(num)?;
    let minus = Expr::add(vec![
        shifted.clone(),
        Expr::mul(vec![Expr::int(-1), square.clone()]),
    ]);
    let plus = Expr::add(vec![shifted, square.clone()]);
    let diff_log = Expr::add(vec![
        ln_abs(minus),
        Expr::mul(vec![Expr::int(-1), ln_abs(plus)]),
    ]);
    Ok(Expr::mul(vec![
        rat_to_expr(&scale),
        Expr::pow(square, Expr::int(-1)),
        diff_log,
    ]))
}

fn scaled(value: Expr, scale: &Rat) -> Expr {
    Expr::mul(vec![rat_to_expr(scale), value])
}

fn ln_abs(value: Expr) -> Expr {
    Expr::ln(Expr::func(FuncKind::Abs, vec![value]))
}

fn sqrt_expr(value: &Rat) -> Expr {
    match value.checked_exact_sqrt().ok().flatten() {
        Some(root) => rat_to_expr(&root),
        None => Expr::func(FuncKind::Sqrt, vec![rat_to_expr(value)]),
    }
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
