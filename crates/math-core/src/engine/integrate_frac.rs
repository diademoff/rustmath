//! Rational integration by polynomial division and exact partial fractions.
use super::systems::{rref, system_expr};
use crate::ast::{Answer, Completeness, Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{NumError, Rat};
use crate::poly::factor::factor_unipoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;
use std::collections::BTreeMap;
/// Verified rational decomposition trace.
#[derive(Clone, Debug)]
pub(crate) struct FracTrace {
    pub(crate) integrand: Expr,
    pub(crate) system: Option<(Expr, Answer)>,
    pub(crate) result: Expr,
}
/// Integrates a rational function, or returns `None` for non-rational input.
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    Ok(trace(body, var)?.map(|trace| trace.result))
}
pub(crate) fn trace(body: &Expr, var: &SymbolId) -> Result<Option<FracTrace>, Unsupported> {
    let Some(form) = extract_rational(body, var)? else {
        return Ok(None);
    };
    // A polynomial is a table integral, not a partial-fraction decomposition.
    if form.denom.degree().is_none_or(|degree| degree == 0) {
        return Ok(None);
    }
    if form.numer.is_zero() {
        return Ok(Some(FracTrace {
            integrand: Expr::int(0),
            system: None,
            result: Expr::int(0),
        }));
    }
    let (quotient, remainder) = form.numer.checked_div_rem(&form.denom)?;
    let mut result_terms = Vec::new();
    let mut integrand_terms = Vec::new();
    let mut system = None;
    if !quotient.is_zero() {
        result_terms.push(super::steps_m3_integral::integrate_poly(&quotient, var)?);
        integrand_terms.push(quotient.to_expr(var));
    }
    if !remainder.is_zero() {
        let fraction = fraction_part(body, &remainder, &form.denom, var)?;
        result_terms.push(fraction.integrated);
        integrand_terms.push(fraction.integrand);
        system = Some(fraction.system);
    }
    Ok(Some(FracTrace {
        integrand: canon(&Expr::add(integrand_terms))?,
        system,
        result: canon(&Expr::add(result_terms))?,
    }))
}
struct Fraction {
    integrated: Expr,
    integrand: Expr,
    system: (Expr, Answer),
}
fn fraction_part(
    body: &Expr,
    remainder: &UniPoly,
    denom: &UniPoly,
    var: &SymbolId,
) -> Result<Fraction, Unsupported> {
    let Some(degree) = denom.degree() else {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    };
    let factors = factor_denom_with_hints(body, denom, var)?;
    let mut linears = Vec::new();
    let mut quadratics = Vec::new();
    for (poly, multiplicity) in &factors {
        match poly.degree() {
            Some(1) => {
                // Linear integration assumes monic factors from factor_unipoly.
                if !poly.coeff(1).is_one() {
                    return Err(Unsupported::OutOfScope("non_monic_factor"));
                }
                for power in 1..=*multiplicity {
                    linears.push((poly.clone(), power));
                }
            }
            Some(2) => {
                if !poly.coeff(2).is_one() {
                    return Err(Unsupported::OutOfScope("non_monic_factor"));
                }
                if *multiplicity > 2 {
                    return Err(Unsupported::OutOfScope("repeated_irreducible_quadratic"));
                }
                for power in 1..=*multiplicity {
                    quadratics.push((poly.clone(), power));
                }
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
    let (integrated, integrand) = render_decomposition(&linears, &quadratics, &solution, var)?;
    let system = coefficient_system(&columns, &solution, remainder, degree)?;
    Ok(Fraction {
        integrated,
        integrand,
        system,
    })
}
fn basis_columns(
    denom: &UniPoly,
    linears: &[(UniPoly, u32)],
    quadratics: &[(UniPoly, u32)],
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
    for (quadratic, power) in quadratics {
        let mut divisor = UniPoly::one();
        for _ in 0..*power {
            divisor = divisor.checked_mul(quadratic)?;
        }
        let (shared, _) = denom.checked_div_rem(&divisor)?;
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
fn render_decomposition(
    linears: &[(UniPoly, u32)],
    quadratics: &[(UniPoly, u32)],
    solution: &[Rat],
    var: &SymbolId,
) -> Result<(Expr, Expr), Unsupported> {
    let x = Expr::Symbol(var.clone());
    let mut integrated = Vec::new();
    let mut integrand = Vec::new();
    let mut index = 0;
    for (linear, power) in linears {
        let coefficient = solution[index].clone();
        index += 1;
        if coefficient.is_zero() {
            continue;
        }
        let base = linear.to_expr(var);
        let term = if *power == 1 {
            scaled(ln_abs(base.clone()), &coefficient)
        } else {
            let exponent = i64::from(*power);
            let scale = coefficient
                .checked_div(&Rat::from_i64(1 - exponent))
                .map_err(num)?;
            scaled(Expr::pow(base.clone(), Expr::int(1 - exponent)), &scale)
        };
        integrated.push(term);
        let denominator = Expr::pow(base, Expr::int(-i64::from(*power)));
        integrand.push(Expr::mul(vec![rat_to_expr(&coefficient), denominator]));
    }
    for (quadratic, power) in quadratics {
        let b = solution[index].clone();
        let c = solution[index + 1].clone();
        index += 2;
        let term = if *power == 1 {
            quadratic_term(&b, &c, quadratic, var)?
        } else {
            quadratic_sq_term(&b, &c, quadratic, var)?
        };
        if let Some(term) = term {
            integrated.push(term);
        }
        if !(b.is_zero() && c.is_zero()) {
            let numerator = Expr::add(vec![
                Expr::mul(vec![rat_to_expr(&b), x.clone()]),
                rat_to_expr(&c),
            ]);
            integrand.push(Expr::mul(vec![
                numerator,
                Expr::pow(quadratic.to_expr(var), Expr::int(-i64::from(*power))),
            ]));
        }
    }
    Ok((
        canon(&Expr::add(integrated))?,
        canon(&Expr::add(integrand))?,
    ))
}
/// Builds the exact coefficient system `Σ column_j * A_j = remainder`.
fn coefficient_system(
    columns: &[UniPoly],
    solution: &[Rat],
    remainder: &UniPoly,
    degree: usize,
) -> Result<(Expr, Answer), Unsupported> {
    let vars: Vec<SymbolId> = (0..columns.len())
        .map(|index| {
            let name = u8::try_from(index)
                .ok()
                .filter(|&i| i < 26)
                .map_or_else(|| format!("A{index}"), |i| ((b'A' + i) as char).to_string());
            SymbolId::new(name)
        })
        .collect();
    let mut rows = vec![vec![Rat::zero(); columns.len().saturating_add(1)]; degree];
    for (row_index, row) in rows.iter_mut().enumerate() {
        for (column_index, column) in columns.iter().enumerate() {
            row[column_index] = column.coeff(row_index);
        }
        row[columns.len()] = remainder.coeff(row_index);
    }
    // The independent system verifier needs at least two equations.
    if rows.len() < 2 && !rows.is_empty() {
        let repeated = rows[0].clone();
        rows.push(repeated);
    }
    let problem = system_expr(&vars, &rows);
    let assignments: BTreeMap<SymbolId, Expr> = vars
        .iter()
        .zip(solution)
        .map(|(var, value)| (var.clone(), rat_to_expr(value)))
        .collect();
    Ok((
        problem,
        Answer::SystemSolution {
            assignments,
            free_vars: Vec::new(),
            completeness: Completeness::SoundOnly,
        },
    ))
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

/// Integrates `(b*x + c) / (x^2 + p*x + q)^2` by splitting `(b/2)*(2x + p) + (c - b*p/2)`.
fn quadratic_sq_term(
    b: &Rat,
    c: &Rat,
    quadratic: &UniPoly,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    if b.is_zero() && c.is_zero() {
        return Ok(None);
    }
    let p = quadratic.coeff(1);
    let base = quadratic.to_expr(var);
    let mut terms = Vec::new();
    if !b.is_zero() {
        let neg_half = b.neg_val().checked_div(&Rat::from_i64(2)).map_err(num)?;
        terms.push(scaled(Expr::pow(base.clone(), Expr::int(-1)), &neg_half));
    }
    let rem = c
        .checked_sub(
            &b.checked_mul(&p)
                .map_err(num)?
                .checked_div(&Rat::from_i64(2))
                .map_err(num)?,
        )
        .map_err(num)?;
    if !rem.is_zero() {
        let inv_sq = Expr::pow(base, Expr::int(-2));
        let Some(part) = super::integrate_trig_sub::integrate(&inv_sq, var)? else {
            return Err(Unsupported::OutOfScope("repeated_irreducible_quadratic"));
        };
        terms.push(scaled(part, &rem));
    }
    Ok(Some(crate::canon::canon_expand(&Expr::add(terms))?))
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
fn factor_denom_with_hints(
    body: &Expr,
    denom: &UniPoly,
    var: &SymbolId,
) -> Result<Vec<(UniPoly, u32)>, Unsupported> {
    let direct = factor_unipoly(denom)?;
    if direct.factors.iter().all(|f| f.poly.degree() <= Some(2)) {
        return Ok(direct
            .factors
            .into_iter()
            .map(|f| (f.poly, f.multiplicity))
            .collect());
    }
    let mut hints = Vec::new();
    collect_denom_factors(body, var, &mut hints);
    if hints.len() < 2 {
        return Ok(direct
            .factors
            .into_iter()
            .map(|f| (f.poly, f.multiplicity))
            .collect());
    }
    let mut merged: Vec<(UniPoly, u32)> = Vec::new();
    let mut prod = UniPoly::one();
    for (poly, mult) in hints {
        let fz = factor_unipoly(&poly)?;
        for factor in fz.factors {
            let count = factor.multiplicity.saturating_mul(mult);
            for _ in 0..count {
                prod = prod.checked_mul(&factor.poly)?;
            }
            if let Some(existing) = merged.iter_mut().find(|(p, _)| *p == factor.poly) {
                existing.1 = existing.1.saturating_add(count);
            } else {
                merged.push((factor.poly, count));
            }
        }
    }
    let Some(lead) = denom.leading_coeff().cloned() else {
        return Ok(direct
            .factors
            .into_iter()
            .map(|f| (f.poly, f.multiplicity))
            .collect());
    };
    if prod.checked_scale(&lead)? == *denom {
        return Ok(merged);
    }
    Ok(direct
        .factors
        .into_iter()
        .map(|f| (f.poly, f.multiplicity))
        .collect())
}

fn collect_denom_factors(expr: &Expr, var: &SymbolId, out: &mut Vec<(UniPoly, u32)>) {
    match expr {
        Expr::Mul(items) => {
            for item in items {
                collect_denom_factors(item, var, out);
            }
        }
        Expr::Pow(base, exp) => {
            let Some(k) = (match exp.as_ref() {
                Expr::Int(v) => v.to_i64().filter(|&n| n < 0),
                _ => None,
            }) else {
                return;
            };
            let mult = u32::try_from(k.unsigned_abs()).unwrap_or(1);
            if let Expr::Mul(factors) = base.as_ref() {
                for factor in factors {
                    collect_denom_factors(
                        &Expr::pow(factor.clone(), Expr::int(-i64::from(mult))),
                        var,
                        out,
                    );
                }
                return;
            }
            if let Ok(Some(poly)) = UniPoly::from_expr(base, var)
                && poly.degree().is_some_and(|d| d >= 1)
            {
                out.push((poly, mult));
            }
        }
        _ => {}
    }
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
