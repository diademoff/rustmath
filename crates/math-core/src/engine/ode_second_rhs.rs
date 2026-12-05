//! Second-order particular-solution builders (undetermined coefficients).

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ode;
use super::ode_ivp;
use super::ode_second::{Coeffs, decompose, solve_linear};

pub(super) struct Components {
    pub(super) polynomial: UniPoly,
    pub(super) exponential: Vec<(Rat, Rat)>,
    pub(super) trigonometric: Vec<(Rat, Rat, Rat)>,
}

pub(super) fn particular(coeffs: &Coeffs, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(components) = decompose(&coeffs.forcing, var)? else {
        return Ok(None);
    };
    let mut terms = Vec::new();
    let polynomial = polynomial_particular(coeffs, &components.polynomial, var)?;
    terms.push(polynomial);
    for (slope, coefficient) in &components.exponential {
        terms.push(exponential_particular(coeffs, slope, coefficient, var)?);
    }
    for (slope, cosine, sine) in &components.trigonometric {
        terms.push(trigonometric_particular(coeffs, slope, cosine, sine, var)?);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

fn polynomial_particular(
    coeffs: &Coeffs,
    polynomial: &UniPoly,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let Some(degree) = polynomial.degree() else {
        return Ok(Expr::int(0));
    };
    let shift = if coeffs.c.is_zero() {
        if coeffs.b.is_zero() { 2 } else { 1 }
    } else {
        0
    };
    let unknown = degree.saturating_add(1);
    let rows = degree.saturating_add(shift).saturating_add(1);
    let mut matrix = vec![vec![Rat::zero(); unknown]; rows];
    for column in 0..unknown {
        let power = column.saturating_add(shift);
        let k = Rat::from_i64(power as i64);
        add_entry(&mut matrix, power, column, &coeffs.c)?;
        if power > 0 {
            let value = ode_ivp::mul(&coeffs.b, &k)?;
            add_entry(&mut matrix, power - 1, column, &value)?;
        }
        if power > 1 {
            let value = ode_ivp::mul(
                &ode_ivp::mul(&coeffs.a, &k)?,
                &Rat::from_i64((power - 1) as i64),
            )?;
            add_entry(&mut matrix, power - 2, column, &value)?;
        }
    }
    let mut rhs = Vec::with_capacity(rows);
    for row in 0..rows {
        rhs.push(polynomial.coeff(row));
    }
    let Some(solution) = solve_linear(matrix, rhs)? else {
        return Ok(Expr::int(0));
    };
    let mut terms = Vec::new();
    for (column, value) in solution.iter().enumerate() {
        if value.is_zero() {
            continue;
        }
        let power = column.saturating_add(shift);
        let monomial = if power == 0 {
            Expr::int(1)
        } else {
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(power as i64))
        };
        terms.push(Expr::mul(vec![ode::number(value), monomial]));
    }
    Ok(Expr::add(terms))
}

fn add_entry(
    matrix: &mut [Vec<Rat>],
    row: usize,
    column: usize,
    value: &Rat,
) -> Result<(), Unsupported> {
    let cell = &mut matrix[row][column];
    *cell = cell.checked_add(value).map_err(ode_ivp::num_error)?;
    Ok(())
}

fn exponential_particular(
    coeffs: &Coeffs,
    slope: &Rat,
    coefficient: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let characteristic = ode_ivp::add(
        &ode_ivp::add(
            &ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, slope)?,
            &ode_ivp::mul(&coeffs.b, slope)?,
        )?,
        &coeffs.c,
    )?;
    let (amplitude, multiplicity) = if !characteristic.is_zero() {
        (ode_ivp::div(coefficient, &characteristic)?, 0)
    } else {
        let derivative = ode_ivp::add(
            &ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, &Rat::from_i64(2))?,
            &coeffs.b,
        )?;
        if derivative.is_zero() {
            (
                ode_ivp::div(coefficient, &ode_ivp::mul(&coeffs.a, &Rat::from_i64(2))?)?,
                2,
            )
        } else {
            (ode_ivp::div(coefficient, &derivative)?, 1)
        }
    };
    let exponential = Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(slope), Expr::Symbol(var.clone())]),
    );
    canon(&Expr::mul(vec![
        ode::number(&amplitude),
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(multiplicity)),
        exponential,
    ]))
}

fn trigonometric_particular(
    coeffs: &Coeffs,
    slope: &Rat,
    cosine: &Rat,
    sine: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let diagonal = ode_ivp::sub(
        &coeffs.c,
        &ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, slope)?,
    )?;
    let cross = ode_ivp::mul(&coeffs.b, slope)?;
    let resonance = diagonal.is_zero() && cross.is_zero();
    let negative_cross = ode_ivp::mul(&cross, &Rat::from_i64(-1))?;
    let twice = ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, &Rat::from_i64(2))?;
    let negative_twice = ode_ivp::mul(&twice, &Rat::from_i64(-1))?;
    let (matrix, multiplicity) = if resonance {
        (
            vec![
                vec![coeffs.b.clone(), twice],
                vec![negative_twice, coeffs.b.clone()],
            ],
            1,
        )
    } else {
        (
            vec![
                vec![diagonal.clone(), cross],
                vec![negative_cross, diagonal],
            ],
            0,
        )
    };
    let Some(solution) = solve_linear(matrix, vec![cosine.clone(), sine.clone()])? else {
        return Ok(Expr::int(0));
    };
    let inner = Expr::add(vec![
        Expr::mul(vec![
            ode::number(&solution[0]),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![
                    ode::number(slope),
                    Expr::Symbol(var.clone()),
                ])],
            ),
        ]),
        Expr::mul(vec![
            ode::number(&solution[1]),
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![
                    ode::number(slope),
                    Expr::Symbol(var.clone()),
                ])],
            ),
        ]),
    ]);
    canon(&Expr::mul(vec![
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(multiplicity)),
        inner,
    ]))
}
