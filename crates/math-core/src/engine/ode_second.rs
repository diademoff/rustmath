//! Second-order linear constant-coefficient ODEs with undetermined coefficients.

use crate::ast::{
    Completeness, Expr, FuncKind, MathConst, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ode::{self, OdeProblem};
use super::ode_ivp;
use super::ode_ivp::num_error;

const C1: &str = "C1";
const C2: &str = "C2";

/// Exact coefficients of `a*y'' + b*y' + c*y = forcing`.
#[derive(Clone, Debug)]
pub(super) struct Coeffs {
    pub(super) a: Rat,
    pub(super) b: Rat,
    pub(super) c: Rat,
    pub(super) forcing: Expr,
}

pub(super) fn coefficients(
    equation: &Expr,
    dependent: &SymbolId,
    independent: &SymbolId,
) -> Option<Coeffs> {
    let (a, rest) = ode::linear_form(equation, dependent, independent, 2)?;
    let rest_equation = Expr::rel(RelOp::Eq, rest, Expr::int(0));
    let (b, rest) = ode::linear_form(&rest_equation, dependent, independent, 1)?;
    let (c, minus_forcing) = ode::split_linear(&rest, &Expr::Symbol(dependent.clone()))?;
    let a_rat = ode::rat(&a)?;
    let b_rat = ode::rat(&b)?;
    let c_rat = ode::rat(&c)?;
    if a_rat.is_zero() || ode::contains_symbol(&minus_forcing, dependent) {
        return None;
    }
    let (a, b, c) = (a_rat, b_rat, c_rat);
    Some(Coeffs {
        a,
        b,
        c,
        forcing: canon(&Expr::mul(vec![Expr::int(-1), minus_forcing])).ok()?,
    })
}

pub(super) fn solve(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let Some(coeffs) = coefficients(&problem.equation, &problem.dependent, &problem.independent)
    else {
        return Ok(None);
    };
    let homogeneous = homogeneous(&coeffs, &problem.independent)?;
    let Some(particular) = particular(&coeffs, &problem.independent)? else {
        return Ok(None);
    };
    let value = canon(&Expr::add(vec![homogeneous, particular]))?;
    Ok(Some(OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value),
        constants: vec![SymbolId::new(C1), SymbolId::new(C2)],
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: Completeness::Complete,
    }))
}

fn discriminant(coeffs: &Coeffs) -> Result<Rat, Unsupported> {
    let b_squared = ode_ivp::mul(&coeffs.b, &coeffs.b)?;
    let four_ac = ode_ivp::mul(&ode_ivp::mul(&coeffs.a, &coeffs.c)?, &Rat::from_i64(4))?;
    ode_ivp::sub(&b_squared, &four_ac)
}

fn homogeneous(coeffs: &Coeffs, var: &SymbolId) -> Result<Expr, Unsupported> {
    let discriminant = discriminant(coeffs)?;
    let two_a = ode_ivp::mul(&coeffs.a, &Rat::from_i64(2))?;
    let x = Expr::Symbol(var.clone());
    let c1 = Expr::Symbol(SymbolId::new(C1));
    let c2 = Expr::Symbol(SymbolId::new(C2));
    if discriminant.is_negative() {
        let alpha = ode_ivp::div(&coeffs.b.neg_val(), &two_a)?;
        let beta = ode_ivp::sqrt_expr(&discriminant.neg_val())?;
        let beta = Expr::mul(vec![ode::number(&ode_ivp::recip(&two_a)?), beta]);
        let envelope = Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![ode::number(&alpha), x.clone()]),
        );
        let inside = Expr::add(vec![
            Expr::mul(vec![
                c1,
                Expr::func(
                    FuncKind::Cos,
                    vec![Expr::mul(vec![beta.clone(), x.clone()])],
                ),
            ]),
            Expr::mul(vec![
                c2,
                Expr::func(FuncKind::Sin, vec![Expr::mul(vec![beta, x])]),
            ]),
        ]);
        return canon(&Expr::mul(vec![envelope, inside]));
    }
    let root = ode_ivp::sqrt_expr(&discriminant)?;
    if discriminant.is_zero() {
        let r = ode_ivp::div(&coeffs.b.neg_val(), &two_a)?;
        let envelope = Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![ode::number(&r), x.clone()]),
        );
        let polynomial = Expr::add(vec![c1, Expr::mul(vec![c2, x])]);
        return canon(&Expr::mul(vec![envelope, polynomial]));
    }
    let inverse = ode_ivp::recip(&two_a)?;
    let r1 = Expr::mul(vec![
        ode::number(&inverse),
        Expr::add(vec![ode::number(&coeffs.b.neg_val()), root.clone()]),
    ]);
    let r2 = Expr::mul(vec![
        ode::number(&inverse),
        Expr::add(vec![
            ode::number(&coeffs.b.neg_val()),
            Expr::mul(vec![Expr::int(-1), root]),
        ]),
    ]);
    let first = Expr::mul(vec![
        c1,
        Expr::pow(Expr::constant(MathConst::E), Expr::mul(vec![r1, x.clone()])),
    ]);
    let second = Expr::mul(vec![
        c2,
        Expr::pow(Expr::constant(MathConst::E), Expr::mul(vec![r2, x])),
    ]);
    canon(&Expr::add(vec![first, second]))
}

struct Components {
    polynomial: UniPoly,
    exponential: Vec<(Rat, Rat)>,
    trigonometric: Vec<(Rat, Rat, Rat)>,
}

fn decompose(forcing: &Expr, var: &SymbolId) -> Result<Option<Components>, Unsupported> {
    let mut components = Components {
        polynomial: UniPoly::zero(),
        exponential: Vec::new(),
        trigonometric: Vec::new(),
    };
    let items = match forcing {
        Expr::Add(items) => items.as_slice(),
        other => std::slice::from_ref(other),
    };
    for item in items {
        if let Some(poly) = UniPoly::from_expr(item, var)? {
            components.polynomial = components.polynomial.checked_add(&poly)?;
            continue;
        }
        let Some((coefficient, core)) = constant_and_core(item, var) else {
            return Ok(None);
        };
        match core {
            Expr::Pow(base, exponent) if base.as_ref() == &Expr::constant(MathConst::E) => {
                let Some(slope) = linear_slope(&exponent, var)? else {
                    return Ok(None);
                };
                push_exponential(&mut components.exponential, slope, coefficient)?;
            }
            Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) => {
                let [argument] = args.as_slice() else {
                    return Ok(None);
                };
                let Some(slope) = linear_slope(argument, var)? else {
                    return Ok(None);
                };
                push_trigonometric(
                    &mut components.trigonometric,
                    slope,
                    coefficient,
                    kind == FuncKind::Cos,
                )?;
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(components))
}

fn constant_and_core(expr: &Expr, var: &SymbolId) -> Option<(Rat, Expr)> {
    match expr {
        Expr::Mul(items) => {
            let mut coefficient = Rat::one();
            let mut core = Vec::new();
            for item in items {
                if ode::contains_symbol(item, var) {
                    core.push(item.clone());
                } else {
                    coefficient = coefficient.checked_mul(&ode::rat(item)?).ok()?;
                }
            }
            let [single] = core.as_slice() else {
                return None;
            };
            Some((coefficient, single.clone()))
        }
        other => Some((Rat::one(), other.clone())),
    }
}

fn linear_slope(expr: &Expr, var: &SymbolId) -> Result<Option<Rat>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(expr, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(1) || !poly.coeff(0).is_zero() {
        return Ok(None);
    }
    Ok(Some(poly.coeff(1)))
}

fn push_exponential(
    values: &mut Vec<(Rat, Rat)>,
    slope: Rat,
    coefficient: Rat,
) -> Result<(), Unsupported> {
    for (current, total) in values.iter_mut() {
        if *current == slope {
            *total = total.checked_add(&coefficient).map_err(num_error)?;
            return Ok(());
        }
    }
    values.push((slope, coefficient));
    Ok(())
}

fn push_trigonometric(
    values: &mut Vec<(Rat, Rat, Rat)>,
    slope: Rat,
    coefficient: Rat,
    cosine: bool,
) -> Result<(), Unsupported> {
    for (current, cos_total, sin_total) in values.iter_mut() {
        if *current == slope {
            let target = if cosine { cos_total } else { sin_total };
            *target = target.checked_add(&coefficient).map_err(num_error)?;
            return Ok(());
        }
    }
    let (cosine_value, sine_value) = if cosine {
        (coefficient, Rat::zero())
    } else {
        (Rat::zero(), coefficient)
    };
    values.push((slope, cosine_value, sine_value));
    Ok(())
}

fn particular(coeffs: &Coeffs, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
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
    *cell = cell.checked_add(value).map_err(num_error)?;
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

fn solve_linear(matrix: Vec<Vec<Rat>>, rhs: Vec<Rat>) -> Result<Option<Vec<Rat>>, Unsupported> {
    let columns = matrix.first().map_or(0, |row| row.len());
    if columns == 0 {
        return Ok(Some(Vec::new()));
    }
    let mut rows = matrix
        .into_iter()
        .zip(rhs)
        .map(|(mut row, value)| {
            row.push(value);
            row
        })
        .collect::<Vec<_>>();
    let mut pivot_row = 0;
    let mut pivots = Vec::new();
    for column in 0..columns {
        let Some(found) = (pivot_row..rows.len()).find(|index| !rows[*index][column].is_zero())
        else {
            continue;
        };
        rows.swap(pivot_row, found);
        let pivot = rows[pivot_row][column].clone();
        let inverse = pivot.checked_recip().map_err(num_error)?;
        for cell in &mut rows[pivot_row] {
            *cell = cell.checked_mul(&inverse).map_err(num_error)?;
        }
        for index in 0..rows.len() {
            if index == pivot_row || rows[index][column].is_zero() {
                continue;
            }
            let factor = rows[index][column].clone();
            for offset in 0..=columns {
                let term = factor
                    .checked_mul(&rows[pivot_row][offset])
                    .map_err(num_error)?;
                rows[index][offset] = rows[index][offset].checked_sub(&term).map_err(num_error)?;
            }
        }
        pivots.push(column);
        pivot_row += 1;
        if pivot_row == rows.len() {
            break;
        }
    }
    for row in &rows {
        if row[..columns].iter().all(Rat::is_zero) && !row[columns].is_zero() {
            return Ok(None);
        }
    }
    let mut solution = vec![Rat::zero(); columns];
    for (row, column) in pivots.into_iter().enumerate() {
        solution[column] = rows[row][columns].clone();
    }
    Ok(Some(solution))
}
