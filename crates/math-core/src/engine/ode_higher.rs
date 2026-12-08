//! Higher-order constant-coefficient ODEs and variation of parameters.

use crate::ast::{
    Completeness, Expr, FuncKind, MathConst, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::ode::{self, OdeProblem};
use super::ode_ivp;

/// Exact constant coefficients `a_n ... a_0` of a homogeneous linear ODE.
pub(super) fn constant_coefficients(problem: &OdeProblem) -> Option<Vec<Rat>> {
    let mut rest = problem.equation.clone();
    let mut coeffs = vec![Rat::zero(); usize::from(problem.order) + 1];
    for current in (1..=problem.order).rev() {
        let (coefficient, tail) =
            ode::linear_form(&rest, &problem.dependent, &problem.independent, current)?;
        coeffs[usize::from(current)] = ode::rat(&coefficient)?;
        rest = Expr::rel(RelOp::Eq, tail, Expr::int(0));
    }
    let (constant, forcing) = ode::split_linear(
        &ode::residual(&rest),
        &Expr::Symbol(problem.dependent.clone()),
    )?;
    coeffs[0] = ode::rat(&constant)?;
    if !ode::is_zero(&forcing) || coeffs.iter().all(Rat::is_zero) {
        return None;
    }
    coeffs.last().filter(|value| !value.is_zero())?;
    Some(coeffs)
}

/// Solves a third- or fourth-order constant-coefficient homogeneous equation.
pub(super) fn solve_higher(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    if !(3..=4).contains(&problem.order) {
        return Ok(None);
    }
    let Some(coeffs) = constant_coefficients(problem) else {
        return Ok(None);
    };
    let poly =
        UniPoly::from_coeffs(coeffs).map_err(|_| Unsupported::OutOfScope("ode_order_budget"))?;
    let factorization = factor_unipoly(&poly)?;
    let mut next = 0u8;
    let mut terms = Vec::new();
    for factor in factorization.factors {
        match factor.poly.degree() {
            None | Some(0) => {}
            Some(1) => {
                let root = factor
                    .poly
                    .coeff(0)
                    .neg_val()
                    .checked_div(&factor.poly.coeff(1))
                    .map_err(ode_ivp::num_error)?;
                push_linear(
                    &mut terms,
                    &problem.independent,
                    ode::number(&root),
                    factor.multiplicity,
                    &mut next,
                );
            }
            Some(2) => push_quadratic(
                &mut terms,
                &problem.independent,
                &factor.poly,
                factor.multiplicity,
                &mut next,
            )?,
            Some(_) => return Err(Unsupported::OutOfScope("ode_higher_order_factor")),
        }
    }
    if terms.is_empty() {
        return Ok(None);
    }
    let constants = (0..next).map(constant_name).collect();
    let value = canon(&Expr::add(terms))?;
    Ok(Some(solution(problem, value, constants)))
}

fn push_linear(
    terms: &mut Vec<Expr>,
    var: &SymbolId,
    root: Expr,
    multiplicity: u32,
    next: &mut u8,
) {
    let x = Expr::Symbol(var.clone());
    let mut polynomial = Vec::new();
    for index in 0..multiplicity {
        polynomial.push(Expr::mul(vec![
            Expr::Symbol(constant_name(*next)),
            Expr::pow(x.clone(), Expr::int(i64::from(index))),
        ]));
        *next += 1;
    }
    let envelope = Expr::pow(Expr::constant(MathConst::E), Expr::mul(vec![root, x]));
    terms.push(Expr::mul(vec![envelope, Expr::add(polynomial)]));
}

fn push_quadratic(
    terms: &mut Vec<Expr>,
    var: &SymbolId,
    poly: &UniPoly,
    multiplicity: u32,
    next: &mut u8,
) -> Result<(), Unsupported> {
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let disc = ode_ivp::sub(
        &ode_ivp::mul(&b, &b)?,
        &ode_ivp::mul(&ode_ivp::mul(&a, &c)?, &Rat::from_i64(4))?,
    )?;
    if disc.is_negative() {
        push_damped(terms, var, &a, &b, &disc, multiplicity, next)?;
        return Ok(());
    }
    let root = ode_ivp::sqrt_expr(&disc)?;
    let two_a = ode_ivp::mul(&a, &Rat::from_i64(2))?;
    let inverse = ode_ivp::recip(&two_a)?;
    for sign in [1, -1] {
        let numerator = if sign == 1 {
            Expr::add(vec![ode::number(&b.neg_val()), root.clone()])
        } else {
            Expr::add(vec![
                ode::number(&b.neg_val()),
                Expr::mul(vec![Expr::int(-1), root.clone()]),
            ])
        };
        let root = Expr::mul(vec![ode::number(&inverse), numerator]);
        push_linear(terms, var, root, multiplicity, next);
    }
    Ok(())
}

fn push_damped(
    terms: &mut Vec<Expr>,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    disc: &Rat,
    multiplicity: u32,
    next: &mut u8,
) -> Result<(), Unsupported> {
    let two_a = ode_ivp::mul(a, &Rat::from_i64(2))?;
    let alpha = ode_ivp::div(&b.neg_val(), &two_a)?;
    let beta = Expr::mul(vec![
        ode::number(&ode_ivp::recip(&two_a)?),
        ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]);
    let x = Expr::Symbol(var.clone());
    let mut cosine = Vec::new();
    let mut sine = Vec::new();
    for index in 0..multiplicity {
        let power = Expr::pow(x.clone(), Expr::int(i64::from(index)));
        cosine.push(Expr::mul(vec![
            Expr::Symbol(constant_name(*next)),
            power.clone(),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![beta.clone(), x.clone()])],
            ),
        ]));
        *next += 1;
        sine.push(Expr::mul(vec![
            Expr::Symbol(constant_name(*next)),
            power,
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![beta.clone(), x.clone()])],
            ),
        ]));
        *next += 1;
    }
    let envelope = Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(&alpha), x]),
    );
    terms.push(Expr::mul(vec![
        envelope,
        Expr::add(vec![Expr::add(cosine), Expr::add(sine)]),
    ]));
    Ok(())
}

fn constant_name(index: u8) -> SymbolId {
    SymbolId::new(format!("C{}", index + 1))
}

fn solution(problem: &OdeProblem, value: Expr, constants: Vec<SymbolId>) -> OdeSolution {
    OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value),
        constants,
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: Completeness::SoundOnly,
    }
}
