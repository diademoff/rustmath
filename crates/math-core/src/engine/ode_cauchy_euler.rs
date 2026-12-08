//! Cauchy-Euler (equidimensional) second-order linear ODEs.

use crate::ast::{
    Completeness, Expr, FuncKind, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::ode::{self, OdeProblem};
use super::ode_ivp;

const C1: &str = "C1";
const C2: &str = "C2";

/// True when the equation is a second-order Cauchy-Euler equation.
pub(super) fn is_cauchy_euler(problem: &OdeProblem) -> bool {
    cauchy_coefficients(problem).is_some()
}

/// Constants `(A, B, C)` of `A*x^2*y'' + B*x*y' + C*y = 0`.
fn cauchy_coefficients(problem: &OdeProblem) -> Option<(Rat, Rat, Rat)> {
    if problem.order != 2 {
        return None;
    }
    let (second, rest) = ode::linear_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        2,
    )?;
    let rest_eq = Expr::rel(RelOp::Eq, rest, Expr::int(0));
    let (first, rest) = ode::linear_form(&rest_eq, &problem.dependent, &problem.independent, 1)?;
    let (constant, forcing) = ode::split_linear(&rest, &Expr::Symbol(problem.dependent.clone()))?;
    if !ode::is_zero(&forcing) || ode::contains_symbol(&constant, &problem.independent) {
        return None;
    }
    let a = power_constant(&second, &problem.independent, 2)?;
    let b = power_constant(&first, &problem.independent, 1)?;
    let c = ode::rat(&constant)?;
    (!a.is_zero()).then_some((a, b, c))
}

/// Extracts `k` from an expression exactly equal to `k*x^power`.
fn power_constant(expr: &Expr, var: &SymbolId, power: u32) -> Option<Rat> {
    let (coefficient, actual) = ode_ivp::split_power(expr, var)?;
    if actual != Rat::from_i64(i64::from(power)) {
        return None;
    }
    ode::rat(&coefficient)
}

/// Solves a Cauchy-Euler equation.
pub(super) fn solve(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    let Some((a, b, c)) = cauchy_coefficients(problem) else {
        return Ok(None);
    };
    let two_a = ode_ivp::mul(&a, &Rat::from_i64(2))?;
    let linear = ode_ivp::sub(&b, &a)?;
    let disc = ode_ivp::sub(
        &ode_ivp::mul(&linear, &linear)?,
        &ode_ivp::mul(&ode_ivp::mul(&a, &c)?, &Rat::from_i64(4))?,
    )?;
    let x = Expr::Symbol(problem.independent.clone());
    let value = if disc.is_zero() {
        repeated_value(&problem.independent, &linear, &two_a, x)?
    } else if disc.is_negative() {
        complex_value(&problem.independent, &linear, &two_a, &disc, x)?
    } else {
        real_value(&linear, &two_a, &disc, x)?
    };
    Ok(Some(solution(problem, value)))
}

fn repeated_value(
    variable: &SymbolId,
    linear: &Rat,
    two_a: &Rat,
    x: Expr,
) -> Result<Expr, Unsupported> {
    let root = ode_ivp::div(&linear.neg_val(), two_a)?;
    let envelope = Expr::pow(x, ode::number(&root));
    let logarithm = Expr::func(FuncKind::Ln, vec![Expr::Symbol(variable.clone())]);
    let polynomial = Expr::add(vec![
        Expr::Symbol(SymbolId::new(C1)),
        Expr::mul(vec![Expr::Symbol(SymbolId::new(C2)), logarithm]),
    ]);
    canon(&Expr::mul(vec![envelope, polynomial]))
}

fn complex_value(
    variable: &SymbolId,
    linear: &Rat,
    two_a: &Rat,
    disc: &Rat,
    x: Expr,
) -> Result<Expr, Unsupported> {
    let alpha = ode_ivp::div(&linear.neg_val(), two_a)?;
    let beta = Expr::mul(vec![
        ode::number(&ode_ivp::recip(two_a)?),
        ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]);
    let logarithm = Expr::func(FuncKind::Ln, vec![Expr::Symbol(variable.clone())]);
    let envelope = Expr::pow(x, ode::number(&alpha));
    let inside = Expr::add(vec![
        Expr::mul(vec![
            Expr::Symbol(SymbolId::new(C1)),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![beta.clone(), logarithm.clone()])],
            ),
        ]),
        Expr::mul(vec![
            Expr::Symbol(SymbolId::new(C2)),
            Expr::func(FuncKind::Sin, vec![Expr::mul(vec![beta, logarithm])]),
        ]),
    ]);
    canon(&Expr::mul(vec![envelope, inside]))
}

fn real_value(linear: &Rat, two_a: &Rat, disc: &Rat, x: Expr) -> Result<Expr, Unsupported> {
    let root = ode_ivp::sqrt_expr(disc)?;
    let inverse = ode_ivp::recip(two_a)?;
    let r1 = Expr::mul(vec![
        ode::number(&inverse),
        Expr::add(vec![ode::number(&linear.neg_val()), root.clone()]),
    ]);
    let r2 = Expr::mul(vec![
        ode::number(&inverse),
        Expr::add(vec![
            ode::number(&linear.neg_val()),
            Expr::mul(vec![Expr::int(-1), root]),
        ]),
    ]);
    let first = Expr::mul(vec![
        Expr::Symbol(SymbolId::new(C1)),
        Expr::pow(x.clone(), r1),
    ]);
    let second = Expr::mul(vec![Expr::Symbol(SymbolId::new(C2)), Expr::pow(x, r2)]);
    canon(&Expr::add(vec![first, second]))
}

/// Builds the explicit two-constant Cauchy-Euler solution.
pub(super) fn solution(problem: &OdeProblem, value: Expr) -> OdeSolution {
    OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value),
        constants: vec![SymbolId::new(C1), SymbolId::new(C2)],
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: Completeness::SoundOnly,
    }
}
