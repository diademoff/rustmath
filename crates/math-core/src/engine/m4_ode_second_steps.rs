//! Multi-step textbook traces for constant-coefficient second-order ODEs.

use crate::ast::{
    Expr, MethodId, Obligation, OdeSolution, OdeStepKind, Opts, RelOp, StepDetail, SubProof,
    SubProofRole, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::kernels::KernelStep;
use super::m4_ode_support::{kernel, kernel_with_detail, wrap};
use super::ode::{self, OdeProblem};
use super::ode_ivp;
use super::ode_second::{self, Coeffs};
use super::ode_second_rhs::particular;

/// Multi-step trace for the constant-coefficient second-order class.
pub(super) fn second_trace(
    problem: &OdeProblem,
    solution: &OdeSolution,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    let Some(coeffs) =
        ode_second::coefficients(&problem.equation, &problem.dependent, &problem.independent)
    else {
        return Ok(None);
    };
    let rule = "ode_second_const_coeff";
    let y_h = ode_second::homogeneous(&coeffs, &problem.independent)?;
    let homogeneous_only = ode::is_zero(&coeffs.forcing);
    let (value, kind) = if homogeneous_only {
        (y_h.clone(), OdeStepKind::CharPolyHomogeneous { y_h })
    } else {
        let Some(y_p) = particular(&coeffs, &problem.independent)? else {
            return Ok(None);
        };
        (
            canon(&Expr::add(vec![y_h.clone(), y_p.clone()]))?,
            OdeStepKind::Superposition { y_h, y_p },
        )
    };
    let relation = Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value);
    let Some(characteristic) = ode_second::characteristic_shape(problem) else {
        return Ok(None);
    };
    let characteristic = canon(&characteristic)?;
    let Some(detail) = char_proof(&coeffs, characteristic.clone()) else {
        return Ok(None);
    };
    let mut steps = vec![kernel_with_detail(
        rule,
        wrap(problem, relation),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind,
        },
        Some(StepDetail::SubProof(Box::new(detail))),
    )];
    if problem.conditions.is_empty() {
        steps.push(kernel(
            rule,
            solution.relation.clone(),
            Obligation::OdeCheck {
                form: solution.form,
            },
        ));
    }
    if let Some(first) = steps.first_mut() {
        first.args = vec![characteristic, coeffs.forcing.clone()];
    }
    Ok(Some(steps))
}

fn char_proof(coeffs: &Coeffs, characteristic: Expr) -> Option<SubProof> {
    let b_squared = ode_ivp::mul(&coeffs.b, &coeffs.b).ok()?;
    let four_ac =
        ode_ivp::mul(&ode_ivp::mul(&coeffs.a, &coeffs.c).ok()?, &Rat::from_i64(4)).ok()?;
    let discriminant = ode_ivp::sub(&b_squared, &four_ac).ok()?;
    let var = SymbolId::new("r");
    let opts = if discriminant.is_negative() {
        Opts::default()
            .with_target_var(var.clone())
            .with_allow_complex(true)
    } else {
        Opts::default()
            .with_target_var(var.clone())
            .with_method(MethodId::QuadraticFormula)
    };
    let solved = super::solve(&characteristic, &opts).ok()?;
    Some(SubProof {
        role: SubProofRole::OdeCharPoly,
        problem: solved.problem,
        method: solved.method,
        target_vars: vec![var],
        domain: solved.domain,
        steps: solved.steps,
        answer: solved.answer,
        confidence: solved.confidence,
    })
}
