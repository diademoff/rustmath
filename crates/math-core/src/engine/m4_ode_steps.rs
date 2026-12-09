//! Multi-step textbook traces for first-order ODE classes.
//!
//! Each builder re-derives the class intermediates from the parsed problem and
//! returns only steps whose obligations the compositional verifier can replay.

use crate::ast::{
    Expr, FuncKind, Obligation, OdeForm, OdeSolution, OdeStepKind, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;

use super::integrate;
use super::kernels::KernelStep;
use super::m4_ode_support::{
    derivative, equation, homogeneous_difference, integrating_factor_pair, kernel,
    linear_parameters, log_without_abs, push_normalize, wrap,
};
use super::ode::{self, OdeProblem};
use super::ode_first::{self, FirstClass};
use super::ode_first_exact::{bernoulli_form, exact_potential};
use super::ode_ivp;

/// Multi-step trace for one first-order class.
pub(super) fn first_trace(
    class: FirstClass,
    problem: &OdeProblem,
    solution: &OdeSolution,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    if let Some(sep) = &problem.separated_integrals {
        if class != FirstClass::Separable {
            return Ok(None);
        }
        let Some(steps) = super::ode_integral::trace(sep, problem, solution, class.rule())? else {
            return Ok(None);
        };
        return finish(problem, solution, steps, class.rule(), Vec::new());
    }
    let Some((a, b)) = ode::derivative_form(
        &problem.equation,
        &problem.dependent,
        &problem.independent,
        1,
    ) else {
        return Ok(None);
    };
    let slope = canon(&Expr::mul(vec![
        Expr::int(-1),
        b.clone(),
        Expr::pow(a.clone(), Expr::int(-1)),
    ]))?;
    let rule = class.rule();
    let deriv = derivative(problem);
    let raw = Expr::add(vec![Expr::mul(vec![a.clone(), deriv.clone()]), b.clone()]);
    let mut steps = Vec::new();
    if class != FirstClass::Exact {
        push_normalize(problem, &a, &raw, rule, &mut steps)?;
    }
    let normalized = Expr::add(vec![
        deriv.clone(),
        Expr::mul(vec![Expr::int(-1), slope.clone()]),
    ]);
    let body = match class {
        FirstClass::Separable => {
            separable_steps(problem, &slope, deriv, solution, rule, &mut steps)?;
            return finish(problem, solution, steps, rule, vec![slope]);
        }
        FirstClass::Linear => linear_steps(problem, &a, &b, normalized, rule, &mut steps)?,
        FirstClass::Bernoulli => {
            if a == Expr::int(1) {
                bernoulli_steps(problem, &b, raw, rule, &mut steps)?
            } else {
                let b_norm = canon(&Expr::mul(vec![Expr::int(-1), slope.clone()]))?;
                bernoulli_steps(problem, &b_norm, normalized, rule, &mut steps)?
            }
        }
        FirstClass::Homogeneous => {
            homogeneous_steps(problem, &slope, normalized, solution, rule, &mut steps)?;
            return finish(problem, solution, steps, rule, vec![slope]);
        }
        FirstClass::Exact => {
            exact_steps(problem, &a, &b, rule, &mut steps)?;
            return finish(problem, solution, steps, rule, vec![slope]);
        }
    };
    steps.push(integrate_step(problem, rule, body.0, body.1));
    finish(problem, solution, steps, rule, vec![slope])
}

fn separable_steps(
    problem: &OdeProblem,
    slope: &Expr,
    deriv: Expr,
    solution: &OdeSolution,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some((f, g)) = ode_first::separate(slope, &problem.independent, &problem.dependent) else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let f = canon(&f)?;
    let g = ode_ivp::flatten_negative_powers(&canon(&g)?);
    let raw_inv = Expr::pow(g.clone(), Expr::int(-1));
    let inv_g = if matches!(&g, Expr::Pow(_, _))
        || matches!(&g, Expr::Mul(items) if items.iter().any(|i| matches!(i, Expr::Pow(_, _))))
    {
        canon(&ode_ivp::flatten_negative_powers(&raw_inv))?
    } else {
        raw_inv
    };
    let separated = Expr::add(vec![
        Expr::mul(vec![deriv, inv_g.clone()]),
        Expr::mul(vec![Expr::int(-1), f.clone()]),
    ]);
    if g != Expr::int(1) {
        steps.push(kernel(
            rule,
            wrap(problem, equation(separated)),
            Obligation::OdeStep {
                dependent: problem.dependent.clone(),
                independent: problem.independent.clone(),
                kind: OdeStepKind::Separate { divisor: g },
            },
        ));
    }
    let left_eval = integrate::basic(&inv_g, &problem.dependent, 0)?
        .map(|expr| log_without_abs(&expr, &problem.dependent));
    let right_eval = integrate::basic(&f, &problem.independent, 0)?
        .map(|expr| log_without_abs(&expr, &problem.independent));
    if let (Some(lhs), Some(rhs)) = (left_eval, right_eval) {
        let rhs_with_c = Expr::add(vec![rhs, Expr::Symbol(ode_ivp::constant())]);
        let integrated = Expr::rel(RelOp::Eq, lhs.clone(), rhs_with_c);
        steps.push(integrate_relation(problem, rule, integrated));
        if solution.form == OdeForm::Explicit && has_dep_ln(&lhs, &problem.dependent) {
            steps.push(kernel(
                rule,
                wrap(problem, solution.relation.clone()),
                Obligation::OdeStep {
                    dependent: problem.dependent.clone(),
                    independent: problem.independent.clone(),
                    kind: OdeStepKind::ExpLift,
                },
            ));
        }
        return Ok(());
    }
    let left = Expr::integral(inv_g, Some(problem.dependent.clone()), None);
    let right = Expr::add(vec![
        Expr::integral(f, Some(problem.independent.clone()), None),
        Expr::Symbol(ode_ivp::constant()),
    ]);
    steps.push(integrate_step(problem, rule, left, right));
    Ok(())
}

fn has_dep_ln(expr: &Expr, dep: &SymbolId) -> bool {
    matches!(
        expr,
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 && args[0].free_symbols().contains(dep)
    ) || expr.any_child(|child| has_dep_ln(child, dep))
}

fn linear_steps(
    problem: &OdeProblem,
    a: &Expr,
    b: &Expr,
    normalized: Expr,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(Expr, Expr), Unsupported> {
    let Some((p, q)) = linear_parameters(a, b, problem)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let Some(integral_p) = integrate::basic(&p, &problem.independent, 0)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let (mu, _) = integrating_factor_pair(&integral_p, &problem.independent)?;
    steps.push(kernel(
        rule,
        wrap(problem, equation(Expr::mul(vec![mu.clone(), normalized]))),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::IntegratingFactor { mu: mu.clone() },
        },
    ));
    let left = Expr::mul(vec![mu.clone(), Expr::Symbol(problem.dependent.clone())]);
    let raw_integrand = Expr::mul(vec![mu.clone(), q]);
    let integrand = if contains_exp(&mu) {
        ode_ivp::normalize_product(&raw_integrand)
    } else {
        ode_ivp::normalize_product(&crate::canon::canon_expand(&raw_integrand)?)
    };
    let rhs_eval = match integrate::basic(&integrand, &problem.independent, 0)? {
        Some(eval) => Some(eval),
        None => {
            let expanded = canon(&ode_ivp::expand_double_sin(
                &integrand,
                &problem.independent,
            ))?;
            if expanded != integrand {
                integrate::basic(&expanded, &problem.independent, 0)?
            } else {
                None
            }
        }
    };
    let rhs_core = match rhs_eval {
        Some(eval) => log_without_abs(&eval, &problem.independent),
        None => Expr::integral(integrand, Some(problem.independent.clone()), None),
    };
    let right = Expr::add(vec![rhs_core, Expr::Symbol(ode_ivp::constant())]);
    Ok((left, right))
}

fn contains_exp(expr: &Expr) -> bool {
    matches!(expr, Expr::Pow(base, _) if matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E)))
        || expr.any_child(contains_exp)
}

fn bernoulli_steps(
    problem: &OdeProblem,
    b: &Expr,
    raw: Expr,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(Expr, Expr), Unsupported> {
    let Some((p, q, power)) = bernoulli_form(b, &problem.dependent)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let Some(factor) = Rat::one().checked_sub(&power).ok() else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    if factor.is_zero() {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    }
    let p_linear = Expr::mul(vec![ode::number(&factor), p]);
    let Some(integral) = integrate::basic(&p_linear, &problem.independent, 0)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let (mu, _) = integrating_factor_pair(&integral, &problem.independent)?;
    let scale = Expr::mul(vec![
        mu.clone(),
        ode::number(&factor),
        Expr::pow(
            Expr::Symbol(problem.dependent.clone()),
            ode::number(&power.neg_val()),
        ),
    ]);
    steps.push(kernel(
        rule,
        wrap(problem, equation(Expr::mul(vec![scale.clone(), raw]))),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::Algebraic { scale: Some(scale) },
        },
    ));
    let left = Expr::mul(vec![
        mu.clone(),
        Expr::pow(
            Expr::Symbol(problem.dependent.clone()),
            ode::number(&factor),
        ),
    ]);
    let forcing =
        ode_ivp::normalize_product(&Expr::mul(vec![Expr::int(-1), mu, ode::number(&factor), q]));
    let rhs_core = match integrate::basic(&forcing, &problem.independent, 0)? {
        Some(eval) => log_without_abs(&eval, &problem.independent),
        None => Expr::integral(forcing, Some(problem.independent.clone()), None),
    };
    let right = Expr::add(vec![rhs_core, Expr::Symbol(ode_ivp::constant())]);
    Ok((left, right))
}

fn homogeneous_steps(
    problem: &OdeProblem,
    slope: &Expr,
    normalized: Expr,
    solution: &OdeSolution,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some(difference) = homogeneous_difference(slope, problem)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let ratio = Expr::mul(vec![
        Expr::Symbol(problem.dependent.clone()),
        Expr::pow(Expr::Symbol(problem.independent.clone()), Expr::int(-1)),
    ]);
    let denominator = Expr::mul(vec![
        Expr::Symbol(problem.independent.clone()),
        ode::substitute(&difference, &SymbolId::new("u"), &ratio),
    ]);
    let scale = Expr::pow(denominator, Expr::int(-1));
    steps.push(kernel(
        rule,
        wrap(
            problem,
            equation(Expr::mul(vec![scale.clone(), normalized])),
        ),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::Algebraic { scale: Some(scale) },
        },
    ));
    steps.push(integrate_relation(
        problem,
        rule,
        log_without_abs(&solution.relation, &problem.independent),
    ));
    Ok(())
}

fn exact_steps(
    problem: &OdeProblem,
    a: &Expr,
    b: &Expr,
    rule: &'static str,
    steps: &mut Vec<KernelStep>,
) -> Result<(), Unsupported> {
    let Some(potential) = exact_potential(a, b, problem)? else {
        return Err(crate::ast::Unsupported::OutOfScope("ode_step_trace"));
    };
    let lhs = log_without_abs(
        &log_without_abs(&potential, &problem.independent),
        &problem.dependent,
    );
    let relation = Expr::rel(RelOp::Eq, lhs, Expr::Symbol(ode_ivp::constant()));
    steps.push(integrate_relation(problem, rule, relation));
    Ok(())
}

/// Adds the terminal `OdeCheck` conclusion for a non-IVP problem.
fn finish(
    problem: &OdeProblem,
    solution: &OdeSolution,
    mut steps: Vec<KernelStep>,
    rule: &'static str,
    args: Vec<Expr>,
) -> Result<Option<Vec<KernelStep>>, Unsupported> {
    if let Some(first) = steps.first_mut() {
        first.args = args;
    }
    if !problem.conditions.is_empty() {
        return Ok((!steps.is_empty()).then_some(steps));
    }
    steps.push(kernel(
        rule,
        solution.relation.clone(),
        Obligation::OdeCheck {
            form: solution.form,
        },
    ));
    Ok(Some(steps))
}

fn integrate_step(problem: &OdeProblem, rule: &'static str, left: Expr, right: Expr) -> KernelStep {
    let residual = Expr::add(vec![left, Expr::mul(vec![Expr::int(-1), right])]);
    kernel(
        rule,
        wrap(problem, equation(residual)),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::IntegrateBothSides,
        },
    )
}

fn integrate_relation(problem: &OdeProblem, rule: &'static str, relation: Expr) -> KernelStep {
    kernel(
        rule,
        wrap(problem, relation),
        Obligation::OdeStep {
            dependent: problem.dependent.clone(),
            independent: problem.independent.clone(),
            kind: OdeStepKind::IntegrateBothSides,
        },
    )
}
