//! Domain-guard collection for M2 equations, expressions and inequalities.
//!
//! The collected guards are attached as a verified `DomainGuards` conclusion so
//! that no step-0 transform no-op is emitted for guarded problems.

use crate::ast::{
    Constraint, DomainGuardItem, Expr, MethodId, Obligation, RelOp, StepDetail, StepKind, SymbolId,
    Unsupported,
};

use super::kernels::{KernelOutcome, KernelStep};
use super::{log_eq, poly_extract, radical_eq, rational_eq};

pub(crate) fn collect_domain(
    current: &Expr,
    problem: &Expr,
    method: MethodId,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let guards = domain_guards(method, current, problem, var)?;
    if guards.is_empty() {
        return Ok(None);
    }
    let items = guards
        .iter()
        .cloned()
        .map(|constraint| DomainGuardItem {
            constraint,
            simplified: Vec::new(),
        })
        .collect();
    Ok(Some(KernelOutcome {
        step: KernelStep {
            after: current.clone(),
            obligation: relation_obligation(current),
            args: Vec::new(),
            kind: StepKind::Conclusion,
            rule: None,
            detail: Some(StepDetail::DomainGuards(items)),
            substeps: Vec::new(),
        },
        answer: None,
        guards,
        extra_steps: Vec::new(),
    }))
}

pub(super) fn relation_obligation(current: &Expr) -> Obligation {
    match current {
        Expr::Rel(RelOp::Eq, _, _) => Obligation::EqAddSub,
        Expr::Rel(_, _, _) => Obligation::InequalityPreserved {
            scale: None,
            flipped: false,
        },
        _ => Obligation::ExprIdentity,
    }
}

fn domain_guards(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Vec<Constraint>, Unsupported> {
    Ok(match method {
        MethodId::RationalStandard => {
            let mut guards = match poly_extract::rational_rewrite(problem, var) {
                Ok(Some(rewrite)) => rewrite.guards,
                Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
                    super::multivar_rat::collect_denom_guards(problem)
                }
                Err(err) => return Err(err),
            };
            match poly_extract::rational_rewrite(current, var) {
                Ok(Some(rewrite)) => extend_guards(&mut guards, rewrite.guards),
                Ok(None) | Err(Unsupported::OutOfScope("polynomial_degree_exceeded")) => {
                    extend_guards(
                        &mut guards,
                        super::multivar_rat::collect_denom_guards(current),
                    );
                }
                Err(err) => return Err(err),
            }
            guards
        }
        MethodId::RationalEqStandard => rational_eq::rational_guards(problem, var)?
            .into_iter()
            .map(Constraint::non_zero)
            .collect(),
        MethodId::RadicalEqIsolateSquare => radical_eq::radical_guards(problem, var),
        MethodId::LogarithmicEqStandard => log_eq::log_guards(problem, var),
        MethodId::PowersLogsStandard => {
            let mut guards = Vec::new();
            for sym in problem.free_symbols().union(&current.free_symbols()) {
                extend_guards(
                    &mut guards,
                    log_eq::powers_logs_guards(problem, current, sym),
                );
            }
            collect_pow_guards(problem, &mut guards);
            collect_pow_guards(current, &mut guards);
            guards
        }
        MethodId::InequalitySignChart => inequality_guards(current, problem, var)?,
        MethodId::ExponentialEqStandard => exp_guards(current, problem, var)?,
        MethodId::ParametricStandard => super::m2_literal::guards(problem, var)?,
        _ => return Ok(Vec::new()),
    })
}

fn collect_pow_guards(expr: &Expr, out: &mut Vec<Constraint>) {
    match expr {
        Expr::Pow(base, exp) => {
            if !base.free_symbols().is_empty() {
                let exp_rat = match exp.as_ref() {
                    Expr::Int(v) => Some(crate::num::Rat::from_int(v.clone())),
                    Expr::Rat(r) => Some(r.clone()),
                    _ => None,
                };
                if let Some(r) = exp_rat {
                    if r.is_negative() {
                        extend_guards(out, [Constraint::non_zero(base.as_ref().clone())]);
                    }
                    if r.denom().to_i64().is_some_and(|d| d % 2 == 0) {
                        extend_guards(out, [Constraint::non_negative(base.as_ref().clone())]);
                    }
                }
            }
            collect_pow_guards(base, out);
            collect_pow_guards(exp, out);
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::System(items) | Expr::Func(_, items) => {
            for item in items {
                collect_pow_guards(item, out);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_pow_guards(left, out);
            collect_pow_guards(right, out);
        }
        _ => {}
    }
}

fn inequality_guards(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Vec<Constraint>, Unsupported> {
    let mut guards = Vec::new();
    if let Expr::Rel(_, left, right) = current
        && let Some(rewrite) = poly_extract::rational_rewrite(
            &Expr::add(vec![
                left.as_ref().clone(),
                Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
            ]),
            var,
        )?
    {
        guards.extend(rewrite.guards);
    }
    extend_guards(&mut guards, radical_eq::expression_guards(current, var));
    extend_guards(&mut guards, radical_eq::expression_guards(problem, var));
    extend_guards(&mut guards, log_eq::log_guards(problem, var));
    Ok(guards)
}

fn exp_guards(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Vec<Constraint>, Unsupported> {
    let mut guards = Vec::new();
    if let Some(residual) = poly_extract::equation_residual(problem)
        && let Some(rewrite) = poly_extract::rational_rewrite(&residual, var)?
    {
        guards.extend(rewrite.guards);
    }
    extend_guards(&mut guards, log_eq::log_guards(problem, var));
    extend_guards(&mut guards, log_eq::log_guards(current, var));
    Ok(guards)
}

fn extend_guards(guards: &mut Vec<Constraint>, extra: impl IntoIterator<Item = Constraint>) {
    for guard in extra {
        if !guards.contains(&guard) {
            guards.push(guard);
        }
    }
}
