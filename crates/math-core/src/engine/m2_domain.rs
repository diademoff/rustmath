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
        MethodId::RationalStandard => poly_extract::rational_rewrite(current, var)?
            .map(|rewrite| rewrite.guards)
            .unwrap_or_default(),
        MethodId::RationalEqStandard => rational_eq::rational_guards(problem, var)?
            .into_iter()
            .map(Constraint::non_zero)
            .collect(),
        MethodId::RadicalEqIsolateSquare => radical_eq::radical_guards(problem, var),
        MethodId::LogarithmicEqStandard => log_eq::log_guards(problem, var),
        MethodId::PowersLogsStandard => log_eq::powers_logs_guards(problem, current, var),
        MethodId::InequalitySignChart => inequality_guards(current, problem, var)?,
        MethodId::ExponentialEqStandard => exp_guards(current, problem, var)?,
        MethodId::ParametricStandard => super::m2_literal::guards(problem, var)?,
        _ => return Ok(Vec::new()),
    })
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
