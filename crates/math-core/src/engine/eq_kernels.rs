//! Terminal equation kernels that build root-set, identity and no-solution steps.

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Domain, Expr, InjectiveKind, MethodId, Obligation,
    Root, RootCheckItem, RootVerdict, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;

use super::abs_eq;
use super::alg_eq;
use super::eq_kernels_trans::{exp_injective, final_from, log_injective};
use super::kernels::{KernelOutcome, no_solution, outcome};
use super::log_eq;
use super::m2_radical_steps;
use super::radical_eq;
use super::rational_eq;
use super::transcendental_eq;

pub(crate) use super::eq_kernels_trans::quadratic_exp_solution;

pub(crate) fn clear_denominators(
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = rational_eq::rational_implication(problem, var)? else {
        return Ok(None);
    };
    Ok(Some(outcome(
        after,
        Obligation::ImplicationStep,
        None,
        Vec::new(),
    )))
}

pub(crate) fn raise_both_sides(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match radical_eq::raise_both_sides(problem, var)? {
        radical_eq::Raise::Skip => Ok(None),
        radical_eq::Raise::Implication(after) => {
            let mut result = outcome(after.clone(), Obligation::ImplicationStep, None, Vec::new());
            result.step.substeps = radical_eq::raise_substeps(problem, var, current, &after);
            Ok(Some(result))
        }
        radical_eq::Raise::Injective(after) => Ok(Some(outcome(
            after,
            Obligation::ApplyInjective {
                kind: InjectiveKind::OddRoot,
            },
            None,
            Vec::new(),
        ))),
    }
}

pub(crate) fn higher_poly_injective(
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let Some(after) = alg_eq::higher_poly_injective(problem, var)? else {
        return Ok(None);
    };
    Ok(Some(outcome(
        after,
        Obligation::ApplyInjective {
            kind: InjectiveKind::OddRoot,
        },
        None,
        Vec::new(),
    )))
}

pub(crate) fn filter_domain_roots(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let guards = final_guards(method, problem, var);
    match method {
        MethodId::RationalEqStandard => rational_final(current, problem, var),
        MethodId::RadicalEqIsolateSquare => radical_final(current, problem, var),
        MethodId::ExponentialEqStandard => final_from(
            current,
            problem,
            var,
            &guards,
            transcendental_eq::exp_solution,
        ),
        MethodId::LogarithmicEqStandard => {
            final_from(current, problem, var, &guards, log_eq::log_solution)
        }
        MethodId::AbsoluteEqSplit => {
            final_from(current, problem, var, &guards, abs_eq::abs_solution)
        }
        _ => Ok(None),
    }
}

fn final_guards(method: MethodId, problem: &Expr, var: &SymbolId) -> Vec<Constraint> {
    match method {
        MethodId::RadicalEqIsolateSquare => radical_eq::radical_guards(problem, var),
        MethodId::LogarithmicEqStandard => log_eq::log_guards(problem, var),
        _ => Vec::new(),
    }
}

pub(crate) fn apply_injective(
    method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match method {
        MethodId::HigherPolyRationalRoots => higher_poly_injective(problem, target),
        MethodId::ExponentialEqStandard => exp_injective(current, problem, var),
        MethodId::LogarithmicEqStandard => log_injective(problem, var),
        _ => Ok(None),
    }
}

pub(crate) fn equation_solve_named(
    name: &str,
    _method: MethodId,
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match name {
        "higher_poly_solve" => higher_poly_final(problem, current, target),
        "rational_eq_solve" => rational_final(current, problem, var),
        "radical_eq_solve" => radical_final(current, problem, var),
        "exp_eq_solve" => final_from(current, problem, var, &[], transcendental_eq::exp_solution),
        "log_eq_solve" => {
            let guards = log_eq::log_guards(problem, var);
            final_from(current, problem, var, &guards, log_eq::log_solution)
        }
        "abs_eq_solve" => final_from(current, problem, var, &[], abs_eq::abs_solution),
        _ => Ok(None),
    }
}

fn root_set_outcome(current: &Expr, roots: Vec<Root>, discarded: Vec<Expr>) -> KernelOutcome {
    let obligation = Obligation::DomainFilter {
        discarded: discarded.clone(),
    };
    outcome(
        current.clone(),
        obligation,
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }),
        discarded,
    )
}

/// Builds independently verified root checks against the original equation.
fn root_checks(
    problem: &Expr,
    var: &SymbolId,
    guards: &[Constraint],
    roots: &[Root],
    discarded: &[Expr],
) -> Vec<RootCheckItem> {
    let mut domain = Domain::real();
    for guard in guards {
        domain.insert(guard.clone());
    }
    roots
        .iter()
        .map(|root| &root.expr)
        .chain(discarded)
        .filter_map(|candidate| root_check(problem, var, &domain, candidate))
        .collect()
}

fn root_check(
    problem: &Expr,
    var: &SymbolId,
    domain: &Domain,
    candidate: &Expr,
) -> Option<RootCheckItem> {
    let point = QuadSurd::try_from_expr(&canon(candidate).ok()?)
        .ok()
        .flatten()?;
    if !point.b().is_zero() {
        return None;
    }
    let violated = crate::verify::violated_constraint(domain, problem, var, &point);
    let zero = alg_eq::residual_is_zero(problem, var, candidate)
        .ok()
        .unwrap_or(false);
    let (lhs, rhs) = alg_eq::equation_parts(problem)?;
    let (lhs_eval, rhs_eval) = if violated.is_some() {
        (None, None)
    } else {
        (
            crate::verify::eval_at_point(lhs, var, &point).map(|value| value.to_expr()),
            crate::verify::eval_at_point(rhs, var, &point).map(|value| value.to_expr()),
        )
    };
    let zero = zero || (lhs_eval.is_some() && lhs_eval == rhs_eval);
    let verdict = match (&violated, zero) {
        (Some(_), _) => RootVerdict::DomainViolation,
        (None, true) => RootVerdict::Valid,
        (None, false) if lhs_eval.is_some() && rhs_eval.is_some() => {
            RootVerdict::ExtraneousMismatch
        }
        (None, false) => return None,
    };
    Some(RootCheckItem {
        candidate: candidate.clone(),
        lhs_eval,
        rhs_eval,
        violated_guard: violated,
        verdict,
    })
}

pub(super) fn with_root_checks(
    mut result: KernelOutcome,
    problem: &Expr,
    var: &SymbolId,
    guards: &[Constraint],
    roots: &[Root],
    discarded: &[Expr],
) -> KernelOutcome {
    let checks = root_checks(problem, var, guards, roots, discarded);
    if !checks.is_empty() {
        result.step.detail = Some(StepDetail::RootChecks(checks));
    }
    result
}

pub(crate) fn higher_poly_final(
    problem: &Expr,
    current: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    Ok(Some(match alg_eq::higher_poly_solution(problem, var)? {
        alg_eq::PolySolution::Roots(roots) => root_set_outcome(current, roots, Vec::new()),
        alg_eq::PolySolution::NoSolution => no_solution(current),
    }))
}

fn rational_final(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let guards: Vec<Constraint> = rational_eq::rational_guards(problem, var)?
        .into_iter()
        .map(Constraint::non_zero)
        .collect();
    Ok(Some(match rational_eq::rational_solution(problem, var)? {
        rational_eq::RationalSolution::Identity(domain) => outcome(
            current.clone(),
            Obligation::IdentityProof,
            Some(Answer::Identity(domain)),
            Vec::new(),
        ),
        rational_eq::RationalSolution::Filtered { kept, discarded } if kept.is_empty() => {
            let result = outcome(
                current.clone(),
                Obligation::NoSolutionProof,
                Some(Answer::NoSolution {
                    base_set: BaseSet::Real,
                }),
                discarded.clone(),
            );
            let result = with_root_checks(result, problem, var, &guards, &[], &discarded);
            m2_radical_steps::with_reduced_subproof(result, current, var)
        }
        rational_eq::RationalSolution::Filtered { kept, discarded } => {
            let result = with_root_checks(
                root_set_outcome(current, kept.clone(), discarded.clone()),
                problem,
                var,
                &guards,
                &kept,
                &discarded,
            );
            m2_radical_steps::with_reduced_subproof(result, current, var)
        }
    }))
}

fn radical_final(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let guards = radical_eq::radical_guards(problem, var);
    let solution = radical_eq::radical_solution(problem, var)?;
    let result = if solution.kept.is_empty() {
        let result = outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            solution.discarded.clone(),
        );
        with_root_checks(result, problem, var, &guards, &[], &solution.discarded)
    } else {
        with_root_checks(
            root_set_outcome(current, solution.kept.clone(), solution.discarded.clone()),
            problem,
            var,
            &guards,
            &solution.kept,
            &solution.discarded,
        )
    };
    Ok(Some(m2_radical_steps::with_reduced_subproof(
        result, current, var,
    )))
}
