//! Terminal equation kernels that build root-set, identity and no-solution steps.

use crate::ast::{
    Answer, BaseSet, Completeness, Expr, InjectiveKind, MethodId, Obligation, Root, SymbolId,
    Unsupported,
};

use super::abs_eq;
use super::alg_eq;
use super::eq_kernels_trans::{exp_injective, final_from, log_injective};
use super::kernels::{KernelOutcome, no_solution, outcome};
use super::log_eq;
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
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    match radical_eq::raise_both_sides(problem, var)? {
        radical_eq::Raise::Skip => Ok(None),
        radical_eq::Raise::Implication(after) => Ok(Some(outcome(
            after,
            Obligation::ImplicationStep,
            None,
            Vec::new(),
        ))),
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
    match method {
        MethodId::RationalEqStandard => rational_final(current, problem, target),
        MethodId::RadicalEqIsolateSquare => radical_final(current, problem, target),
        MethodId::ExponentialEqStandard => {
            final_from(current, problem, target, transcendental_eq::exp_solution)
        }
        MethodId::LogarithmicEqStandard => {
            final_from(current, problem, target, log_eq::log_solution)
        }
        MethodId::AbsoluteEqSplit => final_from(current, problem, target, abs_eq::abs_solution),
        _ => Ok(None),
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
    match name {
        "higher_poly_solve" => higher_poly_final(problem, current, target),
        "rational_eq_solve" => rational_final(current, problem, target),
        "radical_eq_solve" => radical_final(current, problem, target),
        "exp_eq_solve" => final_from(current, problem, target, transcendental_eq::exp_solution),
        "log_eq_solve" => final_from(current, problem, target, log_eq::log_solution),
        "abs_eq_solve" => final_from(current, problem, target, abs_eq::abs_solution),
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
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    Ok(Some(match rational_eq::rational_solution(problem, var)? {
        rational_eq::RationalSolution::Identity(domain) => outcome(
            current.clone(),
            Obligation::IdentityProof,
            Some(Answer::Identity(domain)),
            Vec::new(),
        ),
        rational_eq::RationalSolution::Filtered { kept, discarded } if kept.is_empty() => outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            discarded,
        ),
        rational_eq::RationalSolution::Filtered { kept, discarded } => {
            root_set_outcome(current, kept, discarded)
        }
    }))
}

fn radical_final(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    let solution = radical_eq::radical_solution(problem, var)?;
    Ok(Some(if solution.kept.is_empty() {
        outcome(
            current.clone(),
            Obligation::NoSolutionProof,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real,
            }),
            solution.discarded,
        )
    } else {
        root_set_outcome(current, solution.kept, solution.discarded)
    }))
}
