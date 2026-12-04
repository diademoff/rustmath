//! Terminal equation kernels that build root-set, identity and no-solution steps.

use crate::ast::{
    Answer, BaseSet, Completeness, Expr, InjectiveKind, MethodId, Obligation, Root, SymbolId,
    Unsupported,
};
use crate::canon::canon;
use crate::canon::canon_expand;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::abs_eq;
use super::alg_eq;
use super::kernels::{KernelOutcome, no_solution, outcome};
use super::log_eq::{self, LogStep};
use super::poly_extract::{self, num_error};
use super::radical_eq;
use super::rational_eq;
use super::transcendental_eq::{
    self, ExpStep, TransSolution, const_rational, is_valid_base, log_target,
};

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

fn exp_injective(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    Ok(match transcendental_eq::exp_apply(problem, var)? {
        None => None,
        Some(ExpStep::NoSolution) => Some(no_solution(current)),
        Some(ExpStep::SameBase(after)) => {
            Some(injective_outcome(after, InjectiveKind::ExpSameBase))
        }
        Some(ExpStep::TakeLog(after)) => Some(injective_outcome(after, InjectiveKind::ExpTakeLog)),
    })
}

fn log_injective(problem: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    Ok(log_eq::log_apply_step(problem, var).map(|step| match step {
        LogStep::Lift(after) => injective_outcome(after, InjectiveKind::LogLift),
        LogStep::SameBase(after) => injective_outcome(after, InjectiveKind::LogSameBase),
    }))
}

fn injective_outcome(after: Expr, kind: InjectiveKind) -> KernelOutcome {
    outcome(after, Obligation::ApplyInjective { kind }, None, Vec::new())
}

fn final_from(
    current: &Expr,
    problem: &Expr,
    target: Option<&SymbolId>,
    solver: fn(&Expr, &SymbolId) -> Result<TransSolution, Unsupported>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(var) = target else {
        return Ok(None);
    };
    Ok(Some(match solver(problem, var)? {
        TransSolution::NoSolution => trans_no_solution(current),
        TransSolution::Roots { kept, .. } if kept.is_empty() => trans_no_solution(current),
        TransSolution::Roots { kept, discarded } => outcome(
            current.clone(),
            Obligation::DomainFilter {
                discarded: discarded.clone(),
            },
            Some(Answer::RootSet {
                roots: kept,
                completeness: Completeness::Complete,
            }),
            discarded,
        ),
    }))
}

fn trans_no_solution(current: &Expr) -> KernelOutcome {
    outcome(
        current.clone(),
        Obligation::NoSolutionProof,
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }),
        Vec::new(),
    )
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

/// Solves a quadratic in `b^x`, discarding non-positive substitution roots.
///
/// # Errors
///
/// Propagates canonicalization and numeric budget failures.
pub(crate) fn quadratic_exp_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some(residual) = poly_extract::equation_residual(problem) else {
        return Ok(None);
    };
    let expanded = canon_expand(&residual)?;
    let terms = match &expanded {
        Expr::Add(items) => items.clone(),
        other => vec![other.clone()],
    };
    let mut candidates = vec![
        Expr::int(2),
        Expr::int(3),
        Expr::int(5),
        Expr::int(7),
        Expr::int(10),
    ];
    collect_quad_bases(&residual, &mut candidates);
    for candidate in candidates {
        let Some(coefficients) = quad_coefficients(&terms, &candidate, var)? else {
            continue;
        };
        let poly = UniPoly::from_coeffs(coefficients)
            .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        if poly.is_zero() {
            continue;
        }
        let extraction = alg_eq::real_roots(&poly)?;
        if extraction.unresolved_real {
            continue;
        }
        let mut roots = Vec::new();
        for (root, _) in extraction.roots {
            let Some(value) = transcendental_eq::const_surd(&root) else {
                continue;
            };
            if value.sign_real().ok() != Some(core::cmp::Ordering::Greater) {
                continue;
            }
            roots.push(Root {
                expr: canon(&log_target(&root, &candidate))?,
                multiplicity: 1,
            });
        }
        return Ok(Some(if roots.is_empty() {
            TransSolution::NoSolution
        } else {
            TransSolution::Roots {
                kept: roots,
                discarded: Vec::new(),
            }
        }));
    }
    Ok(None)
}

fn split_quad_term(term: &Expr) -> (Rat, Expr) {
    match term {
        Expr::Int(value) => (Rat::from_int(value.clone()), Expr::int(1)),
        Expr::Rat(value) => (value.clone(), Expr::int(1)),
        Expr::Mul(items) => {
            let Some((first, rest)) = items.split_first() else {
                return (Rat::one(), term.clone());
            };
            let coefficient = match first {
                Expr::Int(value) => Rat::from_int(value.clone()),
                Expr::Rat(value) => value.clone(),
                _ => return (Rat::one(), term.clone()),
            };
            let core = if rest.len() == 1 {
                rest[0].clone()
            } else {
                Expr::mul(rest.to_vec())
            };
            (coefficient, core)
        }
        _ => (Rat::one(), term.clone()),
    }
}

fn quad_degree(
    exponent: &Expr,
    base: &Expr,
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<Rat>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(exponent, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) || coefficients.contains_key(&0) {
        return Ok(None);
    }
    let Some(slope) = coefficients.get(&1) else {
        return Ok(None);
    };
    let ratio = canon(&log_target(base, candidate))?;
    let Some(power) =
        const_rational(&ratio).filter(|value| value.is_integer() && !value.is_negative())
    else {
        return Ok(None);
    };
    Ok(power.checked_mul(slope).ok())
}

fn quad_coefficients(
    terms: &[Expr],
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Rat>>, Unsupported> {
    let mut coefficients = vec![Rat::zero(); 3];
    for term in terms {
        let (value, core) = split_quad_term(term);
        if core.free_symbols().is_empty() {
            coefficients[0] = coefficients[0].checked_add(&value).map_err(num_error)?;
            continue;
        }
        let Expr::Pow(base, exponent) = &core else {
            return Ok(None);
        };
        if !is_valid_base(base) {
            return Ok(None);
        }
        let Some(degree) = quad_degree(exponent, base, candidate, var)? else {
            return Ok(None);
        };
        if !degree.is_integer() {
            return Ok(None);
        }
        let Some(index) = degree.numer().to_i64().filter(|n| (0..=2).contains(n)) else {
            return Ok(None);
        };
        let index = usize::try_from(index)
            .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        let slot = &mut coefficients[index];
        *slot = slot.checked_add(&value).map_err(num_error)?;
    }
    Ok(Some(coefficients))
}

fn collect_quad_bases(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Pow(base, _) if is_valid_base(base) && !out.contains(base) => {
            out.push(base.as_ref().clone());
        }
        Expr::Pow(base, exponent) => {
            collect_quad_bases(base, out);
            collect_quad_bases(exponent, out);
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_quad_bases(item, out);
            }
        }
        _ => {}
    }
}
