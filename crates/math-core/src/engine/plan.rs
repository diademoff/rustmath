//! Ordered M1 method and phase plans plus quadratic eligibility helpers.

use std::collections::BTreeMap;

use crate::ast::{Expr, InjectiveKind, MethodId, Obligation, Opts, PhaseId, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::rules::{CompiledRule, ObligationKind, Pattern};

use super::classifier::{Classification, ProblemKind};
use super::poly_extract::{self, coefficient, num_error, rat_expr};
use super::systems;

/// Returns the candidate methods for one classification, in priority order.
///
/// # Errors
///
/// Propagates coefficient extraction failures while checking quadratic
/// factoring eligibility.
pub(crate) fn candidate_methods(
    classification: &Classification,
    opts: &Opts,
) -> Result<Vec<MethodId>, Unsupported> {
    if let Some(method) = opts.method() {
        return Ok(vec![method]);
    }
    match &classification.kind {
        ProblemKind::Arithmetic => Ok(vec![MethodId::ArithmeticStandard]),
        ProblemKind::LinearEq { .. } => Ok(vec![MethodId::LinearStandard]),
        ProblemKind::QuadraticEq { var } => {
            if has_rational_roots(&classification.problem, var)? {
                Ok(vec![
                    MethodId::QuadraticFactoring,
                    MethodId::QuadraticFormula,
                ])
            } else {
                Ok(vec![MethodId::QuadraticFormula])
            }
        }
        ProblemKind::HigherPolyEq { .. } => Ok(vec![MethodId::HigherPolyRationalRoots]),
        ProblemKind::RationalEq { .. } => Ok(vec![MethodId::RationalEqStandard]),
        ProblemKind::LinearSystem { vars } => {
            let parametric = classification
                .problem
                .free_symbols()
                .iter()
                .any(|symbol| !vars.contains(symbol));
            if parametric {
                Ok(vec![MethodId::SystemParametric])
            } else if systems::nonsingular(&classification.problem, vars)? {
                Ok(vec![
                    MethodId::SystemGaussian,
                    MethodId::SystemSubstitution,
                    MethodId::SystemElimination,
                    MethodId::SystemCramer,
                    MethodId::SystemMatrixInverse,
                ])
            } else {
                Ok(vec![MethodId::SystemGaussian])
            }
        }
        ProblemKind::RadicalEq { .. } => Ok(vec![MethodId::RadicalEqIsolateSquare]),
        ProblemKind::ExponentialEq { .. } => Ok(vec![MethodId::ExponentialEqStandard]),
        ProblemKind::LogarithmicEq { .. } => Ok(vec![MethodId::LogarithmicEqStandard]),
        ProblemKind::AbsoluteEq { .. } => Ok(vec![MethodId::AbsoluteEqSplit]),
        ProblemKind::ParametricEq { .. } => Ok(vec![MethodId::ParametricStandard]),
        ProblemKind::LinearIneq { .. } => Ok(vec![MethodId::InequalityLinear]),
        ProblemKind::PolyIneq { .. } | ProblemKind::RationalIneq { .. } => {
            Ok(vec![MethodId::InequalitySignChart])
        }
        ProblemKind::AbsIneq { .. } => Ok(vec![MethodId::InequalityAbsSplit]),
        ProblemKind::TranscendentalIneq { .. } => Ok(vec![MethodId::InequalityTranscendental]),
        ProblemKind::ParametricIneq { .. } => Ok(vec![MethodId::InequalityParametric]),
        ProblemKind::PolynomialExpr { var } => {
            if poly_extract::has_nontrivial_factorization(&classification.problem, var)? {
                Ok(vec![MethodId::PolyStandard, MethodId::PolyFactoring])
            } else {
                Ok(vec![MethodId::PolyStandard])
            }
        }
        ProblemKind::RationalExpr { .. } => Ok(vec![MethodId::RationalStandard]),
        ProblemKind::PowersLogsExpr => Ok(vec![MethodId::PowersLogsStandard]),
    }
}

/// Returns the exact ordered phase list of a method from `docs/PLAN.md` §3.4.
#[must_use]
pub(crate) fn phases(method: MethodId) -> &'static [PhaseId] {
    if let Some(phases) = m1_phases(method) {
        return phases;
    }
    m2_phases(method)
}

fn m1_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::ArithmeticStandard => &[
            PhaseId::NormalizeExpr,
            PhaseId::EvalExactArith,
            PhaseId::ReduceFractions,
            PhaseId::FinalCanonical,
        ],
        MethodId::LinearStandard => &[
            PhaseId::NormalizeSides,
            PhaseId::MoveVarsLeft,
            PhaseId::MoveConstsRight,
            PhaseId::CombineLikeTerms,
            PhaseId::DivideLeadingCoeff,
            PhaseId::VerifyAnswer,
        ],
        MethodId::QuadraticFactoring => &[
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorQuadratic,
            PhaseId::ZeroProductSplit,
            PhaseId::SolveLinearFactors,
            PhaseId::VerifyAnswer,
        ],
        MethodId::QuadraticFormula => &[
            PhaseId::NormalizeStandardForm,
            PhaseId::IdentifyCoeffs,
            PhaseId::ComputeDiscriminant,
            PhaseId::ApplyQuadraticFormula,
            PhaseId::SimplifyRadicals,
            PhaseId::VerifyAnswer,
        ],
        _ => return None,
    })
}

fn m2_phases(method: MethodId) -> &'static [PhaseId] {
    if let Some(phases) = transcendental_phases(method) {
        return phases;
    }
    if let Some(phases) = inequality_phases(method) {
        return phases;
    }
    if let Some(phases) = system_phases(method) {
        return phases;
    }
    match method {
        MethodId::PolyStandard => &[
            PhaseId::NormalizeExpr,
            PhaseId::EvalExactArith,
            PhaseId::FinalCanonical,
        ],
        MethodId::PolyFactoring => &[
            PhaseId::NormalizeExpr,
            PhaseId::FactorPolynomial,
            PhaseId::FinalCanonical,
        ],
        MethodId::RationalStandard => &[
            PhaseId::CollectDomain,
            PhaseId::CombineFractions,
            PhaseId::ReduceFractions,
            PhaseId::FinalCanonical,
        ],
        MethodId::PowersLogsStandard => &[
            PhaseId::CollectDomain,
            PhaseId::NormalizeExpr,
            PhaseId::SimplifyRadicals,
            PhaseId::ApplyLogRules,
            PhaseId::FinalCanonical,
        ],
        MethodId::HigherPolyRationalRoots => &[
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorPolynomial,
            PhaseId::ApplyInjective,
            PhaseId::ZeroProductSplit,
            PhaseId::VerifyAnswer,
        ],
        MethodId::RationalEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::ClearDenominators,
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorPolynomial,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::RadicalEqIsolateSquare => &[
            PhaseId::CollectDomain,
            PhaseId::IsolateRadical,
            PhaseId::RaiseBothSides,
            PhaseId::NormalizeStandardForm,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::ParametricStandard => {
            &[PhaseId::NormalizeStandardForm, PhaseId::AnalyzeParameters]
        }
        // Remaining M2 methods are classified and planned in later M2 tasks.
        _ => &[],
    }
}

fn system_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::SystemGaussian | MethodId::SystemSubstitution | MethodId::SystemElimination => &[
            PhaseId::NormalizeSides,
            PhaseId::EliminateVariable,
            PhaseId::BackSubstitute,
            PhaseId::VerifyAnswer,
        ],
        MethodId::SystemCramer => &[
            PhaseId::NormalizeSides,
            PhaseId::ComputeDeterminants,
            PhaseId::VerifyAnswer,
        ],
        MethodId::SystemMatrixInverse => &[
            PhaseId::NormalizeSides,
            PhaseId::InvertMatrix,
            PhaseId::VerifyAnswer,
        ],
        MethodId::SystemParametric => &[
            PhaseId::NormalizeSides,
            PhaseId::ComputeDeterminants,
            PhaseId::AnalyzeParameters,
        ],
        _ => return None,
    })
}

fn inequality_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::InequalityLinear => &[
            PhaseId::NormalizeSides,
            PhaseId::MoveVarsLeft,
            PhaseId::MoveConstsRight,
            PhaseId::CombineLikeTerms,
            PhaseId::DivideLeadingCoeff,
            PhaseId::BuildSignChart,
        ],
        MethodId::InequalitySignChart => &[
            PhaseId::CollectDomain,
            PhaseId::NormalizeStandardForm,
            PhaseId::FactorPolynomial,
            PhaseId::BuildSignChart,
        ],
        MethodId::InequalityAbsSplit => &[PhaseId::BuildSignChart],
        MethodId::InequalityTranscendental => &[PhaseId::BuildSignChart],
        MethodId::InequalityParametric => &[PhaseId::AnalyzeParameters],
        _ => return None,
    })
}

fn transcendental_phases(method: MethodId) -> Option<&'static [PhaseId]> {
    Some(match method {
        MethodId::ExponentialEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::SubstituteExponential,
            PhaseId::FactorPolynomial,
            PhaseId::AlignExpBase,
            PhaseId::ApplyInjective,
            PhaseId::NormalizeSides,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::LogarithmicEqStandard => &[
            PhaseId::CollectDomain,
            PhaseId::ApplyLogRules,
            PhaseId::ApplyInjective,
            PhaseId::NormalizeSides,
            PhaseId::FilterDomainRoots,
        ],
        MethodId::AbsoluteEqSplit => &[
            PhaseId::IsolateAbs,
            PhaseId::SplitCases,
            PhaseId::FilterDomainRoots,
        ],
        _ => return None,
    })
}

/// Returns `true` when the quadratic has a non-negative rational discriminant.
///
/// # Errors
///
/// Propagates canonicalization and numeric failures.
pub(crate) fn has_rational_roots(problem: &Expr, var: &SymbolId) -> Result<bool, Unsupported> {
    let Some((a, b, c)) = quadratic_coefficients(problem, var)? else {
        return Ok(false);
    };
    if a.is_zero() {
        return Ok(false);
    }
    let discriminant = discriminant(&a, &b, &c)?;
    if discriminant.is_negative() {
        return Ok(false);
    }
    Ok(discriminant
        .checked_exact_sqrt()
        .map_err(num_error)?
        .is_some())
}

/// Extracts exact rational quadratic coefficients `(a, b, c)`.
///
/// # Errors
///
/// Propagates canonicalization and numeric failures.
pub(crate) fn quadratic_coefficients(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat, Rat)>, Unsupported> {
    let Some(coefficients) = poly_extract::polynomial_coefficients(problem, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 2) {
        return Ok(None);
    }
    Ok(Some((
        coefficient(&coefficients, 2),
        coefficient(&coefficients, 1),
        coefficient(&coefficients, 0),
    )))
}

/// Computes `b^2 - 4ac`.
///
/// # Errors
///
/// Propagates numeric budget failures.
pub(crate) fn discriminant(a: &Rat, b: &Rat, c: &Rat) -> Result<Rat, Unsupported> {
    let b_squared = b.checked_mul(b).map_err(num_error)?;
    let ac = a.checked_mul(c).map_err(num_error)?;
    let four_ac = ac.checked_mul(&Rat::from_i64(4)).map_err(num_error)?;
    b_squared.checked_sub(&four_ac).map_err(num_error)
}

/// Computes exact rational roots from a non-negative perfect-square discriminant.
///
/// # Errors
///
/// Propagates numeric budget failures.
pub(crate) fn rational_roots(a: &Rat, b: &Rat, root: &Rat) -> Result<Vec<(Rat, u8)>, Unsupported> {
    let two_a = a.checked_mul(&Rat::from_i64(2)).map_err(num_error)?;
    let neg_b = b.neg_val();
    let plus = neg_b
        .checked_add(root)
        .and_then(|value| value.checked_div(&two_a))
        .map_err(num_error)?;
    if root.is_zero() {
        return Ok(vec![(plus, 2)]);
    }
    let minus = neg_b
        .checked_sub(root)
        .and_then(|value| value.checked_div(&two_a))
        .map_err(num_error)?;
    Ok(vec![(plus, 1), (minus, 1)])
}

/// Builds `a * (x - r1) * (x - r2)` with multiplicities.
pub(crate) fn factored_product(var: &SymbolId, a: &Rat, roots: &[(Rat, u8)]) -> Expr {
    let mut factors = Vec::new();
    if !a.is_one() {
        factors.push(rat_expr(a));
    }
    for (root, multiplicity) in roots {
        for _ in 0..*multiplicity {
            factors.push(Expr::add(vec![
                Expr::Symbol(var.clone()),
                rat_expr(&root.neg_val()),
            ]));
        }
    }
    if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    }
}

/// Computes exact surd roots from a non-negative discriminant.
///
/// # Errors
///
/// Propagates surd construction and numeric budget failures.
pub(crate) fn quadratic_roots(
    a: &Rat,
    b: &Rat,
    discriminant: &Rat,
) -> Result<Vec<(QuadSurd, u8)>, Unsupported> {
    let sqrt = QuadSurd::from_sqrt_rat(discriminant)?;
    let two_a = a
        .checked_mul(&Rat::from_i64(2))
        .map_err(num_error)
        .map(|value| QuadSurd::from_rat(&value))?;
    let neg_b = QuadSurd::from_rat(&b.neg_val());
    let plus = neg_b.checked_add(&sqrt)?.checked_div(&two_a)?;
    if discriminant.is_zero() {
        return Ok(vec![(plus, 2)]);
    }
    let minus = neg_b.checked_sub(&sqrt)?.checked_div(&two_a)?;
    Ok(vec![(plus, 1), (minus, 1)])
}

/// Maps a rule's declared obligation template onto a concrete obligation.
pub(crate) fn rule_obligation(
    rule: &CompiledRule,
    kind: &ProblemKind,
    env: &BTreeMap<String, Expr>,
) -> Obligation {
    match rule.spec().obligation.kind {
        ObligationKind::ExprIdentity => Obligation::ExprIdentity,
        ObligationKind::EqAddSub => Obligation::EqAddSub,
        ObligationKind::EqScale => Obligation::EqScale {
            factor: rule
                .spec()
                .obligation
                .factor
                .as_deref()
                .and_then(|text| instantiate_text(text, env))
                .unwrap_or_else(|| Expr::int(1)),
        },
        ObligationKind::Substitution => Obligation::Substitution,
        ObligationKind::RootIsolation => Obligation::RootIsolation {
            degree: rule
                .spec()
                .obligation
                .degree
                .as_deref()
                .and_then(|text| instantiate_text(text, env))
                .and_then(|expr| match expr {
                    Expr::Int(value) => value.to_i64().and_then(|n| u8::try_from(n).ok()),
                    _ => None,
                })
                .unwrap_or(match kind {
                    ProblemKind::QuadraticEq { .. } => 2,
                    _ => 1,
                }),
        },
        ObligationKind::NoSolutionProof => Obligation::NoSolutionProof,
        ObligationKind::IdentityProof => Obligation::IdentityProof,
        ObligationKind::InequalityPreserved => Obligation::InequalityPreserved {
            scale: rule
                .spec()
                .obligation
                .scale
                .as_deref()
                .and_then(|text| instantiate_text(text, env)),
            flipped: rule.spec().obligation.flipped.unwrap_or(false),
        },
        ObligationKind::ImplicationStep => Obligation::ImplicationStep,
        ObligationKind::ApplyInjective => Obligation::ApplyInjective {
            kind: rule
                .spec()
                .obligation
                .injective_kind()
                .unwrap_or(InjectiveKind::OddRoot),
        },
        ObligationKind::DomainFilter => Obligation::DomainFilter {
            discarded: Vec::new(),
        },
        ObligationKind::IntervalSignProof => Obligation::IntervalSignProof,
        ObligationKind::ParametricCaseSplit => Obligation::ParametricCaseSplit,
        ObligationKind::SystemEquivStep => Obligation::SystemEquivStep,
        ObligationKind::SystemSubstitution => Obligation::SystemSubstitution,
    }
}

fn instantiate_text(text: &str, env: &BTreeMap<String, Expr>) -> Option<Expr> {
    Pattern::parse(text.trim()).ok()?.instantiate(env).ok()
}
