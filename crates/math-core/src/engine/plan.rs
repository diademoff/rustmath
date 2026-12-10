//! Ordered M1 method and phase plans plus quadratic eligibility helpers.

use crate::ast::{Expr, MethodId, Opts, PhaseId, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::classifier::{Classification, ProblemKind};
use super::plan_m2::m2_phases;
use super::plan_m3::m3_phases;
use super::poly_extract::{self, coefficient, num_error, rat_expr};
use super::systems;

pub(crate) use super::plan_obligations::rule_obligation;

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
    if let Some(methods) = super::m4_dispatch_complex_comb::candidate_methods(&classification.kind)
    {
        return Ok(methods);
    }
    if let Some(methods) = m1_candidate_methods(classification)? {
        return Ok(methods);
    }
    if let Some(methods) = super::plan_m3::candidate_methods(&classification.kind) {
        return Ok(methods);
    }
    match super::plan_m2::candidate_methods(&classification.kind, &classification.problem)? {
        Some(methods) => Ok(methods),
        None => Err(Unsupported::OutOfScope("method_not_applicable")),
    }
}

/// Counts the methods that could produce an alternative result.
///
/// # Errors
///
/// Propagates coefficient, factorization and canonicalization failures.
pub(crate) fn alternative_eligible_count(
    classification: &Classification,
    opts: &Opts,
) -> Result<u32, Unsupported> {
    if opts.method().is_some() {
        return Ok(1);
    }
    match &classification.kind {
        ProblemKind::QuadraticEq { var } => {
            Ok(if has_rational_roots(&classification.problem, var)? {
                4
            } else {
                2
            })
        }
        ProblemKind::LinearSystem { vars } => {
            let parametric = classification
                .problem
                .free_symbols()
                .iter()
                .any(|symbol| !vars.contains(symbol));
            Ok(
                if !parametric && systems::nonsingular(&classification.problem, vars)? {
                    5
                } else {
                    1
                },
            )
        }
        ProblemKind::PolynomialExpr { var } => {
            if !poly_extract::has_nontrivial_factorization(&classification.problem, var)? {
                return Ok(1);
            }
            let Some(factored) = poly_extract::factored_expression(&classification.problem, var)?
            else {
                return Ok(1);
            };
            Ok(if factored == canon(&classification.problem)? {
                1
            } else {
                2
            })
        }
        _ => Ok(1),
    }
}

fn m1_candidate_methods(
    classification: &Classification,
) -> Result<Option<Vec<MethodId>>, Unsupported> {
    let methods = match &classification.kind {
        ProblemKind::Arithmetic => vec![MethodId::ArithmeticStandard],
        ProblemKind::LinearEq { .. } => vec![MethodId::LinearStandard],
        ProblemKind::QuadraticEq { var } => {
            super::m1_quad::candidates(has_rational_roots(&classification.problem, var)?)
        }
        ProblemKind::HigherPolyEq { .. } => vec![MethodId::HigherPolyRationalRoots],
        ProblemKind::LinearSystem { vars } => {
            let parametric = classification
                .problem
                .free_symbols()
                .iter()
                .any(|symbol| !vars.contains(symbol));
            if parametric {
                vec![MethodId::SystemParametric]
            } else if systems::nonsingular(&classification.problem, vars)? {
                vec![
                    MethodId::SystemGaussian,
                    MethodId::SystemSubstitution,
                    MethodId::SystemElimination,
                    MethodId::SystemCramer,
                    MethodId::SystemMatrixInverse,
                ]
            } else {
                vec![MethodId::SystemGaussian]
            }
        }
        ProblemKind::NonlinearSystem { .. } => vec![MethodId::SystemNonlinear],
        _ => return Ok(None),
    };
    Ok(Some(methods))
}

/// Returns the exact ordered phase list of a method from `docs/PLAN.md` §3.4.
#[must_use]
pub(crate) fn phases(method: MethodId) -> &'static [PhaseId] {
    if let Some(phases) = super::matrix::phases(method) {
        return phases;
    }
    if let Some(phases) = super::ode::phases(method) {
        return phases;
    }
    if let Some(phases) = super::ode_system::phases(method) {
        return phases;
    }
    if let Some(phases) = super::m4_laplace::phases(method) {
        return phases;
    }
    if let Some(phases) = super::series::phases(method) {
        return phases;
    }
    if let Some(phases) = super::m4_dispatch_complex_comb::phases(method) {
        return phases;
    }
    if let Some(phases) = super::conics::phases(method)
        .or_else(|| super::functions::phases(method))
        .or_else(|| m3_phases(method))
        .or_else(|| m1_phases(method))
    {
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
        MethodId::QuadraticVieta => &[
            PhaseId::NormalizeStandardForm,
            PhaseId::IdentifyCoeffs,
            PhaseId::ApplyVieta,
            PhaseId::VerifyAnswer,
        ],
        MethodId::QuadraticCompletingSquare => &[
            PhaseId::NormalizeStandardForm,
            PhaseId::CompleteSquare,
            PhaseId::SolveLinearFactors,
            PhaseId::VerifyAnswer,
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
    let coefficients = match poly_extract::polynomial_coefficients(problem, var)? {
        Some(map) => map,
        None => match super::surd_scale::scaled_equation_coeffs(problem, var)? {
            Some((map, _)) => map,
            None => return Ok(None),
        },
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
    let mut factors = if a.is_one() {
        Vec::new()
    } else {
        vec![rat_expr(a)]
    };
    for (root, multiplicity) in roots {
        let factor = if root.is_zero() {
            Expr::Symbol(var.clone())
        } else {
            Expr::add(vec![Expr::Symbol(var.clone()), rat_expr(&root.neg_val())])
        };
        for _ in 0..*multiplicity {
            factors.push(factor.clone());
        }
    }
    product(factors)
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

pub(crate) fn surd_product(var: &SymbolId, a: &Rat, roots: &[(QuadSurd, u8)]) -> Expr {
    let mut factors = Vec::new();
    if !a.is_one() {
        factors.push(rat_expr(a));
    }
    for (root, multiplicity) in roots {
        let linear = Expr::add(vec![
            Expr::Symbol(var.clone()),
            Expr::mul(vec![Expr::int(-1), root.to_expr()]),
        ]);
        for _ in 0..*multiplicity {
            factors.push(linear.clone());
        }
    }
    product(factors)
}

fn product(mut factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}
