//! Symbolic no-solution and identity certificates for whole-solution audits.

use super::eval;
use super::interval_scan;
use super::obligations::{VerificationContext, target_symbol};
use super::rational_eval::{univariate, univariate_fraction};
use super::solution::coefficient;
use super::sturm;
use super::sym_surd::{self, Sign};
use super::system_verify;
use super::tcb_gates::{
    no_solution_base_set_allowed, no_solution_constant_verdict, quadratic_discriminant_negative_i64,
};
use crate::ast::{Answer, BaseSet, Domain, Expr, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

pub(crate) fn check_no_solution(ctx: &VerificationContext<'_>) -> Option<VerifyFailure> {
    if matches!(ctx.original_problem, Expr::System(_)) {
        return system_verify::check_system_no_solution(ctx);
    }
    let residual = eval::equation_residual(ctx.original_problem).ok().flatten();
    if let Some(value) = residual.as_ref().and_then(eval::constant_of) {
        return no_solution_constant_verdict(value.is_zero());
    }
    let claimed = match ctx.answer {
        Some(Answer::NoSolution { base_set }) => Some(*base_set),
        _ => None,
    };
    if !no_solution_base_set_allowed(ctx.active_domain.base_set, claimed) {
        return Some(VerifyFailure::NoSolutionUnproved);
    }
    if interval_scan::proves_empty_solution_set(ctx) {
        return None;
    }
    if inequality_empty(ctx) {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && super::branch_ineq::proves_empty(ctx.original_problem, ctx.active_domain, &var)
            == Some(true)
    {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && super::ineq_verify::abs_sum_intervals(ctx.original_problem, &var)
            .is_some_and(|intervals| intervals.is_empty())
    {
        return None;
    }
    if empty_numerator(ctx) {
        return None;
    }
    if let Some(var) = target_symbol(ctx, ctx.original_problem)
        && check_symbolic_no_solution(ctx.original_problem, ctx.active_domain, &var).is_none()
    {
        return None;
    }
    let Some(poly) = residual else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    if negative_quadratic_discriminant(&poly, &var) {
        None
    } else {
        Some(VerifyFailure::NoSolutionUnproved)
    }
}
/// True when an inequality is false on every cell and boundary point.
fn inequality_empty(ctx: &VerificationContext<'_>) -> bool {
    let Some((op, left, right)) = interval_scan::rel_parts(ctx.original_problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((numer, denom)) = univariate_fraction(left, right, &var) else {
        return false;
    };
    let (Some(numer_roots), Some(denom_roots)) = (real_roots(&numer), real_roots(&denom)) else {
        return false;
    };
    let mut critical = numer_roots;
    critical.extend(denom_roots);
    let Some(critical) = interval_scan::sorted_critical(critical) else {
        return false;
    };
    let Some(samples) = interval_scan::cell_samples(&critical) else {
        return false;
    };
    !samples.iter().chain(critical.iter()).any(|point| {
        interval_scan::in_domain(ctx, &var, point)
            && interval_scan::holds_at(ctx.original_problem, &var, point, op)
    })
}

fn real_roots(poly: &crate::poly::unipoly::UniPoly) -> Option<Vec<QuadSurd>> {
    interval_scan::roots_of(poly).or_else(|| {
        sturm::real_root_count(poly)
            .ok()
            .filter(|count| *count == 0)
            .map(|_| Vec::new())
    })
}

/// True when the cleared numerator has no real root outside denominator poles.
fn empty_numerator(ctx: &VerificationContext<'_>) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let Some(var) = target_symbol(ctx, ctx.original_problem) else {
        return false;
    };
    let Some((mut numer, denom)) = univariate_fraction(left, right, &var) else {
        return false;
    };
    if numer.is_zero() {
        return false;
    }
    let max_rounds = numer.degree().unwrap_or(0) + 1;
    for _ in 0..max_rounds {
        let Ok(common) = numer.checked_gcd(&denom) else {
            return false;
        };
        if common.degree().unwrap_or(0) == 0 {
            break;
        }
        let Ok((quotient, remainder)) = numer.checked_div_rem(&common) else {
            return false;
        };
        if !remainder.is_zero() {
            return false;
        }
        numer = quotient;
    }
    sturm::real_root_count(&numer).is_ok_and(|count| count == 0)
}

/// True when the univariate polynomial has degree two and a negative discriminant.
fn negative_quadratic_discriminant(poly: &eval::Polynomial, var: &SymbolId) -> bool {
    let Some(coefficients) = univariate(poly, var) else {
        return false;
    };
    if coefficients.keys().any(|degree| *degree > 2) {
        return false;
    }
    let Some(a) = rational(&coefficient(&coefficients, 2)) else {
        return false;
    };
    if a.is_zero() {
        return false;
    }
    let Some(b) = rational(&coefficient(&coefficients, 1)) else {
        return false;
    };
    let Some(c) = rational(&coefficient(&coefficients, 0)) else {
        return false;
    };
    if let (Some(ai), Some(bi), Some(ci)) = (
        a.is_integer().then(|| a.numer().to_i64()).flatten(),
        b.is_integer().then(|| b.numer().to_i64()).flatten(),
        c.is_integer().then(|| c.numer().to_i64()).flatten(),
    ) {
        return quadratic_discriminant_negative_i64(ai, bi, ci);
    }
    let (Some(b_squared), Some(product)) = (b.checked_mul(&b).ok(), a.checked_mul(&c).ok()) else {
        return false;
    };
    let Some(four_ac) = Rat::from_i64(4).checked_mul(&product).ok() else {
        return false;
    };
    b_squared
        .checked_sub(&four_ac)
        .is_ok_and(|discriminant| discriminant.is_negative())
}

/// Symbolic identity check reducing every coefficient modulo `Zero` guards.
pub(crate) fn check_symbolic_identity(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    let Some(coeffs) = sym_surd::equation_coeffs(problem, var) else {
        return Some(VerifyFailure::IdentityUnproved);
    };
    let zeros = sym_surd::zero_constraints(domain);
    let ok = coeffs
        .values()
        .all(|poly| poly.is_zero() || zeros.iter().any(|zero| sym_surd::divisible(poly, zero)));
    if ok {
        None
    } else {
        Some(VerifyFailure::IdentityUnproved)
    }
}
/// Symbolic no-solution check for degree-`<= 2` equations.
pub(crate) fn check_symbolic_no_solution(
    problem: &Expr,
    domain: &Domain,
    var: &SymbolId,
) -> Option<VerifyFailure> {
    let Some(coeffs) = sym_surd::equation_coeffs(problem, var) else {
        return Some(VerifyFailure::NoSolutionUnproved);
    };
    let zeros = sym_surd::zero_constraints(domain);
    let effective = coeffs
        .iter()
        .rev()
        .find(|(_, poly)| !zero_mod(poly, &zeros))
        .map(|(degree, _)| *degree)
        .unwrap_or(0);
    match effective {
        0 => match sym_surd::sign_of(domain, &sym_surd::coeff(&coeffs, 0)) {
            Some(Sign::Zero) | None => Some(VerifyFailure::NoSolutionUnproved),
            Some(_) => None,
        },
        1 => {
            let leading = sym_surd::coeff(&coeffs, 1);
            if sym_surd::nonzero(domain, &leading) {
                Some(VerifyFailure::NoSolutionUnproved)
            } else {
                match sym_surd::sign_of(domain, &sym_surd::coeff(&coeffs, 0)) {
                    Some(Sign::Zero) | None => Some(VerifyFailure::NoSolutionUnproved),
                    Some(_) => None,
                }
            }
        }
        2 => {
            let Ok(disc) = sym_surd::discriminant(
                &sym_surd::coeff(&coeffs, 2),
                &sym_surd::coeff(&coeffs, 1),
                &sym_surd::coeff(&coeffs, 0),
            ) else {
                return Some(VerifyFailure::NoSolutionUnproved);
            };
            (sym_surd::sign_of(domain, &disc) == Some(Sign::Negative))
                .then_some(())
                .map_or(Some(VerifyFailure::NoSolutionUnproved), |()| None)
        }
        _ => Some(VerifyFailure::NoSolutionUnproved),
    }
}

fn zero_mod(
    poly: &crate::poly::multivar::MultiPoly,
    zeros: &[crate::poly::multivar::MultiPoly],
) -> bool {
    poly.is_zero() || zeros.iter().any(|zero| sym_surd::divisible(poly, zero))
}

fn rational(value: &QuadSurd) -> Option<Rat> {
    if value.b().is_zero() {
        Some(value.a().clone())
    } else {
        None
    }
}
