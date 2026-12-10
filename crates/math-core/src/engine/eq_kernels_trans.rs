//! Transcendental, logarithmic and absolute kernel adapters for equation solving.

use crate::ast::{
    Answer, BaseSet, Completeness, Constraint, Expr, InjectiveKind, Obligation, RelOp, Root,
    SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::canon_expand;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, no_solution, outcome};
use super::log_eq::{self, LogStep};
use super::poly_extract::{self, num_error, rat_expr};
use super::transcendental_eq::{
    self, ExpStep, TransSolution, const_rational, is_valid_base, log_target,
};

pub(super) fn exp_injective(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let step = match transcendental_eq::exp_apply(current, var)? {
        None => transcendental_eq::exp_apply(problem, var)?,
        found => found,
    };
    if step.is_some() {
        return Ok(step.and_then(|step| injective_step(current, step)));
    }
    match scaled_injective(current, var)? {
        Some(outcome) => Ok(Some(outcome)),
        None => Ok(None),
    }
}

fn injective_step(current: &Expr, step: ExpStep) -> Option<KernelOutcome> {
    match step {
        ExpStep::NoSolution => Some(no_solution(current)),
        ExpStep::SameBase(after) => Some(injective_outcome(after, InjectiveKind::ExpSameBase)),
        ExpStep::TakeLog(after) => Some(injective_outcome(after, InjectiveKind::ExpTakeLog)),
    }
}

fn scaled_injective(current: &Expr, var: &SymbolId) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((coefficient, base, exponent, value)) = transcendental_eq::scaled_isolated(current)
    else {
        return Ok(None);
    };
    let target = if coefficient.is_one() {
        value
    } else {
        canon(&Expr::mul(vec![
            value,
            Expr::pow(rat_expr(&coefficient), Expr::int(-1)),
        ]))?
    };
    let normalized = Expr::rel(RelOp::Eq, Expr::pow(base, exponent), target);
    let Some(step) = transcendental_eq::exp_apply(&normalized, var)? else {
        return Ok(None);
    };
    Ok(injective_step(current, step))
}

pub(super) fn log_injective(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    Ok(log_eq::log_apply_step(problem, var).map(|step| match step {
        LogStep::Lift(after) => injective_outcome(after, InjectiveKind::LogLift),
        LogStep::SameBase(after) => injective_outcome(after, InjectiveKind::LogSameBase),
    }))
}

fn injective_outcome(after: Expr, kind: InjectiveKind) -> KernelOutcome {
    outcome(after, Obligation::ApplyInjective { kind }, None, Vec::new())
}

pub(super) fn final_from(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    guards: &[Constraint],
    solver: fn(&Expr, &SymbolId) -> Result<TransSolution, Unsupported>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let solution = solver(problem, var)?;
    Ok(Some(match solution {
        TransSolution::NoSolution => trans_no_solution(current),
        TransSolution::Interval { var, intervals } => {
            let mut result = outcome(
                current.clone(),
                Obligation::IntervalSignProof,
                Some(Answer::IntervalSet { var, intervals }),
                Vec::new(),
            );
            result.guards = guards.to_vec();
            result
        }
        TransSolution::Roots { kept, discarded } if kept.is_empty() => {
            super::eq_kernels::with_root_checks(
                trans_no_solution(current),
                problem,
                var,
                guards,
                &[],
                &discarded,
            )
        }
        TransSolution::Roots { kept, discarded } => super::eq_kernels::with_root_checks(
            outcome(
                current.clone(),
                Obligation::DomainFilter {
                    discarded: discarded.clone(),
                },
                Some(Answer::RootSet {
                    roots: kept.clone(),
                    completeness: Completeness::Complete,
                }),
                discarded.clone(),
            ),
            problem,
            var,
            guards,
            &kept,
            &discarded,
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

/// Solves a quadratic in `b^x`, discarding non-positive substitution roots.
///
/// # Errors
///
/// Propagates canonicalization and numeric budget failures.
pub(crate) fn quadratic_exp_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let cleared = clear_exp_fraction(problem);
    let source = cleared.as_ref().unwrap_or(problem);
    let Some(residual) = poly_extract::equation_residual(source) else {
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
        let Some((coefficients, slope)) = quad_coefficients(&terms, &candidate, var)? else {
            continue;
        };
        let poly = UniPoly::from_coeffs(coefficients)
            .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        if poly.is_zero() {
            continue;
        }
        let extraction = super::alg_eq::real_roots(&poly)?;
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
            let raw_log = log_target(&root, &candidate);
            let root_expr = if slope.is_one() {
                canon(&raw_log)?
            } else {
                canon(&Expr::mul(vec![
                    raw_log,
                    Expr::pow(rat_expr(&slope), Expr::int(-1)),
                ]))?
            };
            roots.push(Root {
                expr: root_expr,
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

/// Clears a single denominator in `(A)/(B) = C` when `B` contains exponentials.
fn clear_exp_fraction(problem: &Expr) -> Option<Expr> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let (frac_side, other) = if let Some((n, d)) = split_single_denom(left) {
        ((n, d), right.as_ref())
    } else if let Some((n, d)) = split_single_denom(right) {
        ((n, d), left.as_ref())
    } else {
        return None;
    };
    let (numer, denom) = frac_side;
    Some(Expr::rel(
        RelOp::Eq,
        numer,
        Expr::mul(vec![other.clone(), denom]),
    ))
}

fn split_single_denom(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut num = Vec::new();
    let mut den = None;
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1))
            && den.is_none()
            && !base.free_symbols().is_empty()
        {
            den = Some(base.as_ref().clone());
        } else {
            num.push(item.clone());
        }
    }
    let denom = den?;
    let numer = match num.len() {
        0 => Expr::int(1),
        1 => num.remove(0),
        _ => Expr::mul(num),
    };
    Some((numer, denom))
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

/// Extracts `(effective_slope, shift_scale)` for `base^(a*x + c)` relative to `candidate`.
fn quad_degree_and_shift(
    exponent: &Expr,
    base: &Expr,
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(exponent, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let Some(slope) = coefficients.get(&1) else {
        return Ok(None);
    };
    let shift = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
    let shift_scale = if shift.is_zero() {
        Rat::one()
    } else {
        let Some(base_rat) = const_rational(base) else {
            return Ok(None);
        };
        let Some(k) = shift
            .is_integer()
            .then(|| shift.numer().to_i64())
            .flatten()
            .filter(|n| n.unsigned_abs() <= 12)
            .and_then(|n| i32::try_from(n).ok())
        else {
            return Ok(None);
        };
        match base_rat.checked_pow(k) {
            Ok(val) => val,
            Err(_) => return Ok(None),
        }
    };
    let ratio = canon(&log_target(base, candidate))?;
    let Some(power) =
        const_rational(&ratio).filter(|value| value.is_integer() && !value.is_negative())
    else {
        return Ok(None);
    };
    Ok(power.checked_mul(slope).ok().map(|deg| (deg, shift_scale)))
}

fn quad_coefficients(
    terms: &[Expr],
    candidate: &Expr,
    var: &SymbolId,
) -> Result<Option<(Vec<Rat>, Rat)>, Unsupported> {
    let mut entries: Vec<(Rat, Rat)> = Vec::new();
    for term in terms {
        let (value, core) = split_quad_term(term);
        if core.free_symbols().is_empty() {
            entries.push((Rat::zero(), value));
            continue;
        }
        let Expr::Pow(base, exponent) = &core else {
            return Ok(None);
        };
        if !is_valid_base(base) {
            return Ok(None);
        }
        let Some((degree, shift_scale)) = quad_degree_and_shift(exponent, base, candidate, var)?
        else {
            return Ok(None);
        };
        let scaled = value.checked_mul(&shift_scale).map_err(num_error)?;
        entries.push((degree, scaled));
    }
    let Some(unit_slope) = common_slope(&entries) else {
        return Ok(None);
    };
    let mut int_entries = Vec::with_capacity(entries.len());
    let (mut min_d, mut max_d) = (0i64, 0i64);
    for (deg, coeff) in entries {
        let q = deg.checked_div(&unit_slope).map_err(num_error)?;
        let Some(d) = q.is_integer().then(|| q.numer().to_i64()).flatten() else {
            return Ok(None);
        };
        min_d = min_d.min(d);
        max_d = max_d.max(d);
        int_entries.push((d, coeff));
    }
    let shift = if min_d < 0 { -min_d } else { 0 };
    let span = max_d + shift;
    if !(1..=4).contains(&span) {
        return Ok(None);
    }
    let mut coefficients = vec![Rat::zero(); usize::try_from(span + 1).unwrap_or(5)];
    for (d, coeff) in int_entries {
        let idx = usize::try_from(d + shift)
            .map_err(|_| Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        coefficients[idx] = coefficients[idx].checked_add(&coeff).map_err(num_error)?;
    }
    Ok(Some((coefficients, unit_slope)))
}

fn common_slope(entries: &[(Rat, Rat)]) -> Option<Rat> {
    let mut g: Option<i64> = None;
    for (deg, _) in entries {
        if deg.is_zero() {
            continue;
        }
        let n = deg
            .is_integer()
            .then(|| deg.numer().to_i64())
            .flatten()?
            .abs();
        g = Some(match g {
            None => n,
            Some(prev) => gcd_i64(prev, n),
        });
    }
    let g = g.filter(|&v| v >= 1)?;
    Some(Rat::from_i64(g))
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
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

pub(super) fn flatten_terms(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Add(items) => items.iter().flat_map(flatten_terms).collect(),
        other => vec![other.clone()],
    }
}

pub(super) fn has_var_power(expr: &Expr, var: &SymbolId) -> bool {
    match expr {
        Expr::Pow(_, exponent) => {
            exponent.free_symbols().contains(var)
                || exponent.any_child(|child| has_var_power(child, var))
        }
        other => other.any_child(|child| has_var_power(child, var)),
    }
}

pub(super) fn isolate_scaled(
    current: &Expr,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some((_coefficient, after)) = transcendental_eq::isolate_scaled(problem) else {
        return Ok(None);
    };
    if after == *current {
        return Ok(None);
    }
    Ok(Some(outcome(after, Obligation::EqAddSub, None, Vec::new())))
}

pub(super) fn isolate_single_abs(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let residual = crate::canon::canon(&super::alg_eq::difference(left, right))?;
    let mut found: Option<(Rat, Expr)> = None;
    let mut rest = Vec::new();
    for term in flatten_terms(&residual) {
        if let Some((coeff, inner)) = super::abs_eq::scaled_abs(&term) {
            if found.is_some() {
                return Ok(None);
            }
            found = Some((coeff, inner.clone()));
        } else if super::classify_helpers::contains_abs(&term, var) {
            return Ok(None);
        } else {
            rest.push(term);
        }
    }
    let Some((coeff, inner)) = found else {
        return Ok(None);
    };
    let neg_inv = Rat::from_i64(-1)
        .checked_div(&coeff)
        .map_err(super::poly_extract::num_error)?;
    let sum = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let rhs = crate::canon::canon(&Expr::mul(vec![
        super::poly_extract::rat_expr(&neg_inv),
        sum,
    ]))?;
    Ok(Some((inner, rhs)))
}
