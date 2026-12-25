//! Exponential equation solving for the M2 engine.

use super::alg_eq::{self, difference, equation_parts};
use super::poly_extract::{self, num_error, rat_expr};
use crate::ast::{Domain, Expr, Interval, MathConst, RelOp, Root, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PolyRoots {
    Roots(Vec<Root>),
    ZeroPoly,
    NonPoly,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TransSolution {
    Roots {
        kept: Vec<Root>,
        discarded: Vec<Expr>,
    },
    Interval {
        var: SymbolId,
        intervals: Vec<Interval>,
    },
    /// Holds on every point of the guarded domain.
    Identity(Domain),
    NoSolution,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ExpStep {
    SameBase(Expr),
    TakeLog(Expr),
    NoSolution,
}
pub(crate) fn const_surd(expr: &Expr) -> Option<QuadSurd> {
    QuadSurd::try_from_expr(&canon(expr).ok()?).ok().flatten()
}
pub(crate) fn const_rational(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}
pub(crate) fn is_valid_base(base: &Expr) -> bool {
    matches!(base, Expr::Const(MathConst::E | MathConst::Pi))
        || const_rational(base).is_some_and(|value| value.is_positive() && !value.is_one())
}
pub(crate) fn log_target(argument: &Expr, base: &Expr) -> Expr {
    match base {
        Expr::Const(MathConst::E) => Expr::ln(argument.clone()),
        Expr::Int(value) if value.to_i64() == Some(10) => Expr::log10(argument.clone()),
        _ => Expr::log(argument.clone(), base.clone()),
    }
}
fn single_exp(problem: &Expr) -> Option<(Expr, Expr, Expr)> {
    let (left, right) = equation_parts(problem)?;
    let (base, exponent, constant) = match (left, right) {
        (Expr::Pow(b, e), other) if is_valid_base(b) => {
            (b.as_ref().clone(), e.as_ref().clone(), other.clone())
        }
        (other, Expr::Pow(b, e)) if is_valid_base(b) => {
            (b.as_ref().clone(), e.as_ref().clone(), other.clone())
        }
        _ => return None,
    };
    constant
        .free_symbols()
        .is_empty()
        .then_some((base, exponent, constant))
}
fn both_exp(problem: &Expr) -> Option<(Expr, Expr, Expr, Expr)> {
    let (Expr::Pow(b1, e1), Expr::Pow(b2, e2)) = equation_parts(problem)? else {
        return None;
    };
    (is_valid_base(b1) && is_valid_base(b2)).then(|| {
        (
            b1.as_ref().clone(),
            e1.as_ref().clone(),
            b2.as_ref().clone(),
            e2.as_ref().clone(),
        )
    })
}
fn split_scaled(term: &Expr) -> Option<(Rat, Expr, Expr)> {
    match term {
        Expr::Pow(base, exponent) if is_valid_base(base) => {
            Some((Rat::one(), base.as_ref().clone(), exponent.as_ref().clone()))
        }
        Expr::Mul(items) => {
            let mut coefficient = Rat::one();
            let mut power = None;
            for item in items {
                match item {
                    Expr::Int(value) => {
                        coefficient = coefficient
                            .checked_mul(&Rat::from_int(value.clone()))
                            .ok()?;
                    }
                    Expr::Rat(value) => {
                        coefficient = coefficient.checked_mul(value).ok()?;
                    }
                    Expr::Pow(base, exponent) if is_valid_base(base) && power.is_none() => {
                        power = Some((base.as_ref().clone(), exponent.as_ref().clone()));
                    }
                    _ => return None,
                }
            }
            let (base, exponent) = power?;
            Some((coefficient, base, exponent))
        }
        _ => None,
    }
}

/// Parses `sum c_i * b^(a*x + d_i) + d = 0` into `(C, b, a*x, -d/C)`.
pub(crate) fn scaled_single_exp(problem: &Expr) -> Option<(Rat, Expr, Expr, Expr)> {
    let raw = poly_extract::equation_residual(problem)?;
    let residual = crate::canon::canon_expand(&raw).ok().unwrap_or(raw);
    let items = flatten_add(&residual);
    let mut terms = Vec::new();
    let mut constant = Rat::zero();
    for item in &items {
        if let Some((coefficient, base, exponent)) = split_scaled(item) {
            if exponent.free_symbols().is_empty() {
                return None;
            }
            terms.push((coefficient, base, exponent));
        } else {
            let value = const_surd(item).filter(|value| value.b().is_zero())?;
            constant = constant.checked_add(value.a()).ok()?;
        }
    }
    if terms.len() == 1 {
        let (coefficient, base, exponent) = terms.remove(0);
        let value = constant.neg_val().checked_div(&coefficient).ok()?;
        return Some((coefficient, base, exponent, rat_expr(&value)));
    }
    combine_shifted_exp_terms(terms, &constant)
}

fn combine_shifted_exp_terms(
    terms: Vec<(Rat, Expr, Expr)>,
    constant: &Rat,
) -> Option<(Rat, Expr, Expr, Expr)> {
    let (_, base, first_exp) = terms.first()?;
    let base_rat = const_rational(base)?;
    let var = first_exp.free_symbols().into_iter().next()?;
    if first_exp.free_symbols().len() != 1 {
        return None;
    }
    let (slope, _) = affine_coefficients(first_exp, &var).ok()??;
    let mut total = Rat::zero();
    for (coeff, item_base, exponent) in &terms {
        if item_base != base {
            return None;
        }
        let (item_slope, shift) = affine_coefficients(exponent, &var).ok()??;
        if item_slope != slope {
            return None;
        }
        let scale = rat_power(&base_rat, &shift)?;
        let weighted = coeff.checked_mul(&scale).ok()?;
        total = total.checked_add(&weighted).ok()?;
    }
    if total.is_zero() {
        return None;
    }
    let base_exponent = if slope.is_one() {
        Expr::Symbol(var)
    } else {
        Expr::mul(vec![rat_expr(&slope), Expr::Symbol(var)])
    };
    let value = constant.neg_val().checked_div(&total).ok()?;
    Some((total, base.clone(), base_exponent, rat_expr(&value)))
}

fn flatten_add(expr: &Expr) -> Vec<Expr> {
    match expr {
        Expr::Add(items) => items.iter().flat_map(flatten_add).collect(),
        other => vec![other.clone()],
    }
}

/// Returns `(coefficient, c * b^e = -d)` for an isolated scaled exponential.
pub(crate) fn isolate_scaled(problem: &Expr) -> Option<(Expr, Expr)> {
    let (coefficient, base, exponent, value) = scaled_single_exp(problem)?;
    let coefficient_expr = rat_expr(&coefficient);
    let scaled = const_rational(&value)?.checked_mul(&coefficient).ok()?;
    let left = if coefficient.is_one() {
        Expr::pow(base, exponent)
    } else {
        Expr::mul(vec![coefficient_expr.clone(), Expr::pow(base, exponent)])
    };
    let after = Expr::rel(RelOp::Eq, left, rat_expr(&scaled));
    Some((coefficient_expr, after))
}

/// Returns `(coefficient, base, exponent, right)` for a scaled equation.
pub(crate) fn scaled_isolated(problem: &Expr) -> Option<(Rat, Expr, Expr, Expr)> {
    let (left, right) = equation_parts(problem)?;
    let (coefficient, base, exponent) = split_scaled(left)?;
    Some((coefficient, base, exponent, right.clone()))
}

fn roots_or_none(residual: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    match roots_of_expression(residual, var)? {
        PolyRoots::Roots(roots) if roots.is_empty() => Ok(TransSolution::NoSolution),
        PolyRoots::Roots(roots) => Ok(TransSolution::Roots {
            kept: roots,
            discarded: Vec::new(),
        }),
        PolyRoots::ZeroPoly => Err(Unsupported::OutOfScope("transcendental_identity")),
        PolyRoots::NonPoly => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
    }
}
fn const_sign(expr: &Expr) -> Option<core::cmp::Ordering> {
    if matches!(expr, Expr::Const(MathConst::E)) {
        return Some(core::cmp::Ordering::Greater);
    }
    if let Expr::Pow(base, exp) = expr {
        if matches!(base.as_ref(), Expr::Const(MathConst::E)) {
            return Some(core::cmp::Ordering::Greater);
        }
        if const_rational(base).is_some_and(|b| b.is_positive()) && const_rational(exp).is_some() {
            return Some(core::cmp::Ordering::Greater);
        }
    }
    const_surd(expr)?.sign_real().ok()
}
pub(crate) fn exp_apply(problem: &Expr, var: &SymbolId) -> Result<Option<ExpStep>, Unsupported> {
    let canonical = canon(problem)?;
    let problem = &canonical;
    if let Some((base, exponent, constant)) = single_exp(problem) {
        let sign = const_sign(&constant)
            .ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))?;
        if sign != core::cmp::Ordering::Greater {
            return Ok(Some(ExpStep::NoSolution));
        }
        let target = canon(&log_target(&constant, &base))?;
        return Ok(Some(if const_rational(&target).is_some() {
            ExpStep::SameBase(Expr::rel(RelOp::Eq, exponent, target))
        } else {
            ExpStep::TakeLog(Expr::rel(RelOp::Eq, exponent, target))
        }));
    }
    if let Some((b1, e1, b2, e2)) = both_exp(problem) {
        let ratio = if b1 == b2 {
            Expr::int(1)
        } else {
            canon(&log_target(&b2, &b1))?
        };
        let Some(k) = const_rational(&ratio) else {
            return Ok(None);
        };
        let rhs = Expr::mul(vec![rat_expr(&k), e2]);
        return Ok(Some(ExpStep::SameBase(canon(&Expr::rel(
            RelOp::Eq,
            e1,
            rhs,
        ))?)));
    }
    if let Some((left, right)) = equation_parts(problem)
        && let Some((reduced, _)) =
            super::exp_common_base::common_base_eq_reduction(left, right, var)?
    {
        return Ok(Some(ExpStep::SameBase(canon(&reduced)?)));
    }
    Ok(None)
}
fn form_solution(
    base: &Expr,
    exponent: &Expr,
    constant: &Expr,
    var: &SymbolId,
) -> Result<TransSolution, Unsupported> {
    let sign =
        const_sign(constant).ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))?;
    if sign != core::cmp::Ordering::Greater {
        return Ok(TransSolution::NoSolution);
    }
    let target = canon(&log_target(constant, base))?;
    if const_rational(&target).is_some() {
        return roots_or_none(&difference(exponent, &target), var);
    }
    let Some(root) = linear_target_root(exponent, &target, var)? else {
        return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
    };
    Ok(TransSolution::Roots {
        kept: vec![Root {
            expr: root,
            multiplicity: 1,
        }],
        discarded: Vec::new(),
    })
}
fn aligned_solution(
    first: (&Expr, &Expr),
    second: (&Expr, &Expr),
    var: &SymbolId,
) -> Result<TransSolution, Unsupported> {
    let ratio = if first.0 == second.0 {
        Expr::int(1)
    } else {
        canon(&log_target(second.0, first.0))?
    };
    let k =
        const_rational(&ratio).ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))?;
    roots_or_none(
        &difference(first.1, &Expr::mul(vec![rat_expr(&k), second.1.clone()])),
        var,
    )
}
pub(crate) fn exp_solution(problem: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    let canonical = canon(problem)?;
    let problem = &canonical;
    if let Some((base, exponent, constant)) = single_exp(problem) {
        return form_solution(&base, &exponent, &constant, var);
    }
    if let Some((_coefficient, base, exponent, value)) = scaled_single_exp(problem) {
        return form_solution(&base, &exponent, &value, var);
    }
    if let Some((b1, e1, b2, e2)) = both_exp(problem) {
        if let Some(root) = different_base_root(&b1, &e1, &b2, &e2, var)? {
            return Ok(TransSolution::Roots {
                kept: vec![Root {
                    expr: root,
                    multiplicity: 1,
                }],
                discarded: Vec::new(),
            });
        }
        return aligned_solution((&b1, &e1), (&b2, &e2), var);
    }
    if let Some((left, right)) = equation_parts(problem)
        && let Some((reduced, _)) =
            super::exp_common_base::common_base_eq_reduction(left, right, var)?
        && let Some((rl, rr)) = equation_parts(&reduced)
    {
        if let Ok(sol) = roots_or_none(&difference(rl, rr), var) {
            return Ok(sol);
        }
        if let Ok(sub) = super::api::solve(
            &reduced,
            &crate::ast::Opts::new().with_target_var(var.clone()),
        ) {
            match sub.answer {
                crate::ast::Answer::RootSet { roots, .. } => {
                    return Ok(TransSolution::Roots {
                        kept: roots,
                        discarded: Vec::new(),
                    });
                }
                crate::ast::Answer::NoSolution { .. } => return Ok(TransSolution::NoSolution),
                _ => {}
            }
        }
    }
    match super::eq_kernels::quadratic_exp_solution(problem, var)? {
        Some(solution) => Ok(solution),
        None => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
    }
}

/// Solves `a^(p*x+q) = b^(r*x+s)` by taking logarithms of both sides.
fn different_base_root(
    b1: &Expr,
    e1: &Expr,
    b2: &Expr,
    e2: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some((p, q)) = affine_coefficients(e1, var)? else {
        return Ok(None);
    };
    let Some((r, s)) = affine_coefficients(e2, var)? else {
        return Ok(None);
    };
    let (Some(b1), Some(b2)) = (const_rational(b1), const_rational(b2)) else {
        return Ok(None);
    };
    let Some(base) = power_ratio(&b1, &p, &b2, &r) else {
        return Ok(None);
    };
    let Some(argument) = power_ratio(&b2, &s, &b1, &q) else {
        return Ok(None);
    };
    if base.is_one() || !base.is_positive() || !argument.is_positive() {
        return Ok(None);
    }
    let (base, argument) = if base < Rat::one() {
        let inverse_base = Rat::one().checked_div(&base).map_err(num_error)?;
        let inverse_argument = Rat::one().checked_div(&argument).map_err(num_error)?;
        (inverse_base, inverse_argument)
    } else {
        (base, argument)
    };
    let root = canon(&Expr::log(rat_expr(&argument), rat_expr(&base)))?;
    Ok(Some(root))
}

fn affine_coefficients(expr: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(expr, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let slope = coefficients.get(&1).cloned().unwrap_or_else(Rat::zero);
    let constant = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
    Ok((!slope.is_zero()).then_some((slope, constant)))
}

/// `base^exponent / divisor^divisor_exponent` when both powers are rational.
fn power_ratio(base: &Rat, exponent: &Rat, divisor: &Rat, other: &Rat) -> Option<Rat> {
    let top = rat_power(base, exponent)?;
    let bottom = rat_power(divisor, other)?;
    top.checked_div(&bottom).ok()
}

fn rat_power(base: &Rat, exponent: &Rat) -> Option<Rat> {
    if !exponent.is_integer() {
        return None;
    }
    let power = i32::try_from(exponent.numer().to_i64()?).ok()?;
    base.checked_pow(power).ok()
}

pub(crate) fn roots_of_expression(
    residual: &Expr,
    var: &SymbolId,
) -> Result<PolyRoots, Unsupported> {
    let Some(poly) = alg_eq::expression_root_unipoly(residual, var)? else {
        return Ok(PolyRoots::NonPoly);
    };
    if poly.is_zero() {
        return Ok(PolyRoots::ZeroPoly);
    }
    let extraction = alg_eq::real_roots(&poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("irreducible_high_degree_poly"));
    }
    Ok(PolyRoots::Roots(
        extraction
            .roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
    ))
}

pub(crate) fn linear_target_root(
    exponent: &Expr,
    target: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(exponent, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    let a = coefficients.get(&1).cloned().unwrap_or_else(Rat::zero);
    if a.is_zero() {
        return Ok(None);
    }
    let d = coefficients.get(&0).cloned().unwrap_or_else(Rat::zero);
    let numerator = Expr::add(vec![target.clone(), rat_expr(&d.neg_val())]);
    Ok(Some(canon(&Expr::mul(vec![
        numerator,
        Expr::pow(rat_expr(&a), Expr::int(-1)),
    ]))?))
}

pub(crate) fn substitution_expr(problem: &Expr, var: &SymbolId) -> Option<Expr> {
    let (base, _, slope) = super::trans_steps::quadratic_candidate(problem, var).ok()??;
    let power = substitution_power(base, &slope, var)?;
    // An assignment to a subexpression requires that exact power in the input.
    contains_power(problem, &power).then_some(power)
}

pub(super) fn substitution_power(base: Expr, slope: &Rat, var: &SymbolId) -> Option<Expr> {
    let exponent = canon(&Expr::mul(vec![rat_expr(slope), Expr::Symbol(var.clone())])).ok()?;
    Some(Expr::pow(base, exponent))
}

pub(super) fn contains_power(expr: &Expr, power: &Expr) -> bool {
    expr == power || expr.any_child(|child| contains_power(child, power))
}
