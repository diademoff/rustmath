//! Absolute-value equation case splitting for the M2 engine.

use crate::ast::{
    Answer, Bound, BranchConnector, CaseItem, CaseSplitKind, Condition, Confidence, Endpoint, Expr,
    FuncKind, Interval, RelOp, Root, StepDetail, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::canon::interval::coalesce_intervals;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg_eq::{self, difference, equation_parts};
use super::poly_extract::{self, num_error, rat_expr};
use super::transcendental_eq::{PolyRoots, TransSolution, roots_of_expression};

fn abs_arg(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.first().filter(|a| !a.free_symbols().is_empty()),
        _ => None,
    }
}

fn const_rational(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ if expr.free_symbols().is_empty() => {
            crate::canon::eval::as_rat(&crate::canon::canon(expr).ok()?)
        }
        _ => None,
    }
}

fn partition(
    problem: &Expr,
    var: &SymbolId,
    candidates: Vec<Expr>,
) -> Result<TransSolution, Unsupported> {
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for candidate in candidates {
        if alg_eq::residual_is_zero(problem, var, &candidate)? {
            kept.push(Root {
                expr: candidate,
                multiplicity: 1,
            });
        } else {
            discarded.push(candidate);
        }
    }
    discarded.sort();
    discarded.dedup();
    if kept.is_empty() {
        return Ok(TransSolution::NoSolution);
    }
    Ok(TransSolution::Roots { kept, discarded })
}

fn pair_roots(first: &Expr, second: &Expr, var: &SymbolId) -> Result<Vec<Expr>, Unsupported> {
    let mut roots = Vec::new();
    for multiplier in [Expr::int(1), Expr::int(-1)] {
        let residual = difference(first, &Expr::mul(vec![multiplier, second.clone()]));
        match roots_of_expression(&residual, var)? {
            PolyRoots::Roots(found) => roots.extend(found.into_iter().map(|root| root.expr)),
            PolyRoots::ZeroPoly => return Err(Unsupported::OutOfScope("abs_interval_solution")),
            PolyRoots::NonPoly => {
                return Err(Unsupported::OutOfScope("mixed_transcendental_equation"));
            }
        }
    }
    roots.sort();
    roots.dedup();
    Ok(roots)
}

fn solve_pair(
    problem: &Expr,
    first: &Expr,
    second: &Expr,
    var: &SymbolId,
) -> Result<TransSolution, Unsupported> {
    partition(problem, var, pair_roots(first, second, var)?)
}

type ScaledAbs<'a> = (Rat, &'a Expr);

pub(super) fn scaled_abs(expr: &Expr) -> Option<ScaledAbs<'_>> {
    if let Some(inner) = abs_arg(expr) {
        return Some((Rat::one(), inner));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut found = None;
    for item in items {
        if let Some(value) = const_rational(item) {
            coeff = coeff.checked_mul(&value).ok()?;
        } else if found.is_none() {
            found = Some(abs_arg(item)?);
        } else {
            return None;
        }
    }
    let inner = found?;
    (!coeff.is_zero()).then_some((coeff, inner))
}

fn two_abs(expr: &Expr) -> Option<(ScaledAbs<'_>, ScaledAbs<'_>)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    Some((scaled_abs(first)?, scaled_abs(second)?))
}

fn linear(expr: &Expr, var: &SymbolId) -> Result<Option<(Rat, Rat)>, Unsupported> {
    let Some(coefficients) = poly_extract::expression_coefficients(expr, var)? else {
        return Ok(None);
    };
    if coefficients.keys().any(|degree| *degree > 1) {
        return Ok(None);
    }
    Ok(Some((
        coefficients.get(&1).cloned().unwrap_or_else(Rat::zero),
        coefficients.get(&0).cloned().unwrap_or_else(Rat::zero),
    )))
}

fn linear_value(a: &Rat, b: &Rat, point: &Rat) -> Result<Rat, Unsupported> {
    let value = a.checked_mul(point).map_err(num_error)?;
    value.checked_add(b).map_err(num_error)
}

enum CellSolution {
    None,
    Point(Rat),
    All,
}

fn cell_solution(
    first: (&Rat, &Rat, &Rat),
    second: (&Rat, &Rat, &Rat),
    constant: &Rat,
    sample: &Rat,
) -> Result<CellSolution, Unsupported> {
    let weight = |(c, a, b): (&Rat, &Rat, &Rat)| -> Result<Rat, Unsupported> {
        let sign = if linear_value(a, b, sample)?.is_positive() {
            Rat::one()
        } else {
            Rat::from_i64(-1)
        };
        c.checked_mul(&sign).map_err(num_error)
    };
    let w1 = weight(first)?;
    let w2 = weight(second)?;
    let slope = w1
        .checked_mul(first.1)
        .map_err(num_error)?
        .checked_add(&w2.checked_mul(second.1).map_err(num_error)?)
        .map_err(num_error)?;
    let intercept = w1
        .checked_mul(first.2)
        .map_err(num_error)?
        .checked_add(&w2.checked_mul(second.2).map_err(num_error)?)
        .map_err(num_error)?;
    if slope.is_zero() {
        return Ok(if &intercept == constant {
            CellSolution::All
        } else {
            CellSolution::None
        });
    }
    let numerator = constant.checked_sub(&intercept).map_err(num_error)?;
    Ok(CellSolution::Point(
        numerator.checked_div(&slope).map_err(num_error)?,
    ))
}

fn cell_interval(low: Option<&Rat>, high: Option<&Rat>) -> Result<Interval, Unsupported> {
    let lower = low.map_or_else(Bound::neg_inf, |value| Bound::open(rat_expr(value)));
    let upper = high.map_or_else(Bound::pos_inf, |value| Bound::open(rat_expr(value)));
    Interval::new(lower, upper)
}

#[allow(clippy::too_many_lines)]
fn piecewise(
    problem: &Expr,
    first: (&Rat, &Expr),
    second: (&Rat, &Expr),
    constant: &Rat,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((a1, b1)) = linear(first.1, var)? else {
        return Ok(None);
    };
    let Some((a2, b2)) = linear(second.1, var)? else {
        return Ok(None);
    };
    if a1.is_zero() || a2.is_zero() {
        return Ok(None);
    }
    let r1 = b1.neg_val().checked_div(&a1).map_err(num_error)?;
    let r2 = b2.neg_val().checked_div(&a2).map_err(num_error)?;
    let (low, high) = if r1 <= r2 { (r1, r2) } else { (r2, r1) };
    let one = Rat::one();
    let below = low.checked_sub(&one).map_err(num_error)?;
    let above = high.checked_add(&one).map_err(num_error)?;
    let mut cells = vec![(None, Some(&low), below)];
    if low != high {
        let middle = low
            .checked_add(&high)
            .map_err(num_error)?
            .checked_div(&Rat::from_i64(2))
            .map_err(num_error)?;
        cells.push((Some(&low), Some(&high), middle));
    }
    cells.push((Some(&high), None, above));
    let mut raw = Vec::new();
    let first_coeffs = (first.0, &a1, &b1);
    let second_coeffs = (second.0, &a2, &b2);
    for (lower, upper, sample) in cells {
        match cell_solution(first_coeffs, second_coeffs, constant, &sample)? {
            CellSolution::None => {}
            CellSolution::All => raw.push(cell_interval(lower, upper)?),
            CellSolution::Point(root) => {
                let inside = lower.is_none_or(|value| root > *value)
                    && upper.is_none_or(|value| root < *value);
                if inside && alg_eq::residual_is_zero(problem, var, &rat_expr(&root))? {
                    raw.push(Interval::point(rat_expr(&root)));
                }
            }
        }
    }
    if alg_eq::residual_is_zero(problem, var, &rat_expr(&low))? {
        raw.push(Interval::point(rat_expr(&low)));
    }
    if low != high && alg_eq::residual_is_zero(problem, var, &rat_expr(&high))? {
        raw.push(Interval::point(rat_expr(&high)));
    }
    let intervals = coalesce_intervals(raw, &Condition::empty())?;
    if intervals.is_empty() {
        return Ok(Some(TransSolution::NoSolution));
    }
    if let Some(roots) = point_roots(&intervals) {
        return Ok(Some(TransSolution::Roots {
            kept: roots,
            discarded: Vec::new(),
        }));
    }
    Ok(Some(TransSolution::Interval {
        var: var.clone(),
        intervals,
    }))
}

fn point_roots(intervals: &[Interval]) -> Option<Vec<Root>> {
    let mut roots = Vec::new();
    for interval in intervals {
        let (Endpoint::Finite(lower), Endpoint::Finite(upper)) =
            (interval.lower().endpoint(), interval.upper().endpoint())
        else {
            return None;
        };
        if lower != upper || !interval.lower().is_inclusive() || !interval.upper().is_inclusive() {
            return None;
        }
        roots.push(Root {
            expr: lower.clone(),
            multiplicity: 1,
        });
    }
    Some(roots)
}

fn solve_sum(problem: &Expr, var: &SymbolId) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let ((c1, first), (c2, second), constant) = if let Some((first, second)) = two_abs(left) {
        let Some(constant) = const_rational(right) else {
            return Ok(None);
        };
        (first, second, constant)
    } else if let Some((first, second)) = two_abs(right) {
        let Some(constant) = const_rational(left) else {
            return Ok(None);
        };
        (first, second, constant)
    } else {
        return Ok(None);
    };
    if c1.is_positive() && c2.is_positive() && constant.is_negative() {
        return Ok(Some(TransSolution::NoSolution));
    }
    piecewise(problem, (&c1, first), (&c2, second), &constant, var)
}

fn solve_single(problem: &Expr, var: &SymbolId) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (argument, other) = if let Some(argument) = abs_arg(left) {
        (argument.clone(), right.clone())
    } else if let Some(argument) = abs_arg(right) {
        (argument.clone(), left.clone())
    } else if let Some(pair) = super::eq_kernels_trans::isolate_single_abs(left, right, var)? {
        pair
    } else {
        return Ok(None);
    };
    if let Some(second) = abs_arg(&other) {
        return Ok(Some(solve_pair(problem, &argument, second, var)?));
    }
    if super::classify_helpers::contains_abs(&other, var) {
        return Ok(None);
    }
    if let Some(constant) = const_rational(&other) {
        if constant.is_negative() {
            return Ok(Some(TransSolution::NoSolution));
        }
        if let Some(nested) = solve_nested_abs(problem, &argument, &constant, var)? {
            return Ok(Some(nested));
        }
        if constant.is_zero() {
            let roots = pair_roots(&argument, &Expr::int(0), var)?;
            return Ok(Some(partition(problem, var, roots)?));
        }
    } else if QuadSurd::try_from_expr(&other)
        .ok()
        .flatten()
        .is_some_and(|value| value.sign_real().ok() == Some(core::cmp::Ordering::Less))
    {
        return Ok(Some(TransSolution::NoSolution));
    }
    Ok(Some(solve_pair(problem, &argument, &other, var)?))
}

fn abs_offset(expr: &Expr) -> Option<(&Expr, Rat)> {
    if let Some(inner) = abs_arg(expr) {
        return Some((inner, Rat::zero()));
    }
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    for (candidate, offset) in [(first, second), (second, first)] {
        if let Some(inner) = abs_arg(candidate)
            && let Some(val) = const_rational(offset)
        {
            return Some((inner, val));
        }
    }
    None
}

fn solve_nested_abs(
    problem: &Expr,
    argument: &Expr,
    bound: &Rat,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((inner, offset)) = abs_offset(argument) else {
        return Ok(None);
    };
    let mut candidates = Vec::new();
    for radius in [
        bound.checked_sub(&offset).map_err(num_error)?,
        bound.neg_val().checked_sub(&offset).map_err(num_error)?,
    ] {
        if radius.is_negative() {
            continue;
        }
        if radius.is_zero() {
            match roots_of_expression(inner, var)? {
                PolyRoots::Roots(found) => {
                    candidates.extend(found.into_iter().map(|root| root.expr));
                }
                PolyRoots::ZeroPoly => {
                    return Err(Unsupported::OutOfScope("abs_interval_solution"));
                }
                PolyRoots::NonPoly => return Ok(None),
            }
        } else {
            candidates.extend(pair_roots(inner, &rat_expr(&radius), var)?);
        }
    }
    candidates.sort();
    candidates.dedup();
    Ok(Some(partition(problem, var, candidates)?))
}

/// Builds verified `|A| = B` or general single-`Abs` split branches.
pub(crate) fn split_items(problem: &Expr, var: &SymbolId) -> Option<Vec<CaseItem>> {
    let general = || super::abs_eq_general::general_split_items(problem, var);
    let (left, right) = equation_parts(problem)?;
    let (inner, other) = if let Some(inner) = abs_arg(left) {
        (inner, right)
    } else if let Some(inner) = abs_arg(right) {
        (inner, left)
    } else {
        return general();
    };
    if abs_arg(inner).is_some() || abs_arg(other).is_some() {
        return general();
    }
    let Ok(pos) = crate::canon::canon(other) else {
        return general();
    };
    if QuadSurd::try_from_expr(&pos)
        .ok()
        .flatten()
        .is_some_and(|value| value.sign_real().ok() == Some(core::cmp::Ordering::Less))
    {
        // A negative constant rules out both branches immediately.
        return None;
    }
    split_isolated_abs(inner, &pos, var).or_else(general)
}

fn split_isolated_abs(inner: &Expr, pos: &Expr, var: &SymbolId) -> Option<Vec<CaseItem>> {
    let neg = crate::canon::canon(&Expr::mul(vec![Expr::int(-1), pos.clone()])).ok()?;
    Some(vec![
        split_branch(inner, pos, var, RelOp::Ge)?,
        split_branch(inner, &neg, var, RelOp::Lt)?,
    ])
}

fn split_branch(inner: &Expr, target: &Expr, var: &SymbolId, sign: RelOp) -> Option<CaseItem> {
    let residual = difference(inner, target);
    let poly = alg_eq::expression_root_unipoly(&residual, var).ok()??;
    if poly.is_zero() || !(1..=2).contains(&poly.degree()?) {
        return None;
    }
    let problem = Expr::rel(RelOp::Eq, inner.clone(), target.clone());
    let opts = crate::ast::Opts::new().with_target_var(var.clone());
    let solved = super::solve(&problem, &opts).ok()?;
    if solved.confidence != Confidence::Proved
        || !matches!(
            &solved.answer,
            Answer::RootSet { .. } | Answer::NoSolution { .. }
        )
        || solved.steps.is_empty()
    {
        return None;
    }
    Some(CaseItem::Branch {
        guard: Some(Expr::rel(sign, inner.clone(), Expr::int(0))),
        subproof: Box::new(SubProof {
            role: SubProofRole::ReducedEquation,
            problem: solved.problem,
            method: solved.method,
            target_vars: vec![var.clone()],
            domain: solved.domain,
            steps: solved.steps,
            answer: solved.answer,
            confidence: solved.confidence,
        }),
    })
}

/// Wraps split items into the `AbsSplit` case-split payload.
pub(crate) fn split_detail(items: Vec<CaseItem>) -> StepDetail {
    StepDetail::CaseSplit {
        kind: CaseSplitKind::AbsSplit,
        connector: BranchConnector::Or,
        items,
    }
}

/// Solves an absolute-value equation over the reals.
///
/// Sums of two absolute values may yield an `Interval` answer; identical
/// same-expression pairs still return `"abs_interval_solution"`.
///
/// # Errors
///
/// Propagates numeric and canonicalization failures.
pub(crate) fn abs_solution(problem: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    if let Some(sol) = solve_single(problem, var)? {
        return Ok(sol);
    }
    if let Some(sol) = solve_sum(problem, var)? {
        return Ok(sol);
    }
    super::abs_eq_general::solve_general_single_abs(problem, var)?
        .ok_or(Unsupported::OutOfScope("mixed_transcendental_equation"))
}

pub(super) use super::abs_eq_general::abs_case_outcome;
