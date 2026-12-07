//! Absolute-value equation case splitting for the M2 engine.

use crate::ast::{
    Answer, BranchConnector, CaseItem, CaseSplitKind, Completeness, Confidence, Domain, Expr,
    FuncKind, MethodId, Obligation, RelOp, Root, RuleId, Step, StepDetail, SubProof, SubProofRole,
    SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg_eq::{self, difference, equation_parts};
use super::poly_extract::{self, num_error, rat_expr};
use super::transcendental_eq::{PolyRoots, TransSolution, roots_of_expression};

fn abs_arg(expr: &Expr) -> Option<&Expr> {
    match expr {
        Expr::Func(FuncKind::Abs, args) => args.first(),
        _ => None,
    }
}

fn const_rational(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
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

fn two_abs(expr: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let [first, second] = items.as_slice() else {
        return None;
    };
    Some((abs_arg(first)?, abs_arg(second)?))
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

fn cell_root(
    first: (&Rat, &Rat),
    second: (&Rat, &Rat),
    constant: &Rat,
    sample: &Rat,
) -> Result<Option<Rat>, Unsupported> {
    let sign = |(a, b): (&Rat, &Rat)| -> Result<Rat, Unsupported> {
        Ok(if linear_value(a, b, sample)?.is_positive() {
            Rat::one()
        } else {
            Rat::from_i64(-1)
        })
    };
    let s1 = sign(first)?;
    let s2 = sign(second)?;
    let slope = s1
        .checked_mul(first.0)
        .map_err(num_error)?
        .checked_add(&s2.checked_mul(second.0).map_err(num_error)?)
        .map_err(num_error)?;
    let intercept = s1
        .checked_mul(first.1)
        .map_err(num_error)?
        .checked_add(&s2.checked_mul(second.1).map_err(num_error)?)
        .map_err(num_error)?;
    if slope.is_zero() {
        return if &intercept == constant {
            Err(Unsupported::OutOfScope("abs_interval_solution"))
        } else {
            Ok(None)
        };
    }
    let numerator = constant.checked_sub(&intercept).map_err(num_error)?;
    Ok(Some(numerator.checked_div(&slope).map_err(num_error)?))
}

fn piecewise(
    problem: &Expr,
    first: &Expr,
    second: &Expr,
    constant: &Rat,
    var: &SymbolId,
) -> Result<Option<TransSolution>, Unsupported> {
    let Some((a1, b1)) = linear(first, var)? else {
        return Ok(None);
    };
    let Some((a2, b2)) = linear(second, var)? else {
        return Ok(None);
    };
    if a1.is_zero() || a2.is_zero() {
        return Ok(None);
    }
    let r1 = b1.neg_val().checked_div(&a1).map_err(num_error)?;
    let r2 = b2.neg_val().checked_div(&a2).map_err(num_error)?;
    let (low, high) = if r1 <= r2 { (r1, r2) } else { (r2, r1) };
    let one = Rat::one();
    let samples = if low == high {
        vec![
            low.checked_sub(&one).map_err(num_error)?,
            high.checked_add(&one).map_err(num_error)?,
        ]
    } else {
        let middle = low
            .checked_add(&high)
            .map_err(num_error)?
            .checked_div(&Rat::from_i64(2))
            .map_err(num_error)?;
        vec![
            low.checked_sub(&one).map_err(num_error)?,
            middle,
            high.checked_add(&one).map_err(num_error)?,
        ]
    };
    let mut candidates = Vec::new();
    for sample in samples {
        if let Some(root) = cell_root((&a1, &b1), (&a2, &b2), constant, &sample)?
            && alg_eq::residual_is_zero(problem, var, &rat_expr(&root))?
            && !candidates.contains(&rat_expr(&root))
        {
            candidates.push(rat_expr(&root));
        }
    }
    Ok(Some(partition(problem, var, candidates)?))
}

fn solve_sum(problem: &Expr, var: &SymbolId) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (first, second, constant) = if let Some((first, second)) = two_abs(left) {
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
    if constant.is_negative() {
        return Ok(Some(TransSolution::NoSolution));
    }
    piecewise(problem, first, second, &constant, var)
}

fn solve_single(problem: &Expr, var: &SymbolId) -> Result<Option<TransSolution>, Unsupported> {
    let Some((left, right)) = equation_parts(problem) else {
        return Ok(None);
    };
    let (argument, other) = if let Some(argument) = abs_arg(left) {
        (argument, right)
    } else if let Some(argument) = abs_arg(right) {
        (argument, left)
    } else {
        return Ok(None);
    };
    if let Some(second) = abs_arg(other) {
        return Ok(Some(solve_pair(problem, argument, second, var)?));
    }
    if let Some(constant) = const_rational(other) {
        if constant.is_negative() {
            return Ok(Some(TransSolution::NoSolution));
        }
        if constant.is_zero() {
            let roots = pair_roots(argument, &Expr::int(0), var)?;
            return Ok(Some(partition(problem, var, roots)?));
        }
    } else if QuadSurd::try_from_expr(other)
        .ok()
        .flatten()
        .is_some_and(|value| value.sign_real().ok() == Some(core::cmp::Ordering::Less))
    {
        return Ok(Some(TransSolution::NoSolution));
    }
    Ok(Some(solve_pair(problem, argument, other, var)?))
}

/// Builds verified `|A| = B` split branches `A = B` and `A = -B`.
pub(crate) fn split_items(problem: &Expr, var: &SymbolId) -> Option<Vec<CaseItem>> {
    let (left, right) = equation_parts(problem)?;
    let (inner, other) = if let Some(inner) = abs_arg(left) {
        (inner, right)
    } else {
        let inner = abs_arg(right)?;
        (inner, left)
    };
    if abs_arg(inner).is_some() || abs_arg(other).is_some() {
        return None;
    }
    let pos = crate::canon::canon(other).ok()?;
    if QuadSurd::try_from_expr(&pos)
        .ok()
        .flatten()
        .is_some_and(|value| value.sign_real().ok() == Some(core::cmp::Ordering::Less))
    {
        return None;
    }
    let neg = crate::canon::canon(&Expr::mul(vec![Expr::int(-1), pos.clone()])).ok()?;
    Some(vec![
        split_branch(inner, &pos, var)?,
        split_branch(inner, &neg, var)?,
    ])
}

fn split_branch(inner: &Expr, target: &Expr, var: &SymbolId) -> Option<CaseItem> {
    let residual = difference(inner, target);
    let poly = alg_eq::expression_unipoly(&residual, var).ok()??;
    if poly.is_zero() {
        return None;
    }
    let degree = poly.degree()?;
    if !(1..=2).contains(&degree) {
        return None;
    }
    let extraction = alg_eq::real_roots(&poly).ok()?;
    if extraction.unresolved_real {
        return None;
    }
    let roots: Vec<Root> = extraction
        .roots
        .into_iter()
        .map(|(expr, multiplicity)| Root { expr, multiplicity })
        .collect();
    if roots.is_empty() {
        return None;
    }
    let problem = Expr::rel(RelOp::Eq, inner.clone(), target.clone());
    let answer = Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    };
    let step = Step::conclusion(
        RuleId::new("abs_branch_root"),
        problem.clone(),
        problem.clone(),
        Obligation::RootIsolation {
            degree: u8::try_from(degree).ok()?,
        },
        Confidence::Proved,
        Vec::new(),
    );
    Some(CaseItem::Branch {
        guard: None,
        subproof: Box::new(SubProof {
            role: SubProofRole::ReducedEquation,
            problem,
            method: MethodId::AbsoluteEqSplit,
            target_vars: vec![var.clone()],
            domain: Domain::real(),
            steps: vec![step],
            answer,
            confidence: Confidence::Proved,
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
/// # Errors
///
/// Returns `"abs_interval_solution"` when a whole interval satisfies it.
pub(crate) fn abs_solution(problem: &Expr, var: &SymbolId) -> Result<TransSolution, Unsupported> {
    if let Some(solution) = solve_single(problem, var)? {
        return Ok(solution);
    }
    match solve_sum(problem, var)? {
        Some(solution) => Ok(solution),
        None => Err(Unsupported::OutOfScope("mixed_transcendental_equation")),
    }
}
