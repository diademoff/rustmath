//! Conic classification, exact invariants, completing the square and rotation.
#![allow(clippy::possible_missing_else, clippy::too_many_arguments)]
use super::classifier::{Classification, ProblemKind};
use super::conics_props::properties;
use super::kernels::KernelOutcome;
use super::m4_complex_steps::{algebra_step, assemble, calculations, distinct};
use super::m4_series_conic_steps::conclusion;
use crate::ast::{
    Answer, ConicKind, Expr, MethodId, Obligation, Opts, PhaseId, RelOp, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use std::collections::BTreeSet;

pub(super) const IRRATIONAL_ROTATION: &str = "conic_irrational_rotation";

#[derive(Clone)]
pub(super) struct Coeffs {
    pub(super) a: QuadSurd,
    pub(super) b: QuadSurd,
    pub(super) c: QuadSurd,
    pub(super) d: QuadSurd,
    pub(super) e: QuadSurd,
    pub(super) f: QuadSurd,
}

pub(super) fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

pub(super) fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

pub(super) fn rat(value: i64) -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(value))
}

pub(super) fn qadd(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    left.checked_add(right)
}

pub(super) fn qsub(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    left.checked_sub(right)
}

pub(super) fn qmul(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    left.checked_mul(right)
}

pub(super) fn qdiv(left: &QuadSurd, right: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    left.checked_div(right)
}

pub(super) fn qexpr(value: &QuadSurd) -> Expr {
    value.to_expr()
}

pub(super) fn square(var: &SymbolId) -> Expr {
    Expr::pow(Expr::Symbol(var.clone()), Expr::int(2))
}

pub(super) fn term(coeff: &QuadSurd, factors: Vec<Expr>) -> Option<Expr> {
    if coeff.is_zero() {
        return None;
    }
    if *coeff == one() && !factors.is_empty() {
        return Some(match factors.len() {
            1 => factors.into_iter().next().unwrap_or_else(|| Expr::int(0)),
            _ => Expr::mul(factors),
        });
    }
    let mut items = vec![qexpr(coeff)];
    items.extend(factors);
    Some(if items.len() == 1 {
        items.remove(0)
    } else {
        Expr::mul(items)
    })
}

pub(super) fn sum_terms(terms: Vec<Option<Expr>>) -> Expr {
    let mut items = terms.into_iter().flatten().collect::<Vec<_>>();
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}

fn residual(problem: &Expr) -> Option<Expr> {
    match problem {
        Expr::Rel(RelOp::Eq, left, right) => Some(Expr::add(vec![
            left.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
        ])),
        _ => None,
    }
}

pub(super) fn parse(problem: &Expr) -> Result<Option<(Coeffs, SymbolId, SymbolId)>, Unsupported> {
    let Some(residual) = residual(problem) else {
        return Ok(None);
    };
    let residual = crate::canon::canon_expand(&residual)?;
    let Some(poly) = MultiPoly::from_expr(&residual)? else {
        return Ok(None);
    };
    if poly.is_zero() {
        return Ok(None);
    }
    let mut vars = BTreeSet::new();
    for monomial in poly.terms().keys() {
        for var in monomial.keys() {
            vars.insert(var.clone());
        }
    }
    if vars.len() != 2 {
        return Ok(None);
    }
    let mut names = vars.into_iter();
    let x = names
        .next()
        .ok_or(Unsupported::OutOfScope("conic_not_quadratic"))?;
    let y = names
        .next()
        .ok_or(Unsupported::OutOfScope("conic_not_quadratic"))?;
    let mut values = [zero(), zero(), zero(), zero(), zero(), zero()];
    for (monomial, coefficient) in poly.terms() {
        if monomial.keys().any(|var| var != &x && var != &y) {
            return Ok(None);
        }
        let xp = *monomial.get(&x).unwrap_or(&0);
        let yp = *monomial.get(&y).unwrap_or(&0);
        let slot = match (xp, yp) {
            (2, 0) => 0,
            (1, 1) => 1,
            (0, 2) => 2,
            (1, 0) => 3,
            (0, 1) => 4,
            (0, 0) => 5,
            _ => return Ok(None),
        };
        values[slot] = qadd(&values[slot], &QuadSurd::from_rat(coefficient))?;
    }
    Ok(Some((
        Coeffs {
            a: values[0].clone(),
            b: values[1].clone(),
            c: values[2].clone(),
            d: values[3].clone(),
            e: values[4].clone(),
            f: values[5].clone(),
        },
        x,
        y,
    )))
}

pub(super) fn invariants(coeffs: &Coeffs) -> Result<(QuadSurd, QuadSurd), Unsupported> {
    let half_b = qdiv(&coeffs.b, &rat(2))?;
    let delta = qsub(&qmul(&coeffs.a, &coeffs.c)?, &qmul(&half_b, &half_b)?)?;
    let half_d = qdiv(&coeffs.d, &rat(2))?;
    let half_e = qdiv(&coeffs.e, &rat(2))?;
    let first = qmul(
        &coeffs.a,
        &qsub(&qmul(&coeffs.c, &coeffs.f)?, &qmul(&half_e, &half_e)?)?,
    )?;
    let second = qmul(
        &half_b,
        &qsub(&qmul(&half_b, &coeffs.f)?, &qmul(&half_e, &half_d)?)?,
    )?;
    let third = qmul(
        &half_d,
        &qsub(&qmul(&half_b, &half_e)?, &qmul(&coeffs.c, &half_d)?)?,
    )?;
    Ok((delta, qsub(&qadd(&first, &third)?, &second)?))
}

pub(super) fn kind_of(coeffs: &Coeffs) -> Result<ConicKind, Unsupported> {
    let (delta, big_delta) = invariants(coeffs)?;
    let delta_sign = delta.sign_real()?;
    let big_sign = big_delta.sign_real()?;
    if delta_sign == core::cmp::Ordering::Equal {
        if big_sign == core::cmp::Ordering::Equal {
            return parallel_kind(coeffs);
        }
        return Ok(ConicKind::Parabola);
    }
    if big_sign == core::cmp::Ordering::Equal {
        return Ok(if delta_sign == core::cmp::Ordering::Greater {
            ConicKind::DegeneratePoint
        } else {
            ConicKind::DegenerateLines
        });
    }
    if delta_sign == core::cmp::Ordering::Less {
        return Ok(ConicKind::Hyperbola);
    }
    let ratio = qdiv(&big_delta, &delta)?;
    let ratio_sign = ratio.sign_real()?;
    if ratio_sign == core::cmp::Ordering::Equal {
        return Ok(ConicKind::DegeneratePoint);
    }
    if ratio_sign == coeffs.a.sign_real()? {
        return Ok(ConicKind::DegenerateEmpty);
    }
    if coeffs.a == coeffs.c && coeffs.b.is_zero() {
        Ok(ConicKind::Circle)
    } else {
        Ok(ConicKind::Ellipse)
    }
}

/// Distinguishes parallel real lines from an empty set by the exact
/// discriminant of the surviving one-variable quadratic.
fn parallel_kind(coeffs: &Coeffs) -> Result<ConicKind, Unsupported> {
    let discriminant = if !coeffs.a.is_zero() {
        qsub(
            &qmul(&coeffs.d, &coeffs.d)?,
            &qmul(&rat(4), &qmul(&coeffs.a, &coeffs.f)?)?,
        )?
    } else if !coeffs.c.is_zero() {
        qsub(
            &qmul(&coeffs.e, &coeffs.e)?,
            &qmul(&rat(4), &qmul(&coeffs.c, &coeffs.f)?)?,
        )?
    } else if coeffs.d.is_zero() && coeffs.e.is_zero() {
        return Ok(ConicKind::DegenerateEmpty);
    } else {
        return Ok(ConicKind::DegenerateLines);
    };
    let sign = discriminant.sign_real()?;
    Ok(if sign == core::cmp::Ordering::Less {
        ConicKind::DegenerateEmpty
    } else {
        ConicKind::DegenerateLines
    })
}

fn solve_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    let Some(props) = properties(problem)? else {
        return Ok(None);
    };
    let parsed = parse(problem)?;
    let invariant_detail = match &parsed {
        Some((coeffs, _, _)) => {
            let (delta, big_delta) = invariants(coeffs)?;
            Some(calculations(vec![qexpr(&delta), qexpr(&big_delta)]))
        }
        None => None,
    };
    let mut steps = Vec::new();
    if let Some(detail) = invariant_detail.clone() {
        steps.push(conclusion(
            problem.clone(),
            Obligation::EqAddSub,
            Some(detail),
            "conic_classify_canonical",
        ));
    }
    if let Some((coeffs, x, y)) = &parsed
        && let Some(completed) = super::m4_series_conic_steps::completed_square_eq(coeffs, x, y)
        && distinct(&completed, problem)
        && super::m4_series_conic_steps::same_residual(problem, &completed)
    {
        steps.push(algebra_step(
            completed,
            calculations(vec![props.canonical_eq.clone()]),
            "conic_classify_canonical",
        ));
    } else if distinct(&props.canonical_eq, problem)
        && super::m4_series_conic_steps::same_residual(problem, &props.canonical_eq)
    {
        steps.push(algebra_step(
            props.canonical_eq.clone(),
            calculations(vec![props.canonical_eq.clone()]),
            "conic_classify_canonical",
        ));
    }
    let mut last = conclusion(
        props.canonical_eq.clone(),
        Obligation::ConicCheck,
        None,
        "conic_classify_canonical",
    );
    last.args = super::steps_m4_series::conic_shapes(problem);
    steps.push(last);
    Ok(assemble(steps, Some(Answer::Conic(props))))
}

/// Routes conic inputs selected by `--conic` or `--method conic_classify`.
pub(super) fn classify(input: &Expr, opts: &Opts) -> Option<Result<Classification, Unsupported>> {
    let mode = opts.analysis_mode() == Some(crate::ast::AnalysisMode::ConicSection);
    let forced = opts.method() == Some(MethodId::ConicClassify);
    if !mode && !forced {
        return None;
    }
    if opts.area_mode() {
        return Some(Err(Unsupported::OutOfScope("area_conic_conflict")));
    }
    if opts.deriv_order().is_some() {
        return Some(Err(Unsupported::OutOfScope("deriv_order_m4_conflict")));
    }
    match parse(input) {
        Ok(Some(_)) => Some(Ok(Classification {
            problem: input.clone(),
            kind: ProblemKind::M4Direct(MethodId::ConicClassify),
            target_vars: Vec::new(),
            target: None,
        })),
        Ok(None) if forced => Some(Err(Unsupported::OutOfScope("method_problem_mismatch"))),
        Ok(None) => None,
        Err(error) => Some(Err(error)),
    }
}

/// Ordered phases for the conic classifier.
pub(super) fn phases(method: MethodId) -> Option<&'static [PhaseId]> {
    (method == MethodId::ConicClassify).then_some(&[PhaseId::ConicCompleteSquare])
}

/// Dispatches the conic plan phase.
pub(super) fn phase(
    phase: PhaseId,
    method: MethodId,
    problem: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    match phase {
        PhaseId::ConicCompleteSquare if method == MethodId::ConicClassify => solve_kernel(problem),
        _ => Ok(None),
    }
}

/// Dispatches the conic YAML kernel by name.
pub(super) fn named_kernel(
    name: &str,
    problem: &Expr,
) -> Option<Result<Option<KernelOutcome>, Unsupported>> {
    (name == "conic_classify_canonical").then(|| solve_kernel(problem))
}
