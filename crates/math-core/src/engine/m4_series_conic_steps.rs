//! Structured textbook steps for series tests, finite sums and conic sections.
//!
//! The series-test limit is a real verified sub-problem solved by the ordinary
//! limit planner, so every convergence certificate carries a checkable proof.

#![forbid(unsafe_code)]

use crate::ast::{
    CalcKind, CalcLine, Confidence, Expr, LimitDir, Obligation, Opts, SeriesConvergence,
    SeriesTestKind, StepDetail, StepKind, SubProof, SubProofRole, SymbolId,
};

use super::kernels::KernelStep;
use super::limits_helpers::{rat_expr, substitute};
use super::m4_complex_steps::calculations;

/// Exact `a(n+1) / a(n)` quotient for a series body.
pub(crate) fn shifted_ratio(body: &Expr, var: &SymbolId) -> Expr {
    let next = Expr::add(vec![Expr::Symbol(var.clone()), Expr::int(1)]);
    let shifted = substitute(body, var, &next);
    Expr::mul(vec![shifted, Expr::pow(body.clone(), Expr::int(-1))])
}

/// Limit expression identifying the chosen convergence test.
pub(crate) fn test_quotient(
    body: &Expr,
    var: &SymbolId,
    answer: &SeriesConvergence,
    comparison: Option<&Expr>,
) -> Option<Expr> {
    let candidate = match answer.test {
        SeriesTestKind::RootTest => super::series_conv::root_base(body, var)
            .or_else(|| super::series_conv::geometric_parts(body, var).map(|parts| parts.ratio))
            .unwrap_or_else(|| shifted_ratio(body, var)),
        SeriesTestKind::RatioTest | SeriesTestKind::Geometric => {
            super::series_conv::geometric_parts(body, var)
                .map(|parts| parts.ratio)
                .or_else(|| super::series::simplified_ratio(body, var))
                .unwrap_or_else(|| shifted_ratio(body, var))
        }
        SeriesTestKind::NthTermDivergence => body.clone(),
        SeriesTestKind::PSeries => {
            let power = super::series_conv::pseries_power(body, var)?;
            let scale = Expr::pow(Expr::Symbol(var.clone()), rat_expr(&power));
            Expr::mul(vec![body.clone(), scale])
        }
        SeriesTestKind::LimitComparison => Expr::mul(vec![
            body.clone(),
            Expr::pow(comparison?.clone(), Expr::int(-1)),
        ]),
        SeriesTestKind::AlternatingLeibniz => alternating_base(body, var)?,
        SeriesTestKind::DirectFinite | SeriesTestKind::Telescoping => return None,
    };
    Some(candidate)
}

/// Splits `(-1)^n * base` into the alternating factor and its base.
pub(crate) fn alternating_base(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut kept = Vec::new();
    let mut found = false;
    for item in items {
        let alt = match item {
            Expr::Pow(base, exponent) => {
                crate::canon::canon(base)
                    .ok()
                    .and_then(|v| super::series_conv::rat_value(&v))
                    == Some(crate::num::Rat::from_i64(-1))
                    && matches!(exponent.as_ref(), Expr::Symbol(name) if name == var)
            }
            _ => false,
        };
        if alt {
            found = true;
        } else {
            kept.push(item.clone());
        }
    }
    if !found {
        return None;
    }
    if kept.len() == 1 {
        return kept.pop();
    }
    Some(if kept.is_empty() {
        Expr::int(1)
    } else {
        Expr::mul(kept)
    })
}

/// Limit setup for a power-series radius, with a calculation fallback.
pub(crate) fn radius_detail(coeff: &Expr, var: &SymbolId) -> Option<StepDetail> {
    let quotient = crate::canon::canon(&shifted_ratio(coeff, var)).ok()?;
    limit_proof(quotient.clone(), var).or_else(|| Some(calculations(vec![quotient])))
}

/// Faulhaber closed form for a polynomial body with concrete bounds.
pub(crate) fn poly_formula(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<Expr> {
    let point = SymbolId::new("sum_upper");
    let formula = super::series::poly_closed(body, var, &point, lower)?;
    Some(substitute(&formula, &point, &Expr::int(upper)))
}

/// Explicit summand list as the last-resort exact closed form.
pub(crate) fn expanded_terms(body: &Expr, var: &SymbolId, lower: i64, upper: i64) -> Option<Expr> {
    if upper < lower {
        return None;
    }
    let mut terms = Vec::new();
    let mut index = lower;
    while index <= upper {
        terms.push(substitute(body, var, &Expr::int(index)));
        index = index.checked_add(1)?;
    }
    Some(Expr::add(terms))
}

/// Solves `lim_{var -> +infinity} body` and packages it as a series sub-proof.
pub(crate) fn limit_proof(body: Expr, var: &SymbolId) -> Option<StepDetail> {
    let problem = Expr::limit(body, Some(var.clone()), Expr::infinity(), LimitDir::Both);
    let solution = crate::engine::solve(&problem, &Opts::new()).ok()?;
    if solution.confidence != Confidence::Proved {
        return None;
    }
    // The limit planner may flatten powers before its first step; anchor the
    // compact proof on that exact starting form.
    let problem = solution
        .steps
        .first()
        .map(|step| step.before.clone())
        .unwrap_or(problem);
    Some(StepDetail::SubProof(Box::new(SubProof {
        role: SubProofRole::SeriesTestLimit,
        problem,
        method: solution.method,
        target_vars: vec![var.clone()],
        domain: solution.domain,
        steps: solution.steps,
        answer: solution.answer,
        confidence: solution.confidence,
    })))
}

/// Builds a conclusion step with an optional structured detail.
pub(crate) fn conclusion(
    after: Expr,
    obligation: Obligation,
    detail: Option<StepDetail>,
    rule: &'static str,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

/// Builds a two-step series derivation: test proof/detail, then final check.
pub(crate) fn two_step_series(
    node: &Expr,
    kind: crate::ast::SeriesCheckKind,
    detail: Option<StepDetail>,
    args: Vec<Expr>,
    rule: &'static str,
    answer: SeriesConvergence,
) -> Option<super::kernels::KernelOutcome> {
    let mut test_step = conclusion(node.clone(), Obligation::ExprIdentity, detail, rule);
    test_step.args = args.clone();
    let mut final_step = conclusion(node.clone(), Obligation::SeriesCheck { kind }, None, rule);
    final_step.args = args;
    super::m4_complex_steps::assemble(
        vec![test_step, final_step],
        Some(crate::ast::Answer::Series(answer)),
    )
}

/// Builds a finite-sum step certified by `SumStep`.
pub(crate) fn sum_step(after: Expr, rule: &'static str) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::SumStep,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

/// Builds a derivative calculation line for function analysis.
pub(crate) fn derivative_detail(function: &Expr, var: &SymbolId) -> Option<StepDetail> {
    let (first, _) = super::deriv_rules::differentiate(function, var).ok()?;
    Some(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::Deriv,
        lhs: None,
        var: Some(var.clone()),
        formula: Some(Expr::deriv(function.clone(), Some(var.clone()), 1)),
        chain: vec![first],
        confidence: Confidence::Proved,
    }]))
}

/// Completed-square form `A(x - h)^2 + C(y - k)^2 + F' = 0` for unrotated central conics.
pub(crate) fn completed_square_eq(
    coeffs: &super::conics::Coeffs,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<Expr> {
    if !coeffs.b.is_zero() || coeffs.a.is_zero() || coeffs.c.is_zero() {
        return None;
    }
    if coeffs.d.is_zero() && coeffs.e.is_zero() {
        return None;
    }
    let two = super::conics::rat(2);
    let h = super::conics::qdiv(&coeffs.d, &super::conics::qmul(&two, &coeffs.a).ok()?).ok()?;
    let k = super::conics::qdiv(&coeffs.e, &super::conics::qmul(&two, &coeffs.c).ok()?).ok()?;
    let ah2 = super::conics::qmul(&coeffs.a, &super::conics::qmul(&h, &h).ok()?).ok()?;
    let ck2 = super::conics::qmul(&coeffs.c, &super::conics::qmul(&k, &k).ok()?).ok()?;
    let rem = super::conics::qsub(&super::conics::qsub(&coeffs.f, &ah2).ok()?, &ck2).ok()?;
    let shifted = |var: &SymbolId, shift: &crate::canon::surd::QuadSurd| {
        if shift.is_zero() {
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(2))
        } else {
            Expr::pow(
                Expr::add(vec![Expr::Symbol(var.clone()), super::conics::qexpr(shift)]),
                Expr::int(2),
            )
        }
    };
    let lhs = super::conics::sum_terms(vec![
        super::conics::term(&coeffs.a, vec![shifted(x, &h)]),
        super::conics::term(&coeffs.c, vec![shifted(y, &k)]),
        super::conics::term(&rem, Vec::new()),
    ]);
    Some(Expr::rel(crate::ast::RelOp::Eq, lhs, Expr::int(0)))
}

/// True when completing the square only rewrites the same polynomial residual.
pub(crate) fn same_residual(left: &Expr, right: &Expr) -> bool {
    let residual = |equation: &Expr| {
        let Expr::Rel(crate::ast::RelOp::Eq, lhs, rhs) = equation else {
            return None;
        };
        let difference = Expr::add(vec![
            lhs.as_ref().clone(),
            Expr::mul(vec![Expr::int(-1), rhs.as_ref().clone()]),
        ]);
        crate::canon::canon_expand(&difference).ok()
    };
    match (residual(left), residual(right)) {
        (Some(a), Some(b)) => match (
            crate::poly::multivar::MultiPoly::from_expr(&a)
                .ok()
                .flatten(),
            crate::poly::multivar::MultiPoly::from_expr(&b)
                .ok()
                .flatten(),
        ) {
            (Some(first), Some(second)) => first == second,
            _ => false,
        },
        _ => false,
    }
}
