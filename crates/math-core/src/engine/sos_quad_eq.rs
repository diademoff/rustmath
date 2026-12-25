//! Positive/negative definite 2-variable quadratic equation solver via exact
//! completing the square (`gal_9_47_a/b`, `gal_9_48_a`).
//!
//! For `A*x^2 + B*x*y + C*y^2 + D*x + E*y + F = 0` with `4*A*C - B^2 > 0`,
//! the quadratic form is strictly definite with unique extremum `(x_0, y_0)`:
//! - `Q(x_0, y_0) = 0` yields the unique real solution `(x_0, y_0)`.
//! - `A * Q(x_0, y_0) > 0` proves `NoSolution` over `R`.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, Completeness, Confidence, Domain, Expr, MethodId, Obligation, Opts, RelOp,
    Report, RuleId, Solution, Step, StepDetail, SymbolId, Unsupported,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::verify;

use super::m2_sys_nonlinear_steps::tuple_lines;
use super::poly_extract::rat_expr;

/// Attempts to solve a definite 2-variable quadratic equation over `R`.
pub(crate) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if opts.allow_complex() || opts.target_var().is_some() || opts.system_vars().is_some() {
        return Ok(None);
    }
    let Expr::Rel(RelOp::Eq, l, r) = input else {
        return Ok(None);
    };
    let syms: Vec<SymbolId> = input.free_symbols().into_iter().collect();
    if syms.len() != 2 {
        return Ok(None);
    }
    let [x, y]: [SymbolId; 2] = syms.try_into().ok().unwrap_or_else(unreachable_pair);
    let Some((x0, y0, m_val, a_pos)) = analyze_definite_quad(l, r, &x, &y) else {
        return Ok(None);
    };
    Ok(build_sos_solution(input, x, y, x0, y0, m_val, a_pos))
}

fn build_sos_solution(
    input: &Expr,
    x: SymbolId,
    y: SymbolId,
    x0: Rat,
    y0: Rat,
    m_val: Rat,
    a_pos: bool,
) -> Option<(Solution, Report)> {
    let (answer, step) = if m_val.is_zero() {
        let mut t = BTreeMap::new();
        t.insert(x.clone(), rat_expr(&x0));
        t.insert(y.clone(), rat_expr(&y0));
        let tuples = vec![t];
        let st = Step::conclusion(
            RuleId::new("quad_complete_square_solve"),
            input.clone(),
            input.clone(),
            Obligation::NonlinearSystemProof,
            Confidence::Proved,
            Vec::new(),
        )
        .with_detail(StepDetail::Calculations(tuple_lines(&tuples)));
        let ans = Answer::SolutionTuples {
            vars: vec![x.clone(), y.clone()],
            tuples,
            completeness: Completeness::Complete,
        };
        (ans, st)
    } else if a_pos == m_val.is_positive() {
        let st = Step::conclusion(
            RuleId::new("quad_complete_square_no_real"),
            input.clone(),
            input.clone(),
            Obligation::NoSolutionProof,
            Confidence::Proved,
            Vec::new(),
        );
        (
            Answer::NoSolution {
                base_set: BaseSet::Real,
            },
            st,
        )
    } else {
        return None;
    };
    let solution = Solution {
        problem: input.clone(),
        method: MethodId::SystemNonlinear,
        target_vars: vec![x, y],
        steps: vec![step],
        answer,
        alternatives: Vec::new(),
        domain: Domain::real(),
        confidence: Confidence::Proved,
        alternative_eligible_count: 0,
    };
    let report = verify(&solution);
    report.passed().then_some((solution, report))
}

fn unreachable_pair() -> [SymbolId; 2] {
    [SymbolId::new("x"), SymbolId::new("y")]
}

/// Returns `(x0, y0, min_val, a_is_positive)` when `l - r = 0` is a strictly definite
/// bivariate quadratic (`4*A*C - B^2 > 0`).
pub(crate) fn analyze_definite_quad(
    l: &Expr,
    r: &Expr,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Rat, Rat, Rat, bool)> {
    let p = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    let (a, b, c, d, e) = extract_quad_coeffs(&p, x, y)?;
    if a.is_zero() || c.is_zero() {
        return None;
    }
    let det = Rat::from_i64(4)
        .checked_mul(&a)
        .ok()?
        .checked_mul(&c)
        .ok()?
        .checked_sub(&b.checked_mul(&b).ok()?)
        .ok()?;
    if !det.is_positive() {
        return None;
    }
    let two = Rat::from_i64(2);
    let x0 = b
        .checked_mul(&e)
        .ok()?
        .checked_sub(&two.checked_mul(&c).ok()?.checked_mul(&d).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let y0 = b
        .checked_mul(&d)
        .ok()?
        .checked_sub(&two.checked_mul(&a).ok()?.checked_mul(&e).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let val = p
        .eval(&BTreeMap::from([
            (x.clone(), x0.clone()),
            (y.clone(), y0.clone()),
        ]))
        .ok()?;
    Some((x0, y0, val, a.is_positive()))
}

fn extract_quad_coeffs(
    p: &MultiPoly,
    x: &SymbolId,
    y: &SymbolId,
) -> Option<(Rat, Rat, Rat, Rat, Rat)> {
    let (mut a, mut b, mut c, mut d, mut e) = (
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
        Rat::zero(),
    );
    for (mono, coeff) in p.terms() {
        let dx = mono.get(x).copied().unwrap_or(0);
        let dy = mono.get(y).copied().unwrap_or(0);
        if dx + dy > 2 || mono.keys().any(|s| s != x && s != y) {
            return None;
        }
        match (dx, dy) {
            (2, 0) => a = a.checked_add(coeff).ok()?,
            (1, 1) => b = b.checked_add(coeff).ok()?,
            (0, 2) => c = c.checked_add(coeff).ok()?,
            (1, 0) => d = d.checked_add(coeff).ok()?,
            (0, 1) => e = e.checked_add(coeff).ok()?,
            (0, 0) => {}
            _ => return None,
        }
    }
    Some((a, b, c, d, e))
}
