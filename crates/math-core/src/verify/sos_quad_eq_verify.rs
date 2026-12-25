//! Independent TCB verification for positive/negative definite 2-variable quadratic
//! equations solved by completing the square.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Expr, RelOp, Step, SymbolId};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::obligations::VerificationContext;

/// Independently verifies a unique-point or no-solution definite 2-variable quadratic proof.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> bool {
    verify_inner(ctx, step).is_some()
}

fn verify_inner(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    if ctx.active_domain.base_set != BaseSet::Real
        || step.before != *ctx.original_problem
        || step.after != *ctx.original_problem
    {
        return None;
    }
    let Expr::Rel(RelOp::Eq, l, r) = ctx.original_problem else {
        return None;
    };
    let [x, y]: &[SymbolId; 2] = ctx.target_vars.try_into().ok()?;
    let (x0, y0, m_val, a_pos) = analyze_definite(l, r, x, y)?;
    if m_val.is_zero() {
        let Some(Answer::SolutionTuples {
            vars,
            tuples,
            completeness: Completeness::Complete,
        }) = ctx.answer
        else {
            return None;
        };
        if vars != &[x.clone(), y.clone()] || tuples.len() != 1 {
            return None;
        }
        let xv = super::exact_eval::constant_rational(tuples[0].get(x)?)?;
        let yv = super::exact_eval::constant_rational(tuples[0].get(y)?)?;
        return (xv == x0 && yv == y0).then_some(());
    }
    if a_pos == m_val.is_positive() {
        return matches!(
            ctx.answer,
            Some(Answer::NoSolution {
                base_set: BaseSet::Real
            })
        )
        .then_some(());
    }
    None
}

fn analyze_definite(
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
