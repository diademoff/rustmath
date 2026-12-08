//! Shared helpers for the independent M4 obligation checkers.

use core::cmp::Ordering;

use crate::ast::{
    Answer, Confidence, Domain, Expr, LimitDir, Obligation, RuleId, Step, SymbolId, VerifyFailure,
};
use crate::num::Rat;

use super::obligations::VerificationContext;
use super::{calc_verify, eval, trig_equiv};

/// Reads an exact rational constant from `expr`.
pub(crate) fn rat_value(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |total, item| {
            total.checked_mul(&rat_value(item)?).ok()
        }),
        Expr::Add(items) => items.iter().try_fold(Rat::zero(), |total, item| {
            total.checked_add(&rat_value(item)?).ok()
        }),
        _ => None,
    }
}

/// Reads an exact integer constant from `expr`.
pub(crate) fn int_value(expr: &Expr) -> Option<i64> {
    let value = rat_value(expr)?;
    if !value.is_integer() {
        return None;
    }
    value.numer().to_i64()
}

/// Exact sign of a constant expression, if it is algebraic.
pub(crate) fn sign_of(expr: &Expr) -> Option<Ordering> {
    if let Some(value) = rat_value(expr) {
        return Some(value.cmp(&Rat::zero()));
    }
    eval::constant_value(expr)?.sign_real().ok()
}

/// True when `expr` is provably zero.
pub(crate) fn is_zero(expr: &Expr) -> bool {
    trig_equiv::equivalent(expr, &Expr::int(0))
}

/// True when the two expressions are algebraically identical.
pub(crate) fn same(left: &Expr, right: &Expr) -> bool {
    trig_equiv::equivalent(left, right)
}

/// Checks one synthesized limit with the independent calculus verifier.
pub(crate) fn limit_confidence(
    problem: &Expr,
    body: Expr,
    var: &SymbolId,
    point: Expr,
    dir: LimitDir,
    claimed: &Expr,
) -> Option<Confidence> {
    let before = Expr::limit(body, Some(var.clone()), point, dir);
    let answer = Answer::Expr(claimed.clone());
    let domain = Domain::real();
    let step = Step::conclusion(
        RuleId::new("m4-limit"),
        before,
        claimed.clone(),
        Obligation::LimitCheck,
        Confidence::Proved,
        Vec::new(),
    );
    let ctx = VerificationContext::new(
        problem,
        Some(var),
        std::slice::from_ref(var),
        &domain,
        Some(&answer),
    );
    calc_verify::check_limit(&ctx, &step).ok()
}

/// Exact limit of a rational expression at `+infinity`, when available.
pub(crate) fn rational_limit(body: &Expr, var: &SymbolId) -> Option<Expr> {
    let (num, den) = super::rational_eval::fraction(body)?;
    let top = super::rational_eval::univariate(&num, var)?;
    let bottom = super::rational_eval::univariate(&den, var)?;
    let (top_degree, bottom_degree) = (*top.keys().next_back()?, *bottom.keys().next_back()?);
    if top_degree < bottom_degree {
        return Some(Expr::int(0));
    }
    if top_degree > bottom_degree {
        return None;
    }
    let ratio = top
        .get(&top_degree)?
        .checked_div(bottom.get(&bottom_degree)?)
        .ok()?;
    Some(ratio.to_expr())
}

/// Maps a numeric-only result to the failure required by the caller's claim.
pub(crate) fn gate(
    result: Result<Confidence, VerifyFailure>,
    step: &Step,
) -> Result<Confidence, VerifyFailure> {
    match result {
        Ok(Confidence::Numeric) if step.confidence == Confidence::Proved => {
            Err(VerifyFailure::FalseProvedDowngrade)
        }
        other => other,
    }
}
