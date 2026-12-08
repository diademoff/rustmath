//! Independent Laplace transform certificate.
//!
//! Direct table proofs check the transform pair itself; inverse proofs apply the
//! same closed table to the claimed time-domain answer in reverse direction.

use crate::ast::{Answer, Confidence, Expr, FuncKind, Step, SymbolId, VerifyFailure};

use super::laplace_table::direct_table;
use super::obligations::VerificationContext;
use super::{eval, trig_equiv};

type Check = Result<Confidence, VerifyFailure>;

/// Entry point for `Obligation::LaplaceCheck`.
pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Check {
    let Some(Answer::Expr(answer)) = ctx.answer else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    let Some((body, source, target, direct)) = parts(ctx.original_problem) else {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    };
    let (time, transformed): (&Expr, &Expr) = if direct {
        (&body, answer)
    } else {
        (answer, &body)
    };
    let recovered = if direct {
        direct_table(time, &source, &target)
    } else {
        direct_table(time, &target, &source)
    }
    .ok_or(VerifyFailure::NonlinearTupleMismatch)?;
    if !trig_equiv::equivalent(&recovered, transformed) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    if !eval::equivalent(answer, &step.after) {
        return Err(VerifyFailure::NonlinearTupleMismatch);
    }
    Ok(Confidence::Proved)
}

fn parts(expr: &Expr) -> Option<(Expr, SymbolId, SymbolId, bool)> {
    let Expr::Func(kind, args) = expr else {
        return None;
    };
    let [body, source, target] = args.as_slice() else {
        return None;
    };
    let (Expr::Symbol(source), Expr::Symbol(target)) = (source, target) else {
        return None;
    };
    match kind {
        FuncKind::Laplace => Some((body.clone(), source.clone(), target.clone(), true)),
        FuncKind::InvLaplace => Some((body.clone(), source.clone(), target.clone(), false)),
        _ => None,
    }
}
