//! Independent checker for `Obligation::TrigIdentity`.
//!
//! Rejects unsatisfiable constant guards, proves every guard required by both
//! sides is covered by the active domain, then reduces the identity exactly.

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, FuncKind, MathConst, Step, VerifyFailure};

use super::calc_support::Ctx;
use super::domain_check;
use super::domain_check_imply::{covers_set, reject_unsatisfiable_const};
use super::trig_equiv_angles::doubled;
use super::{eval, trig_equiv, trig_equiv_radicals};

/// Proves a trigonometric/hyperbolic identity through its domain guards.
pub(crate) fn check_trig_identity(ctx: &Ctx<'_>, step: &Step) -> Result<Confidence, VerifyFailure> {
    let base_set = ctx.active_domain.base_set;
    reject_unsatisfiable_const(&step.before, base_set)?;
    let mut required = BTreeSet::new();
    domain_check::collect_required(&step.before, base_set, &mut required);
    domain_check::collect_required(&step.after, base_set, &mut required);
    covers_set(ctx.active_domain, &required)?;
    if equivalent_identity(&step.before, &step.after)
        || trig_equiv_radicals::equivalent_with_radicals(
            &step.before,
            &step.after,
            ctx.active_domain,
            base_set,
        )
    {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IdentityUnproved)
    }
}

fn equivalent_identity(a: &Expr, b: &Expr) -> bool {
    let left = expand_double_angles(&rewrite_cofunctions(a, 0), 0);
    let right = expand_double_angles(&rewrite_cofunctions(b, 0), 0);
    trig_equiv::equivalent(&left, &right)
}

fn rewrite_cofunctions(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(kind, args) if args.len() == 1 => {
            let arg = rewrite_cofunctions(&args[0], next);
            if let Some(u) = pi_half_minus(&arg)
                && let Some(co) = cofunction(*kind)
            {
                return Expr::func(co, vec![u]);
            }
            Expr::func(*kind, vec![arg])
        }
        Expr::Pow(base, exp) => Expr::pow(
            rewrite_cofunctions(base, next),
            rewrite_cofunctions(exp, next),
        ),
        Expr::Add(items) => Expr::add(items.iter().map(|i| rewrite_cofunctions(i, next)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| rewrite_cofunctions(i, next)).collect()),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|a| rewrite_cofunctions(a, next)).collect(),
        ),
        other => other.clone(),
    }
}

fn cofunction(kind: FuncKind) -> Option<FuncKind> {
    match kind {
        FuncKind::Sin => Some(FuncKind::Cos),
        FuncKind::Cos => Some(FuncKind::Sin),
        FuncKind::Tan => Some(FuncKind::Cot),
        FuncKind::Cot => Some(FuncKind::Tan),
        FuncKind::Sec => Some(FuncKind::Csc),
        FuncKind::Csc => Some(FuncKind::Sec),
        _ => None,
    }
}

/// Extracts `u` when `arg == pi/2 - u`.
fn pi_half_minus(arg: &Expr) -> Option<Expr> {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    let Expr::Add(items) = arg else {
        return None;
    };
    let index = items
        .iter()
        .position(|item| eval::eval_diff_is_zero(item, &half_pi))?;
    let mut rest = Vec::with_capacity(items.len().saturating_sub(1));
    for (idx, item) in items.iter().enumerate() {
        if idx != index {
            rest.push(Expr::mul(vec![Expr::int(-1), item.clone()]));
        }
    }
    match rest.len() {
        0 => None,
        1 => Some(rest.remove(0)),
        _ => Some(Expr::add(rest)),
    }
}

fn expand_double_angles(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(kind, args)
            if matches!(kind, FuncKind::Sin | FuncKind::Cos) && args.len() == 1 =>
        {
            let Some(half) = doubled(&args[0]) else {
                return Expr::func(
                    *kind,
                    args.iter()
                        .map(|arg| expand_double_angles(arg, next))
                        .collect(),
                );
            };
            let half = expand_double_angles(&half, next);
            let sine = Expr::func(FuncKind::Sin, vec![half.clone()]);
            let cosine = Expr::func(FuncKind::Cos, vec![half]);
            if *kind == FuncKind::Sin {
                Expr::mul(vec![Expr::int(2), sine, cosine])
            } else {
                Expr::add(vec![
                    Expr::pow(cosine, Expr::int(2)),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(sine, Expr::int(2))]),
                ])
            }
        }
        Expr::Pow(base, exponent) => Expr::pow(
            expand_double_angles(base, next),
            expand_double_angles(exponent, next),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| expand_double_angles(item, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| expand_double_angles(item, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| expand_double_angles(arg, next))
                .collect(),
        ),
        other => other.clone(),
    }
}
