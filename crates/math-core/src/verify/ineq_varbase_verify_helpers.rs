//! Shared guard, interval-assembly, and rational-function helpers for
//! `ineq_varbase_verify`.

#![forbid(unsafe_code)]

use crate::ast::{Bound, Constraint, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{eval, exact_eval, rational_eval};

pub(super) fn has_positive_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(expr) => {
            eval::eval_diff_is_zero(expr, target)
                || super::super::exp_subst_common::opaque_diff_is_zero(expr, target)
                || expr == target
        }
        _ => false,
    })
}

pub(super) fn has_nonzero_guard(
    ctx: &VerificationContext<'_>,
    target: &Expr,
    var: &SymbolId,
) -> bool {
    let neg_t = Expr::mul(vec![Expr::int(-1), target.clone()]);
    let target_poly = UniPoly::from_expr(target, var).ok().flatten();
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::NonZero(expr) => {
            eval::eval_diff_is_zero(expr, target)
                || eval::eval_diff_is_zero(expr, &neg_t)
                || super::super::exp_subst_common::opaque_diff_is_zero(expr, target)
                || super::super::exp_subst_common::opaque_diff_is_zero(expr, &neg_t)
                || expr == target
                || target_poly.as_ref().is_some_and(|tp| {
                    UniPoly::from_expr(expr, var)
                        .ok()
                        .flatten()
                        .is_some_and(|ep| polys_proportional(&ep, tp))
                })
        }
        _ => false,
    })
}

fn polys_proportional(a: &UniPoly, b: &UniPoly) -> bool {
    let (Some(da), Some(db)) = (a.degree(), b.degree()) else {
        return false;
    };
    if da != db {
        return false;
    }
    let (Some(la), Some(lb)) = (a.leading_coeff(), b.leading_coeff()) else {
        return false;
    };
    let Ok(ratio) = la.checked_div(lb) else {
        return false;
    };
    !ratio.is_zero()
        && (0..=da).all(|k| {
            b.coeff(k)
                .checked_mul(&ratio)
                .ok()
                .is_some_and(|v| v == a.coeff(k))
        })
}

pub(in super::super) fn assemble_intervals(
    critical: &[QuadSurd],
    cell_ok: &[bool],
    root_ok: &[bool],
) -> Option<Vec<Interval>> {
    let mut out = Vec::new();
    let mut open_start: Option<Bound> = None;
    for idx in 0..cell_ok.len() {
        if cell_ok[idx] && open_start.is_none() {
            open_start = Some(if idx == 0 {
                Bound::neg_inf()
            } else {
                let expr = critical[idx - 1].to_expr();
                if root_ok[idx - 1] {
                    Bound::closed(expr)
                } else {
                    Bound::open(expr)
                }
            });
        }
        if idx < critical.len() {
            let expr = critical[idx].to_expr();
            match (open_start.take(), cell_ok[idx + 1], root_ok[idx]) {
                (Some(start), true, true) => open_start = Some(start),
                (Some(start), true, false) => {
                    out.push(Interval::new(start, Bound::open(expr.clone())).ok()?);
                    open_start = Some(Bound::open(expr));
                }
                (Some(start), false, true) => {
                    out.push(Interval::new(start, Bound::closed(expr)).ok()?);
                }
                (Some(start), false, false) => {
                    out.push(Interval::new(start, Bound::open(expr)).ok()?);
                }
                (None, false, true) => {
                    out.push(Interval::new(Bound::closed(expr.clone()), Bound::closed(expr)).ok()?);
                }
                (None, true, true) => open_start = Some(Bound::closed(expr)),
                (None, true, false) => open_start = Some(Bound::open(expr)),
                (None, false, false) => {}
            }
        } else if let Some(start) = open_start.take() {
            out.push(Interval::new(start, Bound::pos_inf()).ok()?);
        }
    }
    Some(out)
}

pub(in super::super) fn intervals_match(expected: &Interval, got: &Interval) -> bool {
    bound_match(expected.lower(), got.lower()) && bound_match(expected.upper(), got.upper())
}

fn bound_match(expected: &Bound, got: &Bound) -> bool {
    if expected.is_inclusive() != got.is_inclusive() {
        return false;
    }
    match (expected.endpoint(), got.endpoint()) {
        (Endpoint::NegInf, Endpoint::NegInf) | (Endpoint::PosInf, Endpoint::PosInf) => true,
        (Endpoint::Finite(a), Endpoint::Finite(b)) => eval::eval_diff_is_zero(a, b),
        _ => false,
    }
}

pub(in super::super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

pub(in super::super) fn log_const_base(expr: &Expr) -> Option<(&Expr, Rat)> {
    match expr {
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Rat::from_i64(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 && args[1].free_symbols().is_empty() => {
            let b = exact_eval::constant_rational(&args[1])?;
            (b.is_positive() && !b.is_one()).then_some((&args[0], b))
        }
        _ => None,
    }
}

pub(in super::super) fn poly_pow(base: &UniPoly, exp: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base).ok()?;
    }
    Some(acc)
}

pub(in super::super) fn rat_parts(expr: &Expr, var: &SymbolId) -> Option<(UniPoly, UniPoly)> {
    rational_eval::univariate_fraction(expr, &Expr::int(0), var)
}

pub(super) fn try_even_pow_m1(arg_e: &Expr, var: &SymbolId) -> Option<Vec<UniPoly>> {
    let Expr::Pow(inner, exp) = arg_e else {
        return None;
    };
    let k = exact_eval::constant_rational(exp)
        .filter(|r| r.is_integer())
        .and_then(|r| r.numer().to_i64())?;
    if k != 2 && k != 4 {
        return None;
    }
    let (un, ud) = rat_parts(inner, var)?;
    if un.degree().unwrap_or(0) > 2 || ud.degree().unwrap_or(0) > 1 {
        return None;
    }
    Some(vec![un.checked_sub(&ud).ok()?, un.checked_add(&ud).ok()?])
}
