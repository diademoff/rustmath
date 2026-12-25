//! Independent TCB verification for 2x2 linear-equation elimination into an inequality
//! system in a single parameter `a`.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Confidence, Expr, RelOp, Step, StepDetail, SubProofRole, SymbolId, VerifyFailure,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

use super::obligations::VerificationContext;

/// True when `problem` is a mixed system of 2 equations and >= 1 inequalities.
pub(crate) fn is_lin_elim_system(problem: &Expr) -> bool {
    let Expr::System(rows) = problem else {
        return false;
    };
    if rows.len() < 3 {
        return false;
    }
    let eqs = rows
        .iter()
        .filter(|r| matches!(r, Expr::Rel(RelOp::Eq, _, _)))
        .count();
    let ineqs = rows
        .iter()
        .filter(|r| {
            matches!(
                r,
                Expr::Rel(RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _, _)
            )
        })
        .count();
    eqs == 2 && ineqs >= 1 && eqs + ineqs == rows.len()
}

/// Independently verifies both steps of a linear-elimination-to-inequality proof.
pub(crate) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<VerifyFailure> {
    if verify_inner(ctx, step).is_some() {
        None
    } else {
        Some(VerifyFailure::IntervalSignMismatch)
    }
}

fn verify_inner(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let param = ctx.target_var?;
    let Expr::System(rows) = ctx.original_problem else {
        return None;
    };
    let (eqs, ineqs): (Vec<&Expr>, Vec<&Expr>) = rows
        .iter()
        .partition(|r| matches!(r, Expr::Rel(RelOp::Eq, _, _)));
    if eqs.len() != 2 || ineqs.is_empty() {
        return None;
    }
    let others: Vec<SymbolId> = rows
        .iter()
        .flat_map(Expr::free_symbols)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter(|s| s != param)
        .collect();
    let [x, y]: [SymbolId; 2] = others.try_into().ok()?;
    let (x_expr, y_expr) = solve_cramer(eqs[0], eqs[1], &x, &y, param)?;
    let expected_rows: Vec<Expr> = ineqs
        .iter()
        .map(|row| substitute_two(row, &x, &x_expr, &y, &y_expr))
        .collect();
    match step.rule.as_str() {
        "kernel_eliminate_variable" => {
            if step.before != *ctx.original_problem || step.detail.is_some() {
                return None;
            }
            rows_match(&step.after, &expected_rows)
        }
        "ineq_system_intersect" => {
            let Some(StepDetail::SubProof(proof)) = &step.detail else {
                return None;
            };
            if step.before != step.after
                || proof.role != SubProofRole::SystemEliminated
                || proof.confidence != Confidence::Proved
                || proof.problem != step.after
                || proof.target_vars != [param.clone()]
                || ctx.answer != Some(&proof.answer)
            {
                return None;
            }
            rows_match(&step.after, &expected_rows)
        }
        _ => None,
    }
}

fn rows_match(after: &Expr, expected: &[Expr]) -> Option<()> {
    let after_rows = system_or_single(after);
    if after_rows.len() != expected.len() {
        return None;
    }
    after_rows
        .iter()
        .zip(expected)
        .all(|(a, b)| ineq_equiv(a, b))
        .then_some(())
}

fn system_or_single(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::System(rows) => rows.iter().collect(),
        other => vec![other],
    }
}

fn ineq_equiv(a: &Expr, b: &Expr) -> bool {
    let (Expr::Rel(op1, l1, r1), Expr::Rel(op2, l2, r2)) = (a, b) else {
        return false;
    };
    let Ok(Some(p1)) = MultiPoly::from_expr(l1)
        .and_then(|lp| MultiPoly::from_expr(r1).map(|rp| lp.zip(rp)))
        .map(|o| o.and_then(|(l, r)| l.checked_sub(&r).ok()))
    else {
        return false;
    };
    let Ok(Some(p2)) = MultiPoly::from_expr(l2)
        .and_then(|lp| MultiPoly::from_expr(r2).map(|rp| lp.zip(rp)))
        .map(|o| o.and_then(|(l, r)| l.checked_sub(&r).ok()))
    else {
        return false;
    };
    if p1 == p2 && op1 == op2 {
        return true;
    }
    let flipped = match op2 {
        RelOp::Lt => RelOp::Gt,
        RelOp::Le => RelOp::Ge,
        RelOp::Gt => RelOp::Lt,
        RelOp::Ge => RelOp::Le,
        _ => return false,
    };
    if *op1 == flipped && p2.checked_neg().is_ok_and(|neg| p1 == neg) {
        return true;
    }
    // Positive rational scalar multiple check
    if *op1 == *op2
        && let (Some(c1), Some(c2)) = (lead_rat(&p1), lead_rat(&p2))
        && let Ok(k) = c1.checked_div(&c2)
        && k.is_positive()
        && p2.checked_scale(&k).is_ok_and(|sp| p1 == sp)
    {
        return true;
    }
    *op1 == flipped
        && lead_rat(&p1)
            .zip(lead_rat(&p2))
            .and_then(|(c1, c2)| c1.checked_div(&c2).ok())
            .is_some_and(|k| k.is_negative() && p2.checked_scale(&k).is_ok_and(|sp| p1 == sp))
}

fn lead_rat(p: &MultiPoly) -> Option<Rat> {
    p.terms().iter().next().map(|(_, c)| c.clone())
}

fn solve_cramer(
    eq1: &Expr,
    eq2: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(Expr, Expr)> {
    let (a1, b1, c1) = linear_row(eq1, x, y, param)?;
    let (a2, b2, c2) = linear_row(eq2, x, y, param)?;
    let det = a1
        .checked_mul(&b2)
        .ok()?
        .checked_sub(&a2.checked_mul(&b1).ok()?)
        .ok()?;
    if det.is_zero() {
        return None;
    }
    let inv = det.checked_recip().ok()?;
    let dx = c1
        .checked_scale(&b2)
        .ok()?
        .checked_sub(&c2.checked_scale(&b1).ok()?)
        .ok()?;
    let dy = c2
        .checked_scale(&a1)
        .ok()?
        .checked_sub(&c1.checked_scale(&a2).ok()?)
        .ok()?;
    Some((
        dx.checked_scale(&inv).ok()?.to_expr(),
        dy.checked_scale(&inv).ok()?.to_expr(),
    ))
}

fn linear_row(
    eq: &Expr,
    x: &SymbolId,
    y: &SymbolId,
    param: &SymbolId,
) -> Option<(Rat, Rat, MultiPoly)> {
    let Expr::Rel(RelOp::Eq, l, r) = eq else {
        return None;
    };
    let p = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    if p.degree_in(x) > 1 || p.degree_in(y) > 1 {
        return None;
    }
    let xt = p.coeffs_in(x);
    let a = xt
        .get(&1)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .as_constant()?
        .clone();
    let rem = xt.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let yt = rem.coeffs_in(y);
    let b = yt
        .get(&1)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .as_constant()?
        .clone();
    let c = yt
        .get(&0)
        .cloned()
        .unwrap_or_else(MultiPoly::zero)
        .checked_neg()
        .ok()?;
    if c.to_expr().free_symbols().iter().any(|s| s != param) {
        return None;
    }
    Some((a, b, c))
}

fn substitute_two(e: &Expr, x: &SymbolId, xv: &Expr, y: &SymbolId, yv: &Expr) -> Expr {
    match e {
        Expr::Symbol(s) if s == x => xv.clone(),
        Expr::Symbol(s) if s == y => yv.clone(),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| substitute_two(c, x, xv, y, yv)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| substitute_two(c, x, xv, y, yv)).collect()),
        Expr::Pow(b, p) => Expr::pow(
            substitute_two(b, x, xv, y, yv),
            substitute_two(p, x, xv, y, yv),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            substitute_two(l, x, xv, y, yv),
            substitute_two(r, x, xv, y, yv),
        ),
        other => other.clone(),
    }
}
