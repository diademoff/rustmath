//! Exact Sturm-certified symbolic TCB verification for log-rationalized and
//! single-sqrt algebraic 1-variable relations.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::{eval, exact_eval, interval_roots};
use super::exact::{
    build_surd_intervals, cert_roots, exact_in_domain, match_surd_answer, poly_pow_tcb, rat_poly_of,
};
use super::rel_holds_ord;

type LogRatModel = (Vec<UniPoly>, Vec<(UniPoly, UniPoly)>, Vec<UniPoly>);

fn log_pair(expr: &Expr) -> Option<(&Expr, Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => Some((&a[0], a[1].clone())),
        Expr::Func(FuncKind::Ln, a) if a.len() == 1 => Some((&a[0], Expr::constant(MathConst::E))),
        Expr::Func(FuncKind::Log10, a) if a.len() == 1 => Some((&a[0], Expr::int(10))),
        _ => None,
    }
}

/// Exact Sturm-certified verification of rationalized `log_B(A) op c` and `log_B(A) op log_B(C)`.
pub(super) fn verify_log_rationalized(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<bool> {
    let (factors, pos_pairs, neq_polys) = extract_log_rat_model(left, right, var)?;
    let mut crits = Vec::new();
    for p in factors.iter().chain(neq_polys.iter()) {
        crits.extend(cert_roots(p)?);
    }
    for (n, d) in &pos_pairs {
        crits.extend(cert_roots(n)?);
        crits.extend(cert_roots(d)?);
    }
    let sorted = interval_roots::sorted_critical(crits)?;
    let expected = build_surd_intervals(&sorted, |pt| {
        eval_log_rat_point(&factors, &pos_pairs, &neq_polys, op, pt)
    })?;
    Some(match_surd_answer(ctx.answer?, op, var, &expected))
}

fn eval_log_rat_point(
    factors: &[UniPoly],
    pos_pairs: &[(UniPoly, UniPoly)],
    neq_polys: &[UniPoly],
    op: RelOp,
    pt: &QuadSurd,
) -> Option<bool> {
    for (n, d) in pos_pairs {
        let ns = n.eval_surd(pt).ok()?.sign_real().ok()?;
        let ds = d.eval_surd(pt).ok()?.sign_real().ok()?;
        if ns == Ordering::Equal || ds == Ordering::Equal || ns != ds {
            return Some(false);
        }
    }
    for p in neq_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
            return Some(false);
        }
    }
    let mut s = Ordering::Greater;
    for f in factors {
        match f.eval_surd(pt).ok()?.sign_real().ok()? {
            Ordering::Equal => {
                s = Ordering::Equal;
                break;
            }
            Ordering::Less => s = s.reverse(),
            Ordering::Greater => {}
        }
    }
    Some(rel_holds_ord(op, s))
}

fn extract_log_rat_model(left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogRatModel> {
    if let Some(model) = extract_two_log_model(left, right, var) {
        return Some(model);
    }
    extract_log_const_model(left, right, var)
}

fn extract_two_log_model(left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogRatModel> {
    let (al, bl) = log_pair(left)?;
    let (ar, br) = log_pair(right)?;
    if !eval::eval_diff_is_zero(&bl, &br) {
        return None;
    }
    let (bn, bd) = rat_poly_of(&bl, var)?;
    let (aln, ald) = rat_poly_of(al, var)?;
    let (arn, ard) = rat_poly_of(ar, var)?;
    let bm1 = bn.checked_sub(&bd).ok()?;
    let diff = aln
        .checked_mul(&ard)
        .ok()?
        .checked_sub(&arn.checked_mul(&ald).ok()?)
        .ok()?;
    Some((
        vec![bm1.clone(), bd.clone(), diff, ald.clone(), ard.clone()],
        vec![(bn, bd), (aln, ald), (arn, ard)],
        vec![bm1],
    ))
}

fn extract_log_const_model(left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogRatModel> {
    let (arg, base, c_rat, flipped) = if let Some((a, b)) = log_pair(left)
        && let Some(c) = exact_eval::constant_rational(right)
    {
        (a, b, c, false)
    } else if let Some((a, b)) = log_pair(right)
        && let Some(c) = exact_eval::constant_rational(left)
    {
        (a, b, c, true)
    } else {
        return None;
    };
    let (p_i, q_i) = (c_rat.numer().to_i64()?, c_rat.denom().to_i64()?);
    if p_i.abs() > 4 || !(1..=3).contains(&q_i) {
        return None;
    }
    let (bn, bd) = rat_poly_of(&base, var)?;
    let (an, ad) = rat_poly_of(arg, var)?;
    let bm1 = bn.checked_sub(&bd).ok()?;
    let (aq_n, aq_d) = (
        poly_pow_tcb(&an, q_i as u32)?,
        poly_pow_tcb(&ad, q_i as u32)?,
    );
    let ap = p_i.unsigned_abs() as u32;
    let (bp_n, bp_d) = if p_i >= 0 {
        (poly_pow_tcb(&bn, ap)?, poly_pow_tcb(&bd, ap)?)
    } else {
        (poly_pow_tcb(&bd, ap)?, poly_pow_tcb(&bn, ap)?)
    };
    let mut diff = aq_n
        .checked_mul(&bp_d)
        .ok()?
        .checked_sub(&bp_n.checked_mul(&aq_d).ok()?)
        .ok()?;
    if flipped {
        diff = diff.checked_neg().ok()?;
    }
    Some((
        vec![bm1.clone(), bd.clone(), diff, aq_d, bp_d],
        vec![(bn, bd), (an, ad)],
        vec![bm1],
    ))
}

/// Exact Sturm-certified verification of single-sqrt `A + B*sqrt(R) op 0`.
pub(super) fn verify_exact_radical(
    ctx: &VerificationContext<'_>,
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<bool> {
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let (a_e, b_e, r_e) = extract_single_sqrt_linear(&diff, var)?;
    let (an, ad) = rat_poly_of(&a_e, var)?;
    let (bn, bd) = rat_poly_of(&b_e, var)?;
    let (rn, rd) = rat_poly_of(&r_e, var)?;
    let lhs_sq = an
        .checked_mul(&an)
        .ok()?
        .checked_mul(&bd)
        .ok()?
        .checked_mul(&bd)
        .ok()?
        .checked_mul(&rd)
        .ok()?;
    let rhs_sq = bn
        .checked_mul(&bn)
        .ok()?
        .checked_mul(&rn)
        .ok()?
        .checked_mul(&ad)
        .ok()?
        .checked_mul(&ad)
        .ok()?;
    let elim = lhs_sq.checked_sub(&rhs_sq).ok()?;
    let mut crits = cert_roots(&elim)?;
    for p in [&ad, &bd, &rn, &rd] {
        crits.extend(cert_roots(p)?);
    }
    let sorted = interval_roots::sorted_critical(crits)?;
    let expected = build_surd_intervals(&sorted, |pt| {
        if !exact_in_domain(ctx, var, pt) {
            return Some(false);
        }
        let val = exact_eval::eval_at_point(&diff, var, pt)?;
        Some(rel_holds_ord(op, val.sign_real().ok()?))
    })?;
    Some(match_surd_answer(ctx.answer?, op, var, &expected))
}

fn extract_single_sqrt_linear(expr: &Expr, var: &SymbolId) -> Option<(Expr, Expr, Expr)> {
    let mut rad: Option<Expr> = None;
    collect_unique_sqrt(expr, var, &mut rad)?;
    let r = rad?;
    let (mut a_terms, mut b_terms) = (Vec::new(), Vec::new());
    split_linear_sqrt(expr, &r, &mut a_terms, &mut b_terms)?;
    if b_terms.is_empty() {
        return None;
    }
    Some((sum_or_zero(a_terms), sum_or_zero(b_terms), r))
}

fn collect_unique_sqrt(expr: &Expr, var: &SymbolId, slot: &mut Option<Expr>) -> Option<()> {
    if let Expr::Func(FuncKind::Sqrt, a) = expr
        && a.len() == 1
        && a[0].free_symbols().contains(var)
    {
        if a[0].any_child(has_sqrt) {
            return None;
        }
        match slot {
            None => *slot = Some(a[0].clone()),
            Some(prev) if eval::eval_diff_is_zero(prev, &a[0]) => {}
            _ => return None,
        }
        return Some(());
    }
    if matches!(
        expr,
        Expr::Func(
            FuncKind::Log | FuncKind::Log10 | FuncKind::Ln | FuncKind::Abs | FuncKind::Root,
            _
        )
    ) {
        return None;
    }
    let mut ok = true;
    let _ = expr.any_child(|c| {
        if collect_unique_sqrt(c, var, slot).is_none() {
            ok = false;
        }
        false
    });
    ok.then_some(())
}

fn has_sqrt(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt, _)) || expr.any_child(has_sqrt)
}

fn split_linear_sqrt(
    expr: &Expr,
    rad: &Expr,
    a_out: &mut Vec<Expr>,
    b_out: &mut Vec<Expr>,
) -> Option<()> {
    match expr {
        Expr::Add(xs) => xs
            .iter()
            .try_for_each(|x| split_linear_sqrt(x, rad, a_out, b_out)),
        _ if !has_sqrt(expr) => {
            a_out.push(expr.clone());
            Some(())
        }
        Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && eval::eval_diff_is_zero(&a[0], rad) => {
            b_out.push(Expr::int(1));
            Some(())
        }
        Expr::Mul(xs) => split_linear_sqrt_mul(xs, rad, b_out),
        _ => None,
    }
}

fn split_linear_sqrt_mul(xs: &[Expr], rad: &Expr, b_out: &mut Vec<Expr>) -> Option<()> {
    let (mut saw, mut rest) = (false, Vec::new());
    for x in xs {
        if !saw
            && let Expr::Func(FuncKind::Sqrt, a) = x
            && a.len() == 1
            && eval::eval_diff_is_zero(&a[0], rad)
        {
            saw = true;
        } else if !has_sqrt(x) {
            rest.push(x.clone());
        } else {
            return None;
        }
    }
    if !saw {
        return None;
    }
    b_out.push(match rest.len() {
        0 => Expr::int(1),
        1 => rest.remove(0),
        _ => Expr::mul(rest),
    });
    Some(())
}

fn sum_or_zero(mut xs: Vec<Expr>) -> Expr {
    match xs.len() {
        0 => Expr::int(0),
        1 => xs.remove(0),
        _ => Expr::add(xs),
    }
}
