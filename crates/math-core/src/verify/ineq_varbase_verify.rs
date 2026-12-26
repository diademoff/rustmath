//! Independent TCB verifier for variable-base logarithmic and exponential inequalities.
//!
//! Zero `canon::eval` imports; reconstructs the exact factored rationalized polynomials
//! and domain conditions directly from the original problem, verifies every required
//! domain guard is present in `ctx.active_domain`, and checks complete Sturm root
//! isolation on every factor plus exact canonical interval agreement.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exact_eval;
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::sturm;

#[path = "ineq_varbase_verify_helpers.rs"]
mod helpers;

pub(super) use helpers::{
    assemble_intervals, flip_op, intervals_match, log_const_base, poly_pow, rat_parts,
};
use helpers::{has_nonzero_guard, has_positive_guard, try_even_pow_m1};

pub(super) struct VarBaseModel {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_clauses: Vec<Vec<UniPoly>>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) req_pos_exprs: Vec<Expr>,
    pub(super) req_neq_exprs: Vec<Expr>,
}

/// Independently verifies a variable-base logarithmic or exponential inequality.
pub(super) fn check_varbase(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq {
        return None;
    }
    let model = parse_model(op, left, right, var)?;
    for pos in &model.req_pos_exprs {
        if !has_positive_guard(ctx, pos) {
            return Some(Some(VerifyFailure::IntervalSignMismatch));
        }
    }
    for neq in &model.req_neq_exprs {
        if !has_nonzero_guard(ctx, neq, var) {
            return Some(Some(VerifyFailure::IntervalSignMismatch));
        }
    }
    let expected = build_expected_intervals(&model)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(exp, got)| intervals_match(exp, got));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

/// Independently certifies an empty solution set for a variable-base log/exp inequality.
pub(crate) fn check_varbase_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq {
        return false;
    }
    parse_model(op, left, right, var)
        .and_then(|model| build_expected_intervals(&model))
        .is_some_and(|intervals| intervals.is_empty())
}

fn collect_certified_roots(poly: &UniPoly, crit: &mut Vec<QuadSurd>) -> Option<()> {
    let rs = roots_of(poly)?;
    if sturm::real_root_count(poly) != Ok(rs.len()) {
        return None;
    }
    crit.extend(rs);
    Some(())
}

fn product_sign(polys: &[UniPoly], pt: &QuadSurd) -> Option<Ordering> {
    let mut sign = Ordering::Greater;
    for p in polys {
        match p.eval_surd(pt).ok()?.sign_real().ok()? {
            Ordering::Equal => return Some(Ordering::Equal),
            Ordering::Less => sign = sign.reverse(),
            Ordering::Greater => {}
        }
    }
    Some(sign)
}

fn build_expected_intervals(model: &VarBaseModel) -> Option<Vec<Interval>> {
    let mut crit = Vec::new();
    for p in &model.equiv_factors {
        collect_certified_roots(p, &mut crit)?;
    }
    for clause in &model.pos_clauses {
        for p in clause {
            collect_certified_roots(p, &mut crit)?;
        }
    }
    for p in &model.neq_polys {
        collect_certified_roots(p, &mut crit)?;
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let holds = |pt: &QuadSurd| -> Option<bool> {
        for clause in &model.pos_clauses {
            if product_sign(clause, pt)? != Ordering::Greater {
                return Some(false);
            }
        }
        for p in &model.neq_polys {
            if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
                return Some(false);
            }
        }
        let s = product_sign(&model.equiv_factors, pt)?;
        Some(match model.op {
            RelOp::Lt => s == Ordering::Less,
            RelOp::Le => s != Ordering::Greater,
            RelOp::Gt => s == Ordering::Greater,
            RelOp::Ge => s != Ordering::Less,
            RelOp::Neq => s != Ordering::Equal,
            RelOp::Eq => s == Ordering::Equal,
        })
    };
    let mut cell_ok = Vec::with_capacity(samples.len());
    for s in &samples {
        cell_ok.push(holds(s)?);
    }
    let mut root_ok = Vec::with_capacity(critical.len());
    for r in &critical {
        root_ok.push(holds(r)?);
    }
    assemble_intervals(&critical, &cell_ok, &root_ok)
}

fn parse_model(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    parse_log_const(op, left, right, var)
        .or_else(|| parse_log_const(flip_op(op), right, left, var))
        .or_else(|| parse_log_log(op, left, right, var))
        .or_else(|| super::ineq_varbase_verify_ext::parse_extended(op, left, right, var))
}

pub(super) fn log_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn push_rat_pos(
    num: &UniPoly,
    den: &UniPoly,
    raw: &Expr,
    var: &SymbolId,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    req_pos: &mut Vec<Expr>,
    req_neq: &mut Vec<Expr>,
) {
    req_pos.push(raw.clone());
    if den.degree().unwrap_or(0) > 0 {
        pos_clauses.push(vec![num.clone(), den.clone()]);
        neq_polys.push(den.clone());
        req_neq.push(den.to_expr(var));
    } else if den.leading_coeff().is_some_and(|c| c.is_negative()) {
        pos_clauses.push(vec![num.clone(), den.clone()]);
    } else {
        pos_clauses.push(vec![num.clone()]);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn push_base_req(
    bn: &UniPoly,
    bd: &UniPoly,
    raw_base: &Expr,
    var: &SymbolId,
    pos_clauses: &mut Vec<Vec<UniPoly>>,
    neq_polys: &mut Vec<UniPoly>,
    req_pos: &mut Vec<Expr>,
    req_neq: &mut Vec<Expr>,
) -> Option<UniPoly> {
    push_rat_pos(
        bn,
        bd,
        raw_base,
        var,
        pos_clauses,
        neq_polys,
        req_pos,
        req_neq,
    );
    let b_m1 = bn.checked_sub(bd).ok()?;
    neq_polys.push(b_m1.clone());
    let neq_e = if bd.degree().unwrap_or(0) == 0 && bd.leading_coeff() == Some(&Rat::one()) {
        b_m1.to_expr(var)
    } else {
        Expr::add(vec![raw_base.clone(), Expr::int(-1)])
    };
    req_neq.push(neq_e);
    Some(b_m1)
}

fn log_const_factors(
    arg_e: &Expr,
    bn: &UniPoly,
    bd: &UniPoly,
    an: &UniPoly,
    ad: &UniPoly,
    c: i32,
    var: &SymbolId,
) -> Option<Vec<UniPoly>> {
    if c == 0 {
        if let Some(split) = try_even_pow_m1(arg_e, var) {
            return Some(split);
        }
        return Some(vec![an.checked_sub(ad).ok()?, ad.clone()]);
    }
    let cu = c.unsigned_abs();
    let (lhs_p, rhs_p, odd_f) = if c > 0 {
        (poly_pow(bd, cu)?, poly_pow(bn, cu)?, bd)
    } else {
        (poly_pow(bn, cu)?, poly_pow(bd, cu)?, bn)
    };
    let diff = an
        .checked_mul(&lhs_p)
        .ok()?
        .checked_sub(&ad.checked_mul(&rhs_p).ok()?)
        .ok()?;
    let mut out = vec![diff, ad.clone()];
    if cu % 2 == 1 {
        out.push(odd_f.clone());
    }
    Some(out)
}

fn parse_log_const(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let (arg_e, base_e) = log_pair(left)?;
    if !base_e.free_symbols().contains(var) || !right.free_symbols().is_empty() {
        return None;
    }
    let c_rat = exact_eval::constant_rational(right)?;
    if !c_rat.is_integer() {
        return None;
    }
    let c = i32::try_from(c_rat.numer().to_i64()?).ok()?;
    if c.abs() > 4 {
        return None;
    }
    let ((bn, bd), (an, ad)) = (rat_parts(base_e, var)?, rat_parts(arg_e, var)?);
    if bn.degree().unwrap_or(0) == 0 && bd.degree().unwrap_or(0) == 0 {
        return None;
    }
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let b_m1 = push_base_req(
        &bn,
        &bd,
        base_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    )?;
    push_rat_pos(
        &an,
        &ad,
        arg_e,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    );
    let mut factors = vec![b_m1, bd.clone()];
    factors.extend(log_const_factors(arg_e, &bn, &bd, &an, &ad, c, var)?);
    Some(VarBaseModel {
        op,
        equiv_factors: factors,
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}

type LogLogReq = (
    UniPoly,
    Vec<Vec<UniPoly>>,
    Vec<UniPoly>,
    Vec<Expr>,
    Vec<Expr>,
);

fn push_log_log_req(
    bn1: &UniPoly,
    bd1: &UniPoly,
    base_l: &Expr,
    al: (&UniPoly, &UniPoly, &Expr),
    ar: (&UniPoly, &UniPoly, &Expr),
    var: &SymbolId,
) -> Option<LogLogReq> {
    let (mut pos, mut neq, mut req_pos, mut req_neq) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let b_m1 = push_base_req(
        bn1,
        bd1,
        base_l,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    )?;
    push_rat_pos(
        al.0,
        al.1,
        al.2,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    );
    push_rat_pos(
        ar.0,
        ar.1,
        ar.2,
        var,
        &mut pos,
        &mut neq,
        &mut req_pos,
        &mut req_neq,
    );
    Some((b_m1, pos, neq, req_pos, req_neq))
}

fn parse_log_log(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let ((arg_l, base_l), (arg_r, base_r)) = (log_pair(left)?, log_pair(right)?);
    if !base_l.free_symbols().contains(var) {
        return None;
    }
    let ((bn1, bd1), (bn2, bd2), (al_n, al_d), (ar_n, ar_d)) = (
        rat_parts(base_l, var)?,
        rat_parts(base_r, var)?,
        rat_parts(arg_l, var)?,
        rat_parts(arg_r, var)?,
    );
    if bn1.checked_mul(&bd2).ok()? != bn2.checked_mul(&bd1).ok()?
        || (bn1.degree().unwrap_or(0) == 0 && bd1.degree().unwrap_or(0) == 0)
    {
        return None;
    }
    let (b_m1, pos, neq, req_pos, req_neq) = push_log_log_req(
        &bn1,
        &bd1,
        base_l,
        (&al_n, &al_d, arg_l),
        (&ar_n, &ar_d, arg_r),
        var,
    )?;
    let diff = al_n
        .checked_mul(&ar_d)
        .ok()?
        .checked_sub(&ar_n.checked_mul(&al_d).ok()?)
        .ok()?;
    Some(VarBaseModel {
        op,
        equiv_factors: vec![b_m1, bd1, diff, al_d, ar_d],
        pos_clauses: pos,
        neq_polys: neq,
        req_pos_exprs: req_pos,
        req_neq_exprs: req_neq,
    })
}
