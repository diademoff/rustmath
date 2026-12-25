//! Independent TCB verifier for variable-base logarithmic and exponential inequalities.
//!
//! Zero `canon::eval` imports; reconstructs the exact rationalized polynomial and
//! domain conditions directly from the original problem, verifies every required
//! domain guard is present in `ctx.active_domain`, and checks complete Sturm root
//! isolation and exact canonical interval agreement.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{
    Bound, Constraint, Endpoint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::{eval, exact_eval, sturm};

struct VarBaseModel {
    op: RelOp,
    equiv: UniPoly,
    pos_polys: Vec<UniPoly>,
    neq_polys: Vec<UniPoly>,
    req_pos_exprs: Vec<Expr>,
    req_neq_exprs: Vec<Expr>,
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
        if !has_nonzero_guard(ctx, neq) {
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

fn has_positive_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(expr) => eval::eval_diff_is_zero(expr, target),
        _ => false,
    })
}

fn has_nonzero_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::NonZero(expr) => {
            eval::eval_diff_is_zero(expr, target)
                || eval::eval_diff_is_zero(expr, &Expr::mul(vec![Expr::int(-1), target.clone()]))
        }
        _ => false,
    })
}

fn build_expected_intervals(model: &VarBaseModel) -> Option<Vec<Interval>> {
    let mut crit = roots_of(&model.equiv)?;
    if sturm::real_root_count(&model.equiv) != Ok(crit.len()) {
        return None;
    }
    for p in model.pos_polys.iter().chain(&model.neq_polys) {
        let rs = roots_of(p)?;
        if sturm::real_root_count(p) != Ok(rs.len()) {
            return None;
        }
        crit.extend(rs);
    }
    let critical = sorted_critical(crit)?;
    let samples = cell_samples(&critical)?;
    let in_domain = |pt: &QuadSurd| -> Option<bool> {
        for p in &model.pos_polys {
            if p.eval_surd(pt).ok()?.sign_real().ok()? != Ordering::Greater {
                return Some(false);
            }
        }
        for p in &model.neq_polys {
            if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
                return Some(false);
            }
        }
        Some(true)
    };
    let holds = |pt: &QuadSurd| -> Option<bool> {
        if !in_domain(pt)? {
            return Some(false);
        }
        let s = model.equiv.eval_surd(pt).ok()?.sign_real().ok()?;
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

pub(super) fn assemble_intervals(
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

pub(super) fn intervals_match(expected: &Interval, got: &Interval) -> bool {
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

fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

fn parse_model(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    parse_log_const(op, left, right, var)
        .or_else(|| parse_log_const(flip_op(op), right, left, var))
        .or_else(|| parse_log_log(op, left, right, var))
        .or_else(|| parse_recip_log(op, left, right, var))
        .or_else(|| parse_recip_log(flip_op(op), right, left, var))
        .or_else(|| parse_exp_exp(op, left, right, var))
}

fn log_pair(expr: &Expr) -> Option<(&Expr, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => Some((&args[0], &args[1])),
        _ => None,
    }
}

fn log_const_base(expr: &Expr) -> Option<(&Expr, Rat)> {
    match expr {
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => Some((&args[0], Rat::from_i64(10))),
        Expr::Func(FuncKind::Log, args) if args.len() == 2 && args[1].free_symbols().is_empty() => {
            let b = exact_eval::constant_rational(&args[1])?;
            (b.is_positive() && !b.is_one()).then_some((&args[0], b))
        }
        _ => None,
    }
}

fn poly_pow(base: &UniPoly, exp: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(base).ok()?;
    }
    Some(acc)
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
    let base = UniPoly::from_expr(base_e, var).ok()??;
    let arg = UniPoly::from_expr(arg_e, var).ok()??;
    if base.degree().unwrap_or(0) == 0 {
        return None;
    }
    let b_m1 = base.checked_sub(&UniPoly::one()).ok()?;
    let diff = if c >= 0 {
        arg.checked_sub(&poly_pow(&base, c as u32)?).ok()?
    } else {
        arg.checked_mul(&poly_pow(&base, c.unsigned_abs())?)
            .ok()?
            .checked_sub(&UniPoly::one())
            .ok()?
    };
    let equiv = b_m1.checked_mul(&diff).ok()?;
    Some(VarBaseModel {
        op,
        equiv,
        pos_polys: vec![base, arg],
        neq_polys: vec![b_m1.clone()],
        req_pos_exprs: vec![base_e.clone(), arg_e.clone()],
        req_neq_exprs: vec![b_m1.to_expr(var)],
    })
}

fn parse_log_log(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let ((arg_l, base_l), (arg_r, base_r)) = (log_pair(left)?, log_pair(right)?);
    if !base_l.free_symbols().contains(var) {
        return None;
    }
    let bl = UniPoly::from_expr(base_l, var).ok()??;
    let br = UniPoly::from_expr(base_r, var).ok()??;
    let al = UniPoly::from_expr(arg_l, var).ok()??;
    let ar = UniPoly::from_expr(arg_r, var).ok()??;
    if bl != br || bl.degree().unwrap_or(0) == 0 {
        return None;
    }
    let b_m1 = bl.checked_sub(&UniPoly::one()).ok()?;
    let equiv = b_m1.checked_mul(&al.checked_sub(&ar).ok()?).ok()?;
    Some(VarBaseModel {
        op,
        equiv,
        pos_polys: vec![bl, al, ar],
        neq_polys: vec![b_m1.clone()],
        req_pos_exprs: vec![base_l.clone(), arg_l.clone(), arg_r.clone()],
        req_neq_exprs: vec![b_m1.to_expr(var)],
    })
}

fn parse_exp_exp(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let (Expr::Pow(bl_e, pl_e), Expr::Pow(br_e, pr_e)) = (left, right) else {
        return None;
    };
    if !bl_e.free_symbols().contains(var)
        || (!pl_e.free_symbols().contains(var) && !pr_e.free_symbols().contains(var))
    {
        return None;
    }
    let bl = UniPoly::from_expr(bl_e, var).ok()??;
    let br = UniPoly::from_expr(br_e, var).ok()??;
    let pl = UniPoly::from_expr(pl_e, var).ok()??;
    let pr = UniPoly::from_expr(pr_e, var).ok()??;
    if bl != br || bl.degree().unwrap_or(0) == 0 {
        return None;
    }
    let b_m1 = bl.checked_sub(&UniPoly::one()).ok()?;
    let equiv = b_m1.checked_mul(&pl.checked_sub(&pr).ok()?).ok()?;
    Some(VarBaseModel {
        op,
        equiv,
        pos_polys: vec![bl],
        neq_polys: Vec::new(),
        req_pos_exprs: vec![bl_e.as_ref().clone()],
        req_neq_exprs: Vec::new(),
    })
}

fn parse_recip_log(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<VarBaseModel> {
    let ((arg_l, a), (arg_r, base_r)) = (log_const_base(left)?, log_pair(right)?);
    if !base_r.free_symbols().contains(var) || !arg_r.free_symbols().is_empty() {
        return None;
    }
    let target = exact_eval::constant_rational(arg_r)?;
    let k = (-8..=8).find(|&k| a.checked_pow(k).ok().as_ref() == Some(&target))?;
    let b_l = UniPoly::from_expr(arg_l, var).ok()??;
    let b_r = UniPoly::from_expr(base_r, var).ok()??;
    if b_l != b_r || b_l.degree().unwrap_or(0) == 0 {
        return None;
    }
    let b_m1 = b_l.checked_sub(&UniPoly::one()).ok()?;
    let eff_op = if a < Rat::one() { flip_op(op) } else { op };
    let equiv = if k <= 0 {
        b_m1.clone()
    } else {
        let m = (k as f64).sqrt().round() as i32;
        if m * m != k {
            return None;
        }
        let f1 = b_l
            .checked_sub(&UniPoly::constant(a.checked_pow(m).ok()?))
            .ok()?;
        let f2 = b_l
            .checked_sub(&UniPoly::constant(a.checked_pow(-m).ok()?))
            .ok()?;
        b_m1.checked_mul(&f1).ok()?.checked_mul(&f2).ok()?
    };
    Some(VarBaseModel {
        op: eff_op,
        equiv,
        pos_polys: vec![b_l],
        neq_polys: vec![b_m1.clone()],
        req_pos_exprs: vec![base_r.clone()],
        req_neq_exprs: vec![b_m1.to_expr(var)],
    })
}
