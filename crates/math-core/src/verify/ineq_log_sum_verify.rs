//! Independent TCB verification for reducible-base logarithmic sum, quotient,
//! product, and squared/abs single-log inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, Interval, RelOp, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::exp_subst_eval::{eval_const_exp_rat, rat_expr};
use super::ineq_exp_subst_parse::split_frac;
use super::ineq_log_sum_parse::{FactorSign, MAX_DEG, has_var_log, rat_factor, rat_log_sum};
use super::ineq_varbase_verify::{assemble_intervals, flip_op, intervals_match};
use super::ineq_verify::holds;
use super::interval_scan::{cell_samples, rel_parts, roots_of, sorted_critical};
use super::obligations::VerificationContext;
use super::sturm;

pub(super) struct LogSignModel {
    pub(super) op: RelOp,
    pub(super) equiv_factors: Vec<UniPoly>,
    pub(super) pos_polys: Vec<UniPoly>,
    pub(super) nonneg_polys: Vec<UniPoly>,
    pub(super) neq_polys: Vec<UniPoly>,
    pub(super) req_pos: Vec<Expr>,
    pub(super) req_nonneg: Vec<Expr>,
    pub(super) req_neq: Vec<Expr>,
}

impl LogSignModel {
    pub(super) fn holds_at(&self, pt: &QuadSurd) -> Option<bool> {
        model_holds_at(self, pt)
    }

    pub(super) fn certified_critical(&self) -> Option<Vec<QuadSurd>> {
        let mut crit = Vec::new();
        for p in self
            .equiv_factors
            .iter()
            .chain(&self.pos_polys)
            .chain(&self.nonneg_polys)
            .chain(&self.neq_polys)
        {
            collect_certified_roots(p, &mut crit)?;
        }
        sorted_critical(crit)
    }

    pub(super) fn combined_equiv(&self) -> Option<UniPoly> {
        let mut acc = UniPoly::from_coeffs(vec![Rat::one()]).ok()?;
        for f in &self.equiv_factors {
            acc = acc.checked_mul(f).ok()?;
            if acc.degree().unwrap_or(0) > MAX_DEG {
                return None;
            }
        }
        Some(acc)
    }
}

/// Independently verifies reducible-base log-sum/quotient/product inequalities.
pub(super) fn check_log_sum_ineq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    claimed: &[Interval],
) -> Option<Option<VerifyFailure>> {
    let (op, left, right) = rel_parts(ctx.original_problem)?;
    if op == RelOp::Eq || !has_var_log(ctx.original_problem, var) {
        return None;
    }
    let model = build_model(op, left, right, var)?;
    if !guards_present(ctx, &model) {
        return Some(Some(VerifyFailure::IntervalSignMismatch));
    }
    let expected = build_expected_intervals(&model)?;
    let matched = expected.len() == claimed.len()
        && expected
            .iter()
            .zip(claimed)
            .all(|(e, g)| intervals_match(e, g));
    Some((!matched).then_some(VerifyFailure::IntervalSignMismatch))
}

fn guards_present(ctx: &VerificationContext<'_>, model: &LogSignModel) -> bool {
    model.req_pos.iter().all(|p| has_positive_guard(ctx, p))
        && model.req_nonneg.iter().all(|p| has_nonneg_guard(ctx, p))
        && model.req_neq.iter().all(|p| has_nonzero_guard(ctx, p))
}

/// Independently verifies that a reducible-base log inequality has no real solutions.
pub(crate) fn check_log_sum_no_solution(problem: &Expr, var: &SymbolId) -> bool {
    let Some((op, left, right)) = rel_parts(problem) else {
        return false;
    };
    if op == RelOp::Eq || !has_var_log(problem, var) {
        return false;
    }
    build_model(op, left, right, var)
        .and_then(|m| build_expected_intervals(&m))
        .is_some_and(|ivs| ivs.is_empty())
}

fn has_positive_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    let inner_sqrt = match target {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(&args[0]),
        _ => None,
    };
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::Positive(e) => {
            super::exp_subst_common::opaque_diff_is_zero(e, target)
                || e == target
                || inner_sqrt.is_some_and(|inner| {
                    super::exp_subst_common::opaque_diff_is_zero(e, inner) || e == inner
                })
        }
        _ => false,
    })
}

fn has_nonneg_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::NonNegative(e) | Constraint::Positive(e) => {
            super::eval::eval_diff_is_zero(e, target)
                || super::exp_subst_common::opaque_diff_is_zero(e, target)
                || e == target
        }
        _ => false,
    })
}

fn has_nonzero_guard(ctx: &VerificationContext<'_>, target: &Expr) -> bool {
    ctx.active_domain.constraints.iter().any(|c| match c {
        Constraint::NonZero(e) => {
            super::exp_subst_common::opaque_diff_is_zero(e, target)
                || super::exp_subst_common::opaque_diff_is_zero(
                    e,
                    &Expr::mul(vec![Expr::int(-1), target.clone()]),
                )
                || e == target
        }
        _ => false,
    })
}

pub(super) fn build_model(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<LogSignModel> {
    if let Some(m) = try_sq_abs(op, left, right, var) {
        return Some(m);
    }
    if let Some(m) = try_sq_abs(flip_op(op), right, left, var) {
        return Some(m);
    }
    if let Some(m) = try_recip_diff(op, left, right, var) {
        return Some(m);
    }
    if let Some(m) = try_log_quot_const(op, left, right, var) {
        return Some(m);
    }
    if let Some(m) = try_log_quot_const(flip_op(op), right, left, var) {
        return Some(m);
    }
    if matches!(right, Expr::Int(v) if v.is_zero())
        && let Some(m) = try_prod_quot(op, left, var)
    {
        return Some(m);
    }
    if matches!(left, Expr::Int(v) if v.is_zero())
        && let Some(m) = try_prod_quot(flip_op(op), right, var)
    {
        return Some(m);
    }
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let sub = rat_log_sum(&diff, var)?;
    (sub.sign_poly.degree().unwrap_or(0) <= MAX_DEG).then_some(LogSignModel {
        op,
        equiv_factors: vec![sub.sign_poly],
        pos_polys: sub.pos_polys,
        nonneg_polys: sub.nonneg_polys,
        neq_polys: sub.neq_polys,
        req_pos: sub.req_pos,
        req_nonneg: sub.req_nonneg,
        req_neq: sub.req_neq,
    })
}

fn empty_model(op: RelOp) -> LogSignModel {
    LogSignModel {
        op,
        equiv_factors: Vec::new(),
        pos_polys: Vec::new(),
        nonneg_polys: Vec::new(),
        neq_polys: Vec::new(),
        req_pos: Vec::new(),
        req_nonneg: Vec::new(),
        req_neq: Vec::new(),
    }
}

fn push_unique_poly(vec: &mut Vec<UniPoly>, p: UniPoly) {
    if !vec.contains(&p) {
        vec.push(p);
    }
}

fn absorb(model: &mut LogSignModel, sub: FactorSign, is_den: bool) {
    if is_den {
        push_unique_poly(&mut model.neq_polys, sub.sign_poly.clone());
    }
    model.equiv_factors.push(sub.sign_poly);
    for p in sub.pos_polys {
        push_unique_poly(&mut model.pos_polys, p);
    }
    for p in sub.nonneg_polys {
        push_unique_poly(&mut model.nonneg_polys, p);
    }
    for p in sub.neq_polys {
        push_unique_poly(&mut model.neq_polys, p);
    }
    model.req_pos.extend(sub.req_pos);
    model.req_nonneg.extend(sub.req_nonneg);
    model.req_neq.extend(sub.req_neq);
}

fn try_log_quot_const(
    op: RelOp,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> Option<LogSignModel> {
    let c = eval_const_exp_rat(right, 0)?;
    if c.is_zero() {
        return None;
    }
    let (num, den) = split_frac(left)?;
    if !den.free_symbols().contains(var) {
        return None;
    }
    let sub_den = rat_log_sum(&den, var)?;
    let diff = Expr::add(vec![
        num,
        Expr::mul(vec![rat_expr(&c.neg_val()), den.clone()]),
    ]);
    let sub_num = rat_log_sum(&diff, var)?;
    let mut model = empty_model(op);
    absorb(&mut model, sub_num, false);
    absorb(&mut model, sub_den, true);
    model.req_neq.push(den);
    Some(model)
}

fn try_sq_abs(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogSignModel> {
    let rhs_r = eval_const_exp_rat(right, 0)?;
    if !rhs_r.is_positive() {
        return None;
    }
    let (inner, bound) = match left {
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => (args[0].clone(), rhs_r),
        Expr::Pow(b, e) if eval_const_exp_rat(e, 0).is_some_and(|k| k == Rat::from_i64(2)) => {
            let sq = QuadSurd::from_sqrt_rat(&rhs_r).ok()?;
            if !sq.b().is_zero() {
                return None;
            }
            (b.as_ref().clone(), sq.a().clone())
        }
        _ => return None,
    };
    let b_expr = rat_expr(&bound);
    let f1 = Expr::add(vec![
        inner.clone(),
        Expr::mul(vec![Expr::int(-1), b_expr.clone()]),
    ]);
    let f2 = Expr::add(vec![inner, b_expr]);
    let mut model = empty_model(op);
    for f in [&f1, &f2] {
        absorb(&mut model, rat_log_sum(f, var)?, false);
    }
    Some(model)
}

fn try_recip_diff(op: RelOp, left: &Expr, right: &Expr, var: &SymbolId) -> Option<LogSignModel> {
    let ((n1, d1), (n2, d2)) = (split_frac(left)?, split_frac(right)?);
    if !d1.free_symbols().contains(var) && !d2.free_symbols().contains(var) {
        return None;
    }
    let (c1, c2) = (eval_const_exp_rat(&n1, 0)?, eval_const_exp_rat(&n2, 0)?);
    let num_expr = Expr::add(vec![
        Expr::mul(vec![rat_expr(&c1), d2.clone()]),
        Expr::mul(vec![rat_expr(&c2.neg_val()), d1.clone()]),
    ]);
    let mut model = empty_model(op);
    for (e, is_den) in [(&num_expr, false), (&d1, true), (&d2, true)] {
        absorb(&mut model, rat_factor(e, var)?, is_den);
    }
    for d in [d1, d2] {
        if d.free_symbols().contains(var) {
            model.req_neq.push(d);
        }
    }
    Some(model)
}

fn try_prod_quot(op: RelOp, expr: &Expr, var: &SymbolId) -> Option<LogSignModel> {
    let mut factors = Vec::new();
    collect_mul(expr, false, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut model = empty_model(op);
    for (f, is_den) in factors {
        absorb(&mut model, rat_factor(&f, var)?, is_den);
        if is_den && f.free_symbols().contains(var) {
            model.req_neq.push(f);
        }
    }
    Some(model)
}

fn collect_mul(expr: &Expr, in_den: bool, out: &mut Vec<(Expr, bool)>) {
    match expr {
        Expr::Mul(xs) => xs.iter().for_each(|x| collect_mul(x, in_den, out)),
        Expr::Pow(b, e) if eval_const_exp_rat(e, 0).is_some_and(|r| r == Rat::from_i64(-1)) => {
            collect_mul(b, !in_den, out);
        }
        _ => out.push((expr.clone(), in_den)),
    }
}

/// Critical points for a reducible-base log inequality member inside an inequality system.
pub(super) fn system_member_critical(item: &Expr, var: &SymbolId) -> Option<Vec<QuadSurd>> {
    let (op, left, right) = rel_parts(item)?;
    if op == RelOp::Eq || !has_var_log(item, var) {
        return None;
    }
    build_model(op, left, right, var)?.certified_critical()
}

/// Exact truth value of a reducible-base log inequality member at `pt`.
pub(super) fn system_member_holds(item: &Expr, var: &SymbolId, pt: &QuadSurd) -> Option<bool> {
    let (op, left, right) = rel_parts(item)?;
    if op == RelOp::Eq || !has_var_log(item, var) {
        return None;
    }
    build_model(op, left, right, var)?.holds_at(pt)
}

fn collect_certified_roots(poly: &UniPoly, crit: &mut Vec<QuadSurd>) -> Option<()> {
    if poly.is_zero() {
        return Some(());
    }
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

fn model_holds_at(model: &LogSignModel, pt: &QuadSurd) -> Option<bool> {
    for p in &model.pos_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? != Ordering::Greater {
            return Some(false);
        }
    }
    for p in &model.nonneg_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Less {
            return Some(false);
        }
    }
    for p in &model.neq_polys {
        if p.eval_surd(pt).ok()?.sign_real().ok()? == Ordering::Equal {
            return Some(false);
        }
    }
    let s = product_sign(&model.equiv_factors, pt)?;
    Some(holds(model.op, s))
}

fn build_expected_intervals(model: &LogSignModel) -> Option<Vec<Interval>> {
    let critical = model.certified_critical()?;
    let samples = cell_samples(&critical)?;
    let cell_ok: Vec<bool> = samples
        .iter()
        .map(|pt| model.holds_at(pt))
        .collect::<Option<_>>()?;
    let pt_ok: Vec<bool> = critical
        .iter()
        .map(|pt| model.holds_at(pt))
        .collect::<Option<_>>()?;
    assemble_intervals(&critical, &cell_ok, &pt_ok)
}
