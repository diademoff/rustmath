//! Independent verifier for Family D2 (core): compact-interval polynomial
//! optimization thresholds and D2 step/branch dispatch.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, ConditionalBranch, Confidence, Expr, Obligation, RelOp, Step, StepKind,
    SymbolId, VerifyFailure,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::super::param_verify::check_partition_ctx;
use super::v43_param_ext_verify_match::{expr_equiv_ext, verify_param_oracle};
use super::v43_param_ext_verify_opt_abs::{
    v_chebyshev_expected, v_verify_coercive_abs_quad, v_vieta_ext_expected,
};
use super::v43_param_ext_verify_opt_exp::v_verify_compact_exp;
pub(super) use super::v43_param_ext_verify_opt_exp::{v_rat_log, v_rewrite_exp_t};
use super::v43_param_ext_verify_opt_expr::{is_bare_opt_or_tuple, verify_bare_opt_expr};
use super::v43_param_ext_verify_util::{
    v_collect_syms, v_flip_op, v_func_args, v_mp_to_uni, v_rel_holds,
};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    if ctx.active_domain.base_set != BaseSet::Real {
        return None;
    }
    if matches!(step.obligation, Obligation::ParametricCaseSplit)
        && step.kind == StepKind::Conclusion
        && step.before == step.after
        && is_bare_opt_or_tuple(ctx.original_problem)
    {
        return Some(match check_partition_ctx(ctx) {
            Some(f) => Err(f),
            None => Ok(Confidence::Proved),
        });
    }
    if matches!(step.obligation, Obligation::ExprIdentity)
        && step.kind == StepKind::Transform
        && step.before == *ctx.original_problem
        && let Some(Answer::Expr(claimed)) = ctx.answer
        && step.after == *claimed
        && let Some(res) = verify_expr_opt(ctx, claimed)
    {
        return Some(res);
    }
    verify_opt_threshold_step(ctx, step)
}

pub(super) fn check_branch_answer(
    ctx: &VerificationContext<'_>,
    branch: &ConditionalBranch,
) -> Option<Option<VerifyFailure>> {
    let last = branch.steps.last()?;
    if last.rule.as_str() != "param_v43_sys_deriv_expr"
        || !matches!(last.obligation, Obligation::ExprIdentity)
    {
        return None;
    }
    let Some(Answer::Expr(claimed)) = ctx.answer else {
        return None;
    };
    if !is_bare_opt_or_tuple(ctx.original_problem) {
        return None;
    }
    verify_bare_opt_expr(ctx, claimed).map(Result::err)
}

fn verify_expr_opt(
    ctx: &VerificationContext<'_>,
    claimed: &Expr,
) -> Option<Result<Confidence, VerifyFailure>> {
    if is_bare_opt_or_tuple(ctx.original_problem) {
        return verify_bare_opt_expr(ctx, claimed);
    }
    if let Some(expected) = v_chebyshev_expected(ctx.original_problem)
        .or_else(|| v_vieta_ext_expected(ctx.original_problem))
    {
        return Some(if expr_equiv_ext(claimed, &expected) {
            Ok(Confidence::Proved)
        } else {
            Err(VerifyFailure::NonZeroResidual)
        });
    }
    None
}

fn verify_opt_threshold_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let Expr::Rel(op, l, r) = ctx.original_problem else {
        return None;
    };
    let (is_min, binder, body, eff_op, bound_e) = v_extract_opt_rel(*op, l, r)?;
    if let Some((var, lo, hi, param)) =
        v_parse_compact_binder(binder, body, bound_e, ctx.target_var)
    {
        let bound_u = UniPoly::from_expr(bound_e, &param).ok()??;
        if let Some(res) = v_verify_compact_poly(
            ctx, step, is_min, &var, &param, &lo, &hi, body, eff_op, &bound_u,
        ) {
            return Some(res);
        }
        if let Some(res) = v_verify_compact_exp(
            ctx, step, is_min, &var, &param, &lo, &hi, body, eff_op, &bound_u,
        ) {
            return Some(res);
        }
    }
    if let Some((var, param)) = v_parse_reals_binder(binder, body, bound_e, ctx.target_var) {
        let bound_u = UniPoly::from_expr(bound_e, &param).ok()??;
        return v_verify_coercive_abs_quad(ctx, step, is_min, &var, &param, body, eff_op, &bound_u);
    }
    None
}

fn v_extract_opt_rel<'a>(
    op: RelOp,
    l: &'a Expr,
    r: &'a Expr,
) -> Option<(bool, &'a Expr, &'a Expr, RelOp, &'a Expr)> {
    if let Some([b, f]) = v_func_args(l, "opt_min", 2) {
        return Some((true, b, f, op, r));
    }
    if let Some([b, f]) = v_func_args(l, "opt_max", 2) {
        return Some((false, b, f, op, r));
    }
    if let Some([b, f]) = v_func_args(r, "opt_min", 2) {
        return Some((true, b, f, v_flip_op(op), l));
    }
    if let Some([b, f]) = v_func_args(r, "opt_max", 2) {
        return Some((false, b, f, v_flip_op(op), l));
    }
    None
}

pub(super) fn v_parse_compact_binder(
    binder: &Expr,
    body: &Expr,
    extra: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, UniPoly, UniPoly, SymbolId)> {
    let [Expr::Symbol(var), set_e] = v_func_args(binder, "set_in", 2)? else {
        return None;
    };
    let [lo_e, hi_e] = v_func_args(set_e, "interval_cc", 2)? else {
        return None;
    };
    let mut syms = BTreeSet::new();
    v_collect_syms(body, &mut syms);
    v_collect_syms(extra, &mut syms);
    v_collect_syms(lo_e, &mut syms);
    v_collect_syms(hi_e, &mut syms);
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((
        var.clone(),
        UniPoly::from_expr(lo_e, &param).ok()??,
        UniPoly::from_expr(hi_e, &param).ok()??,
        param,
    ))
}

fn v_parse_reals_binder(
    binder: &Expr,
    body: &Expr,
    extra: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, SymbolId)> {
    let [Expr::Symbol(var), set_e] = v_func_args(binder, "set_in", 2)? else {
        return None;
    };
    v_func_args(set_e, "set_R", 1)?;
    let mut syms = BTreeSet::new();
    v_collect_syms(body, &mut syms);
    v_collect_syms(extra, &mut syms);
    syms.remove(var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((var.clone(), param))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn v_verify_compact_poly(
    ctx: &VerificationContext<'_>,
    step: &Step,
    is_min: bool,
    var: &SymbolId,
    param: &SymbolId,
    lo: &UniPoly,
    hi: &UniPoly,
    body: &Expr,
    op: RelOp,
    bound: &UniPoly,
) -> Option<Result<Confidence, VerifyFailure>> {
    let mp = MultiPoly::from_expr(body).ok()??;
    if mp.degree_in(var) > 2 {
        return None;
    }
    let cs = mp.coeffs_in(var);
    let c2 = v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), param)?;
    let c1 = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
    let c0 = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
    let crit_polys = v_compact_poly_crits(&c2, &c1, &c0, lo, hi, bound)?;
    Some(verify_param_oracle(
        ctx,
        step,
        param,
        false,
        &crit_polys,
        &[],
        |p| {
            let lv = lo.eval_surd(p).ok()?;
            let hv = hi.eval_surd(p).ok()?;
            if compare_surds(&lv, &hv)? == Ordering::Greater {
                return Some(false);
            }
            let val = v_quad_opt_val(&c2, &c1, &c0, p, &lv, &hv, is_min)?;
            let bv = bound.eval_surd(p).ok()?;
            Some(v_rel_holds(op, compare_surds(&val, &bv)?))
        },
    ))
}

fn v_compact_poly_crits(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    lo: &UniPoly,
    hi: &UniPoly,
    bound: &UniPoly,
) -> Option<Vec<UniPoly>> {
    let f_lo = v_eval_q(c2, c1, c0, lo)?;
    let f_hi = v_eval_q(c2, c1, c0, hi)?;
    let two = Rat::from_i64(2);
    let four = Rat::from_i64(4);
    Some(vec![
        c2.clone(),
        hi.checked_sub(lo).ok()?,
        c2.checked_mul(lo)
            .ok()?
            .checked_scale(&two)
            .ok()?
            .checked_add(c1)
            .ok()?,
        c2.checked_mul(hi)
            .ok()?
            .checked_scale(&two)
            .ok()?
            .checked_add(c1)
            .ok()?,
        f_lo.checked_sub(&f_hi).ok()?,
        f_lo.checked_sub(bound).ok()?,
        f_hi.checked_sub(bound).ok()?,
        c2.checked_mul(&c0.checked_sub(bound).ok()?)
            .ok()?
            .checked_scale(&four)
            .ok()?
            .checked_sub(&c1.checked_mul(c1).ok()?)
            .ok()?,
    ])
}

pub(super) fn v_eval_q(c2: &UniPoly, c1: &UniPoly, c0: &UniPoly, x: &UniPoly) -> Option<UniPoly> {
    c2.checked_mul(&x.checked_mul(x).ok()?)
        .ok()?
        .checked_add(&c1.checked_mul(x).ok()?)
        .ok()?
        .checked_add(c0)
        .ok()
}

fn v_quad_opt_val(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    p: &QuadSurd,
    lo: &QuadSurd,
    hi: &QuadSurd,
    is_min: bool,
) -> Option<QuadSurd> {
    let (a, b, c) = (
        c2.eval_surd(p).ok()?,
        c1.eval_surd(p).ok()?,
        c0.eval_surd(p).ok()?,
    );
    let ev = |x: &QuadSurd| -> Option<QuadSurd> {
        a.checked_mul(&x.checked_mul(x).ok()?)
            .ok()?
            .checked_add(&b.checked_mul(x).ok()?)
            .ok()?
            .checked_add(&c)
            .ok()
    };
    let mut cands = vec![ev(lo)?, ev(hi)?];
    if !a.is_zero() {
        let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
        let v = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&b)
            .ok()?
            .checked_div(&two_a)
            .ok()?;
        if compare_surds(&v, lo)? != Ordering::Less && compare_surds(&v, hi)? != Ordering::Greater {
            cands.push(ev(&v)?);
        }
    }
    v_pick_ext(&cands, is_min)
}

pub(super) fn v_pick_ext(vals: &[QuadSurd], is_min: bool) -> Option<QuadSurd> {
    let mut best = vals.first()?.clone();
    for v in vals.iter().skip(1) {
        let ord = compare_surds(v, &best)?;
        if (is_min && ord == Ordering::Less) || (!is_min && ord == Ordering::Greater) {
            best = v.clone();
        }
    }
    Some(best)
}
