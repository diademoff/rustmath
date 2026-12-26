//! Independent verifier for Family D3 Part 2d: linear-in-parameter trig
//! polynomials and `|a|*b*sin(x) <= c2*a^2 + c0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::super::sturm::real_root_count_in;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant_trig_bnd::{v_rep_sc, v_unwrap_forall_x};
use super::v43_param_ext_verify_util::{
    v_certified_roots, v_diff_expr, v_func_args, v_mp_to_uni, v_rel_holds,
};

pub(super) fn verify_trig_lin(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_lin_param_trig(ctx, step).or_else(|| verify_forall_a_x_abs_sin(ctx, step))
}

fn verify_lin_param_trig(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (var, body) = v_unwrap_forall_x(ctx.original_problem)?;
    let Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r) = body else {
        return None;
    };
    let diff = v_diff_expr(l, r);
    let mut syms = diff.free_symbols();
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (ss, cs) = (SymbolId::new("__vls"), SymbolId::new("__vlc"));
    let sw = v_rep_sc(&diff, &var, &ss, &cs);
    if sw.free_symbols().contains(&var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&sw).ok()??;
    if mp.degree_in(&param) != 1 {
        return None;
    }
    let (lo, hi) = (Rat::from_i64(-1), Rat::one());
    for use_cos in [true, false] {
        let Some((pu, qu)) = v_reduce_trig_single(&mp, &ss, &cs, &param, use_cos) else {
            continue;
        };
        if !pu.eval_rat(&lo).ok()?.is_positive()
            || !pu.eval_rat(&hi).ok()?.is_positive()
            || real_root_count_in(&pu, &lo, &hi).ok()? != 0
        {
            continue;
        }
        let max_r = v_max_rat_unit(&qu, &pu, &lo, &hi)?;
        return Some(verify_param_oracle(
            ctx,
            step,
            &param,
            false,
            &[],
            core::slice::from_ref(&max_r),
            |pv| Some(v_rel_holds(*op, compare_surds(pv, &max_r)?)),
        ));
    }
    None
}

fn v_reduce_trig_single(
    mp: &MultiPoly,
    ss: &SymbolId,
    cs: &SymbolId,
    param: &SymbolId,
    use_cos: bool,
) -> Option<(UniPoly, UniPoly)> {
    let (keep, elim) = if use_cos { (cs, ss) } else { (ss, cs) };
    let one_mk2 = MultiPoly::one()
        .checked_sub(&MultiPoly::var(keep.clone()).checked_pow(2).ok()?)
        .ok()?;
    let mut red = MultiPoly::zero();
    for (mon, coeff) in mp.terms() {
        let de = mon.get(elim).copied().unwrap_or(0);
        if de % 2 != 0 {
            return None;
        }
        let mut bm = mon.clone();
        bm.remove(elim);
        let bp = MultiPoly::from_terms(BTreeMap::from([(bm, coeff.clone())])).ok()?;
        red = red
            .checked_add(&bp.checked_mul(&one_mk2.checked_pow(de / 2).ok()?).ok()?)
            .ok()?;
    }
    let rcs = red.coeffs_in(param);
    Some((
        v_mp_to_uni(rcs.get(&1)?, keep)?,
        v_mp_to_uni(rcs.get(&0).unwrap_or(&MultiPoly::zero()), keep)?
            .checked_neg()
            .ok()?,
    ))
}

fn v_max_rat_unit(qu: &UniPoly, pu: &UniPoly, lo: &Rat, hi: &Rat) -> Option<QuadSurd> {
    let nd = qu
        .derivative()
        .ok()?
        .checked_mul(pu)
        .ok()?
        .checked_sub(&qu.checked_mul(&pu.derivative().ok()?).ok()?)
        .ok()?;
    let (m1, p1) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut cands = vec![m1.clone(), p1.clone()];
    if real_root_count_in(&nd, lo, hi).ok()? > 0 {
        for r in v_certified_roots(&nd)? {
            if compare_surds(&r, &m1)? != Ordering::Less
                && compare_surds(&r, &p1)? != Ordering::Greater
            {
                cands.push(r);
            }
        }
    }
    let mut best: Option<QuadSurd> = None;
    for t in &cands {
        let v = qu
            .eval_surd(t)
            .ok()?
            .checked_div(&pu.eval_surd(t).ok()?)
            .ok()?;
        if best
            .as_ref()
            .is_none_or(|b| compare_surds(&v, b) == Some(Ordering::Greater))
        {
            best = Some(v);
        }
    }
    best
}

fn verify_forall_a_x_abs_sin(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (b_sym, op, lim) = parse_forall_a_x_abs_sin(ctx.original_problem)?;
    let neg_lim = QuadSurd::from_rat(&Rat::zero()).checked_sub(&lim).ok()?;
    Some(verify_param_oracle(
        ctx,
        step,
        &b_sym,
        false,
        &[],
        &[neg_lim, lim.clone()],
        |pv| {
            let ap = if pv.sign_real().ok()? == Ordering::Less {
                QuadSurd::from_rat(&Rat::zero()).checked_sub(pv).ok()?
            } else {
                pv.clone()
            };
            Some(v_rel_holds(op, compare_surds(&ap, &lim)?))
        },
    ))
}

fn parse_forall_a_x_abs_sin(problem: &Expr) -> Option<(SymbolId, RelOp, QuadSurd)> {
    let [ba, inner] = v_func_args(problem, "forall_rel", 2)? else {
        return None;
    };
    let [bx, rel] = v_func_args(inner, "forall_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(a), ra] = v_func_args(ba, "set_in", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), rx] = v_func_args(bx, "set_in", 2)? else {
        return None;
    };
    v_func_args(ra, "set_R", 1)?;
    v_func_args(rx, "set_R", 1)?;
    let Expr::Rel(op @ (RelOp::Le | RelOp::Lt), l, r) = rel else {
        return None;
    };
    let Expr::Mul(fs) = l.as_ref() else {
        return None;
    };
    if fs.len() != 3 {
        return None;
    }
    if !fs.iter().any(|f| matches!(f, Expr::Func(FuncKind::Abs, xs) if xs.as_slice() == [Expr::Symbol(a.clone())]))
        || !fs.iter().any(|f| matches!(f, Expr::Func(FuncKind::Sin, xs) if xs.as_slice() == [Expr::Symbol(x.clone())]))
    {
        return None;
    }
    let b_sym = fs.iter().find_map(|f| match f {
        Expr::Symbol(s) if s != a && s != x => Some(s.clone()),
        _ => None,
    })?;
    let ru = UniPoly::from_expr(r, a).ok()??;
    if ru.degree() != Some(2)
        || !ru.coeff(1).is_zero()
        || !ru.coeff(2).is_positive()
        || !ru.coeff(0).is_positive()
    {
        return None;
    }
    let lim = QuadSurd::from_sqrt_rat(
        &ru.coeff(2)
            .checked_mul(&ru.coeff(0))
            .ok()?
            .checked_mul(&Rat::from_i64(4))
            .ok()?,
    )
    .ok()?;
    Some((b_sym, *op, lim))
}
