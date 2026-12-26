//! Independent verifier for Family D3 Part 3b: log-param quadratic `exists x`
//! and `set_in(b^Q, [L, R])` range quantifiers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::super::sturm::real_root_count;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_opt::v_rat_log;
use super::v43_param_ext_verify_quant_ext::v_rep_exact;
use super::v43_param_ext_verify_util::{
    v_as_i64, v_as_rat, v_certified_roots, v_diff_expr, v_func_args, v_mp_to_uni,
    v_rat_cell_samples, v_rel_holds,
};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_exists_log_quad(ctx, step)
        .or_else(|| verify_int_param_exp_range(ctx, step))
        .or_else(|| verify_forall_exp_rat_range(ctx, step))
}

fn verify_exists_log_quad(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, op, base_r, disc) = parse_exists_log_quad(ctx.original_problem)?;
    let uro = v_certified_roots(&disc)?;
    let mut extra = vec![QuadSurd::from_rat(&Rat::zero())];
    for ur in &uro {
        if !ur.b().is_zero() || !ur.a().is_integer() {
            return None;
        }
        let k = i32::try_from(ur.a().numer().to_i64()?).ok()?;
        let sy = QuadSurd::from_sqrt_rat(&base_r.checked_pow(k).ok()?).ok()?;
        extra.push(QuadSurd::from_rat(&Rat::zero()).checked_sub(&sy).ok()?);
        extra.push(sy);
    }
    let u_probes = v_rat_cell_samples(&uro)?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &[],
        &extra,
        |yv| v_check_log_ysq_at(&disc, &uro, &u_probes, &base_r, op, yv),
    ))
}

fn parse_exists_log_quad(problem: &Expr) -> Option<(SymbolId, RelOp, Rat, UniPoly)> {
    let [
        Expr::Symbol(x),
        Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r),
    ] = v_func_args(problem, "exists_rel", 2)?
    else {
        return None;
    };
    let diff = v_diff_expr(l, r);
    let (log_e, base_r, param) = v_find_log_ysq(&diff, x)?;
    let us = SymbolId::new("__vlu");
    let mp =
        MultiPoly::from_expr(&v_rep_exact(&diff, &log_e, &Expr::Symbol(us.clone()))).ok()??;
    if mp.degree_in(x) != 2 || mp.degree_in(&param) > 0 {
        return None;
    }
    let cs = mp.coeffs_in(x);
    let a = cs.get(&2)?.as_constant()?.clone();
    if !a.is_negative() {
        return None;
    }
    let b = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &us)?;
    let c = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &us)?;
    let disc = b
        .checked_mul(&b)
        .ok()?
        .checked_sub(
            &c.checked_scale(&a.checked_mul(&Rat::from_i64(4)).ok()?)
                .ok()?,
        )
        .ok()?;
    Some((param, *op, base_r, disc))
}

fn v_check_log_ysq_at(
    disc: &UniPoly,
    uro: &[QuadSurd],
    u_probes: &[QuadSurd],
    base_r: &Rat,
    op: RelOp,
    yv: &QuadSurd,
) -> Option<bool> {
    if yv.is_zero() {
        return Some(false);
    }
    let gt1 = *base_r > Rat::one();
    let y2 = yv.checked_mul(yv).ok()?;
    let mut idx = 0usize;
    for ur in uro {
        let k = i32::try_from(ur.a().numer().to_i64()?).ok()?;
        let th = QuadSurd::from_rat(&base_r.checked_pow(k).ok()?);
        let ord = compare_surds(&y2, &th)?;
        if ord == Ordering::Equal {
            return Some(v_rel_holds(op, disc.eval_surd(ur).ok()?.sign_real().ok()?));
        }
        if (gt1 && ord == Ordering::Greater) || (!gt1 && ord == Ordering::Less) {
            idx += 1;
        }
    }
    let up = if gt1 {
        &u_probes[idx]
    } else {
        &u_probes[uro.len() - idx]
    };
    Some(v_rel_holds(op, disc.eval_surd(up).ok()?.sign_real().ok()?))
}

fn v_find_log_ysq(e: &Expr, x: &SymbolId) -> Option<(Expr, Rat, SymbolId)> {
    match e {
        Expr::Func(FuncKind::Log, a) if a.len() == 2 => {
            let b = v_as_rat(&a[1])?;
            if !b.is_positive() || b.is_one() {
                return None;
            }
            if let Expr::Pow(base, exp) = &a[0]
                && v_as_i64(exp) == Some(2)
                && let Expr::Symbol(y) = base.as_ref()
                && y != x
            {
                return Some((e.clone(), b, y.clone()));
            }
            None
        }
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().find_map(|i| v_find_log_ysq(i, x)),
        Expr::Pow(a, b) => v_find_log_ysq(a, x).or_else(|| v_find_log_ysq(b, x)),
        _ => None,
    }
}

fn verify_int_param_exp_range(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, x, ee, u_hi) = parse_int_param_exp_range(ctx.original_problem)?;
    let mp = MultiPoly::from_expr(ee).ok()??;
    if mp.degree_in(&x) != 2 {
        return None;
    }
    let cs = mp.coeffs_in(&x);
    let c2 = cs.get(&2)?.as_constant()?.clone();
    if !c2.is_positive() {
        return None;
    }
    let c1 = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let c0 = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    let cond = c0
        .checked_sub(&UniPoly::constant(Rat::from_i64(u_hi)))
        .ok()?
        .checked_scale(&c2.checked_mul(&Rat::from_i64(4)).ok()?)
        .ok()?
        .checked_sub(&c1.checked_mul(&c1).ok()?)
        .ok()?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        true,
        core::slice::from_ref(&cond),
        &[],
        |pv| Some(cond.eval_surd(pv).ok()?.sign_real().ok()? != Ordering::Greater),
    ))
}

fn parse_int_param_exp_range(problem: &Expr) -> Option<(SymbolId, SymbolId, &Expr, i64)> {
    let Expr::System(items) = problem else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let [Expr::Symbol(param), sz] = v_func_args(&items[0], "set_in", 2)? else {
        return None;
    };
    v_func_args(sz, "set_Z", 1)?;
    let [xb, body] = v_func_args(&items[1], "exists_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sr] = v_func_args(xb, "set_in", 2)? else {
        return None;
    };
    v_func_args(sr, "set_R", 1)?;
    let [Expr::Pow(be, ee), ive] = v_func_args(body, "set_in", 2)? else {
        return None;
    };
    let [loe, hie] = v_func_args(ive, "interval_cc", 2)? else {
        return None;
    };
    let (br, lr, hr) = (v_as_rat(be)?, v_as_rat(loe)?, v_as_rat(hie)?);
    if !br.is_positive() || br.is_one() || lr > hr || !hr.is_positive() {
        return None;
    }
    let gt1 = br > Rat::one();
    let rb = if gt1 && br.is_integer() {
        br.numer().to_i64()?
    } else if !gt1 && br.numer().is_one() {
        br.denom().to_i64()?
    } else {
        return None;
    };
    let u_hi = if gt1 {
        v_rat_log(&hr, rb)?
    } else {
        -v_rat_log(&lr, rb)?
    };
    Some((param.clone(), x.clone(), ee.as_ref(), u_hi))
}

fn verify_forall_exp_rat_range(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (x, param, ee, ulo, uhi) = parse_forall_exp_rat_range(ctx.original_problem)?;
    let (num, den) = extract_multivar_rational(&ee).ok()??;
    if den.degree_in(&param) > 0 || num.degree_in(&x) > 2 || den.degree_in(&x) != 2 {
        return None;
    }
    let du = UniPoly::from_expr(&den.to_expr(), &x).ok()??;
    if !du.leading_coeff().is_some_and(Rat::is_positive) || real_root_count(&du).ok() != Some(0) {
        return None;
    }
    let plo = num
        .checked_sub(&den.checked_scale(&Rat::from_i64(ulo)).ok()?)
        .ok()?;
    let phi = den
        .checked_scale(&Rat::from_i64(uhi))
        .ok()?
        .checked_sub(&num)
        .ok()?;
    let (a1, b1, c1p) = v_quad_uni(&plo, &x, &param)?;
    let (a2, b2, c2p) = v_quad_uni(&phi, &x, &param)?;
    let d1 = v_quad_disc(&a1, &b1, &c1p)?;
    let d2 = v_quad_disc(&a2, &b2, &c2p)?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &[a1.clone(), a2.clone(), d1.clone(), d2.clone()],
        &[],
        |pv| {
            Some(v_quad_nonneg(&a1, &b1, &c1p, &d1, pv)? && v_quad_nonneg(&a2, &b2, &c2p, &d2, pv)?)
        },
    ))
}

fn parse_forall_exp_rat_range(problem: &Expr) -> Option<(SymbolId, SymbolId, Expr, i64, i64)> {
    let [Expr::Symbol(x), body] = v_func_args(problem, "forall_rel", 2)? else {
        return None;
    };
    let [ve, ive] = v_func_args(body, "set_in", 2)? else {
        return None;
    };
    let [loe, hie] = v_func_args(ive, "interval_cc", 2)? else {
        return None;
    };
    let (lr, hr) = (v_as_rat(loe)?, v_as_rat(hie)?);
    let (c1, base, ee, c0) = v_parse_affine_exp(ve, x)?;
    if !c1.is_positive() || base <= 1 {
        return None;
    }
    let (blo, bhi) = (
        lr.checked_sub(&c0).ok()?.checked_div(&c1).ok()?,
        hr.checked_sub(&c0).ok()?.checked_div(&c1).ok()?,
    );
    if !blo.is_positive() || blo > bhi {
        return None;
    }
    let (ulo, uhi) = (v_rat_log(&blo, base)?, v_rat_log(&bhi, base)?);
    let mut syms = ee.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    Some((x.clone(), syms.into_iter().next()?, ee, ulo, uhi))
}

fn v_quad_disc(a: &UniPoly, b: &UniPoly, c: &UniPoly) -> Option<UniPoly> {
    b.checked_mul(b)
        .ok()?
        .checked_sub(
            &a.checked_mul(c)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()
}

fn v_quad_nonneg(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    d: &UniPoly,
    pv: &QuadSurd,
) -> Option<bool> {
    let av = a.eval_surd(pv).ok()?;
    if av.is_zero() {
        return Some(
            b.eval_surd(pv).ok()?.is_zero()
                && c.eval_surd(pv).ok()?.sign_real().ok()? != Ordering::Less,
        );
    }
    Some(
        av.sign_real().ok()? == Ordering::Greater
            && d.eval_surd(pv).ok()?.sign_real().ok()? != Ordering::Greater,
    )
}

fn v_parse_affine_exp(e: &Expr, x: &SymbolId) -> Option<(Rat, i64, Expr, Rat)> {
    let ts = match e {
        Expr::Add(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    let (mut c0, mut et) = (Rat::zero(), None);
    for t in ts {
        if let Some(r) = v_as_rat(t) {
            c0 = c0.checked_add(&r).ok()?;
        } else if et.is_none() {
            et = Some(t);
        } else {
            return None;
        }
    }
    let (c1, pe) = match et? {
        p @ Expr::Pow(_, _) => (Rat::one(), p),
        Expr::Mul(fs) if fs.len() == 2 => {
            match (v_as_rat(&fs[0]), &fs[1], &fs[0], v_as_rat(&fs[1])) {
                (Some(r), p @ Expr::Pow(_, _), _, _) | (_, _, p @ Expr::Pow(_, _), Some(r)) => {
                    (r, p)
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    let Expr::Pow(b, ee) = pe else { return None };
    ee.free_symbols()
        .contains(x)
        .then(|| Some((c1, v_as_i64(b)?, ee.as_ref().clone(), c0)))
        .flatten()
}

fn v_quad_uni(mp: &MultiPoly, x: &SymbolId, p: &SymbolId) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let cs = mp.coeffs_in(x);
    Some((
        v_mp_to_uni(cs.get(&2).unwrap_or(&MultiPoly::zero()), p)?,
        v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), p)?,
        v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), p)?,
    ))
}
