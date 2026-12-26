//! Independent verifier for Family D3 Part 4a: exponential `nexists` and
//! homogeneous `exists_uniq` quantifiers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::obligations::VerificationContext;
use super::super::sturm::real_root_count;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_opt::v_rewrite_exp_t;
use super::v43_param_ext_verify_util::{v_as_i64, v_diff_expr, v_func_args, v_mp_to_uni};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_nexists_exp_pos(ctx, step)
        .or_else(|| verify_homog_exp_uniq(ctx, step))
        .or_else(|| super::v43_param_ext_verify_quant_exp_sym::check_step(ctx, step))
}

fn verify_nexists_exp_pos(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (x, param, diff) = parse_nexists_exp_pos(ctx.original_problem)?;
    let ts = SymbolId::new("__vetn");
    for base in [2_i64, 3, 5, 7] {
        let Some(rw) = v_rewrite_exp_t(&diff, &x, &ts, base, false) else {
            continue;
        };
        if rw.free_symbols().contains(&x) {
            continue;
        }
        let Ok(Some(mp)) = MultiPoly::from_expr(&rw) else {
            continue;
        };
        if mp.degree_in(&ts) != 2 {
            continue;
        }
        let cs = mp.coeffs_in(&ts);
        let au = v_mp_to_uni(cs.get(&2)?, &param)?;
        let bu = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
        let cu = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
        if au.leading_coeff().is_some_and(Rat::is_positive)
            && real_root_count(&au).ok() == Some(0)
            && bu.leading_coeff().is_some_and(Rat::is_positive)
            && real_root_count(&bu).ok() == Some(0)
        {
            return Some(verify_param_oracle(
                ctx,
                step,
                &param,
                false,
                core::slice::from_ref(&cu),
                &[],
                |pv| Some(cu.eval_surd(pv).ok()?.sign_real().ok()? != Ordering::Less),
            ));
        }
    }
    None
}

fn parse_nexists_exp_pos(problem: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let (ep, core) = if let Some([b, body]) = v_func_args(problem, "set_builder", 2)
        && let Some([Expr::Symbol(p), sr]) = v_func_args(b, "set_in", 2)
        && v_func_args(sr, "set_R", 1).is_some()
    {
        (Some(p.clone()), body)
    } else {
        (None, problem)
    };
    let [xb, Expr::Rel(RelOp::Eq, el, er)] = v_func_args(core, "nexists_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), sr] = v_func_args(xb, "set_in", 2)? else {
        return None;
    };
    v_func_args(sr, "set_R", 1)?;
    let diff = v_diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if ep.as_ref().is_some_and(|p| p != &param) {
        return None;
    }
    Some((x.clone(), param, diff))
}

fn verify_homog_exp_uniq(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [xb, Expr::Rel(RelOp::Eq, el, er)] =
        v_func_args(ctx.original_problem, "exists_uniq_rel", 2)?
    else {
        return None;
    };
    let [Expr::Symbol(x), sr] = v_func_args(xb, "set_in", 2)? else {
        return None;
    };
    v_func_args(sr, "set_R", 1)?;
    let diff = v_diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let ts = SymbolId::new("__vht");
    for (p, q) in [(2_i64, 3_i64), (2, 5), (3, 5), (3, 2)] {
        let Some(mp) = v_rewrite_homog(&diff, x, &ts, p, q) else {
            continue;
        };
        if mp.degree_in(&ts) != 2 {
            continue;
        }
        let cs = mp.coeffs_in(&ts);
        let a = v_mp_to_uni(cs.get(&2)?, &param)?;
        let b = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
        let c = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
        let disc = b
            .checked_mul(&b)
            .ok()?
            .checked_sub(
                &a.checked_mul(&c)
                    .ok()?
                    .checked_scale(&Rat::from_i64(4))
                    .ok()?,
            )
            .ok()?;
        let cps = vec![a.clone(), b.clone(), c.clone(), disc.clone()];
        return Some(verify_param_oracle(
            ctx,
            step,
            &param,
            false,
            &cps,
            &[],
            |pv| v_quad_uniq_pos_at(&a, &b, &c, &disc, pv),
        ));
    }
    None
}

fn v_quad_uniq_pos_at(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    disc: &UniPoly,
    pv: &QuadSurd,
) -> Option<bool> {
    let (av, bv, cv) = (
        a.eval_surd(pv).ok()?,
        b.eval_surd(pv).ok()?,
        c.eval_surd(pv).ok()?,
    );
    let z = QuadSurd::from_rat(&Rat::zero());
    if av.is_zero() {
        if bv.is_zero() {
            return Some(false);
        }
        return Some(
            z.checked_sub(&cv)
                .ok()?
                .checked_div(&bv)
                .ok()?
                .sign_real()
                .ok()?
                == Ordering::Greater,
        );
    }
    match disc.eval_surd(pv).ok()?.sign_real().ok()? {
        Ordering::Less => Some(false),
        Ordering::Equal => {
            let ta = av
                .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
                .ok()?;
            Some(
                z.checked_sub(&bv)
                    .ok()?
                    .checked_div(&ta)
                    .ok()?
                    .sign_real()
                    .ok()?
                    == Ordering::Greater,
            )
        }
        Ordering::Greater => {
            let prod = cv.checked_div(&av).ok()?;
            let sum = z.checked_sub(&bv).ok()?.checked_div(&av).ok()?;
            Some(
                prod.sign_real().ok()? == Ordering::Less
                    || (prod.is_zero() && sum.sign_real().ok()? == Ordering::Greater),
            )
        }
    }
}

fn v_rewrite_homog(expr: &Expr, x: &SymbolId, ts: &SymbolId, p: i64, q: i64) -> Option<MultiPoly> {
    let (p2, pq, q2) = (p * p, p * q, q * q);
    let terms = match expr {
        Expr::Add(xs) => xs.as_slice(),
        o => core::slice::from_ref(o),
    };
    let mut out = Vec::with_capacity(terms.len());
    for t in terms {
        let fs = match t {
            Expr::Mul(xs) => xs.as_slice(),
            o => core::slice::from_ref(o),
        };
        let (mut xb, mut rest) = (None, Vec::new());
        for f in fs {
            if let Expr::Pow(b, e) = f
                && e.as_ref() == &Expr::Symbol(x.clone())
                && let Some(bv) = v_as_i64(b)
                && (bv == p2 || bv == pq || bv == q2)
            {
                if xb.is_some() {
                    return None;
                }
                xb = Some(bv);
            } else if !f.free_symbols().contains(x) {
                rest.push(f.clone());
            } else {
                return None;
            }
        }
        let b = xb?;
        rest.push(if b == p2 {
            Expr::pow(Expr::Symbol(ts.clone()), Expr::int(2))
        } else if b == pq {
            Expr::Symbol(ts.clone())
        } else {
            Expr::int(1)
        });
        out.push(Expr::mul(rest));
    }
    MultiPoly::from_expr(&Expr::add(out)).ok()?
}
