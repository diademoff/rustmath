//! Independent verifier for Family D3 Part 4b: symmetric cosh-exponential
//! `exists` and palindromic `sqrt(x)/(1+x)` existential quantifiers.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant_ext::v_rep_exact;
use super::v43_param_ext_verify_util::{v_as_i64, v_diff_expr, v_func_args, v_mp_to_uni, v_subst};

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_cosh_exp_exists(ctx, step).or_else(|| verify_sqrt_frac_exists(ctx, step))
}

fn verify_cosh_exp_exists(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (bv, param, diff) = parse_cosh_exp_exists(ctx.original_problem)?;
    let us = SymbolId::new("__vcu");
    for base in [2_i64, 3, 5, 7] {
        let Some(mp) = v_rewrite_cosh(&diff, &bv, &us, base) else {
            continue;
        };
        if mp.degree_in(&us) != 2 || !mp.coeffs_in(&us).get(&1).is_none_or(MultiPoly::is_zero) {
            continue;
        }
        let mcs = mp.coeffs_in(&us);
        let a = v_mp_to_uni(mcs.get(&2)?, &param)?;
        let c = v_mp_to_uni(mcs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
        let at4 = a
            .checked_scale(&Rat::from_i64(4))
            .ok()?
            .checked_add(&c)
            .ok()?;
        let four = QuadSurd::from_rat(&Rat::from_i64(4));
        return Some(verify_param_oracle(
            ctx,
            step,
            &param,
            false,
            &[a.clone(), c.clone(), at4],
            &[],
            |pv| {
                let (av, cv) = (a.eval_surd(pv).ok()?, c.eval_surd(pv).ok()?);
                if av.is_zero() {
                    return Some(cv.is_zero());
                }
                let w = QuadSurd::from_rat(&Rat::zero())
                    .checked_sub(&cv)
                    .ok()?
                    .checked_div(&av)
                    .ok()?;
                Some(compare_surds(&w, &four)? != Ordering::Less)
            },
        ));
    }
    None
}

fn parse_cosh_exp_exists(problem: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let (ep, core) = match problem {
        Expr::System(items) if items.len() == 2 => {
            let [Expr::Symbol(p), sr] = v_func_args(&items[0], "set_in", 2)? else {
                return None;
            };
            v_func_args(sr, "set_R", 1)?;
            (Some(p.clone()), &items[1])
        }
        o => (None, o),
    };
    let [bb, Expr::Rel(RelOp::Eq, el, er)] = v_func_args(core, "exists_rel", 2)? else {
        return None;
    };
    let [Expr::Symbol(bv), sr] = v_func_args(bb, "set_in", 2)? else {
        return None;
    };
    v_func_args(sr, "set_R", 1)?;
    let diff = v_diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(bv);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if ep.as_ref().is_some_and(|p| p != &param) {
        return None;
    }
    Some((bv.clone(), param, diff))
}

fn v_rewrite_cosh(diff: &Expr, bv: &SymbolId, us: &SymbolId, base: i64) -> Option<MultiPoly> {
    let ts = SymbolId::new("__vct");
    let s4 = v_subst_cosh_powers(diff, bv, &ts, base);
    if s4.free_symbols().contains(bv) {
        return None;
    }
    let (num, den) = extract_multivar_rational(&s4).ok()??;
    if den != MultiPoly::var(ts.clone()).checked_pow(2).ok()? || num.degree_in(&ts) != 4 {
        return None;
    }
    let cs = num.coeffs_in(&ts);
    let c4 = cs.get(&4)?;
    let c0 = cs.get(&0).cloned().unwrap_or_else(MultiPoly::zero);
    let c3 = cs.get(&3).cloned().unwrap_or_else(MultiPoly::zero);
    let c1 = cs.get(&1).cloned().unwrap_or_else(MultiPoly::zero);
    let c2 = cs.get(&2).cloned().unwrap_or_else(MultiPoly::zero);
    if *c4 != c0 || c3 != c1 {
        return None;
    }
    let u = MultiPoly::var(us.clone());
    c4.checked_mul(
        &u.checked_pow(2)
            .ok()?
            .checked_sub(&MultiPoly::constant(Rat::from_i64(2)))
            .ok()?,
    )
    .ok()?
    .checked_add(&c3.checked_mul(&u).ok()?)
    .ok()?
    .checked_add(&c2)
    .ok()
}

fn v_subst_cosh_powers(diff: &Expr, bv: &SymbolId, ts: &SymbolId, base: i64) -> Expr {
    let neg_b = Expr::mul(vec![Expr::int(-1), Expr::Symbol(bv.clone())]);
    let t = Expr::Symbol(ts.clone());
    let s1 = v_rep_exact(
        diff,
        &Expr::pow(Expr::int(base), Expr::Symbol(bv.clone())),
        &t,
    );
    let s2 = v_rep_exact(
        &s1,
        &Expr::pow(Expr::int(base), neg_b.clone()),
        &Expr::pow(t.clone(), Expr::int(-1)),
    );
    let s3 = v_rep_exact(
        &s2,
        &Expr::pow(Expr::int(base * base), Expr::Symbol(bv.clone())),
        &Expr::pow(t.clone(), Expr::int(2)),
    );
    v_rep_exact(
        &s3,
        &Expr::pow(Expr::int(base * base), neg_b),
        &Expr::pow(t, Expr::int(-2)),
    )
}

fn verify_sqrt_frac_exists(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let [Expr::Rel(RelOp::Ge, xl, xr), Expr::Rel(RelOp::Eq, el, er)] =
        v_func_args(ctx.original_problem, "exists_rel", 2)?
    else {
        return None;
    };
    let (Expr::Symbol(x), Some(0)) = (xl.as_ref(), v_as_i64(xr)) else {
        return None;
    };
    let diff = v_diff_expr(el, er);
    let mut syms = diff.free_symbols();
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (a, b, c) = v_extract_palindromic_sqrt(&diff, x, &param)?;
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let ath = a
        .checked_scale(&Rat::new(Int::one(), Int::from_i64(4)).ok()?)
        .ok()?
        .checked_add(&b.checked_scale(&half).ok()?)
        .ok()?
        .checked_add(&c)
        .ok()?;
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
    let (zs, hs) = (QuadSurd::from_rat(&Rat::zero()), QuadSurd::from_rat(&half));
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &[a.clone(), b.clone(), c.clone(), ath, disc.clone()],
        &[],
        |pv| v_quad_root_in_cc(&a, &b, &c, &disc, pv, &zs, &hs),
    ))
}

fn v_extract_palindromic_sqrt(
    diff: &Expr,
    x: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let s = SymbolId::new("__vsfs");
    let sqrt_x = Expr::func(FuncKind::Sqrt, vec![Expr::Symbol(x.clone())]);
    let s1 = v_rep_exact(diff, &sqrt_x, &Expr::Symbol(s.clone()));
    let s2 = v_subst(&s1, x, &Expr::pow(Expr::Symbol(s.clone()), Expr::int(2)));
    if s2.free_symbols().contains(x) {
        return None;
    }
    let (mut num, den) = extract_multivar_rational(&s2).ok()??;
    let one_ps2 = MultiPoly::one()
        .checked_add(&MultiPoly::var(s.clone()).checked_pow(2).ok()?)
        .ok()?;
    if den == one_ps2 {
        num = num.checked_mul(&one_ps2).ok()?;
    } else if den != one_ps2.checked_pow(2).ok()? {
        return None;
    }
    if num.degree_in(&s) > 4 {
        return None;
    }
    let cs = num.coeffs_in(&s);
    let g = |d: u32| v_mp_to_uni(cs.get(&d).unwrap_or(&MultiPoly::zero()), param);
    let (c0, c1, c2, c3, c4) = (g(0)?, g(1)?, g(2)?, g(3)?, g(4)?);
    if c4 != c0 || c3 != c1 {
        return None;
    }
    Some((
        c2.checked_sub(&c0.checked_scale(&Rat::from_i64(2)).ok()?)
            .ok()?,
        c1,
        c0,
    ))
}

fn v_quad_root_in_cc(
    a: &UniPoly,
    b: &UniPoly,
    c: &UniPoly,
    disc: &UniPoly,
    pv: &QuadSurd,
    lo: &QuadSurd,
    hi: &QuadSurd,
) -> Option<bool> {
    let (av, bv, cv) = (
        a.eval_surd(pv).ok()?,
        b.eval_surd(pv).ok()?,
        c.eval_surd(pv).ok()?,
    );
    let z = QuadSurd::from_rat(&Rat::zero());
    if av.is_zero() {
        if bv.is_zero() {
            return Some(cv.is_zero());
        }
        let r = z.checked_sub(&cv).ok()?.checked_div(&bv).ok()?;
        return Some(
            compare_surds(&r, lo)? != Ordering::Less && compare_surds(&r, hi)? != Ordering::Greater,
        );
    }
    let dv = disc.eval_surd(pv).ok()?;
    if dv.sign_real().ok()? == Ordering::Less {
        return Some(false);
    }
    let sd = if dv.b().is_zero() {
        QuadSurd::from_sqrt_rat(dv.a()).ok()?
    } else {
        return None;
    };
    let ta = av
        .checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2)))
        .ok()?;
    let nb = z.checked_sub(&bv).ok()?;
    for r in [
        nb.checked_sub(&sd).ok()?.checked_div(&ta).ok()?,
        nb.checked_add(&sd).ok()?.checked_div(&ta).ok()?,
    ] {
        if compare_surds(&r, lo)? != Ordering::Less && compare_surds(&r, hi)? != Ordering::Greater {
            return Some(true);
        }
    }
    Some(false)
}
