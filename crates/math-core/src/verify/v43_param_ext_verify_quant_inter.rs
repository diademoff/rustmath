//! Independent verifier for Family D3 Part 2b: `set_inter(...) = set_empty()` queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::{compare_surds, sorted_critical};
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant::v_sub_param_uni;
use super::v43_param_ext_verify_util::{
    v_as_rat, v_between_rat, v_certified_roots, v_diff_expr, v_func_args, v_mp_to_uni, v_rel_holds,
};

pub(super) fn verify_set_inter_empty(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (s1, s2) = v_unwrap_set_inter_empty(ctx.original_problem)?;
    let (x, p1, p2) = v_parse_two_reals(s1, s2)?;
    let (prel, brel) = if p2.free_symbols().len() == 1 {
        (p1, p2)
    } else if p1.free_symbols().len() == 1 {
        (p2, p1)
    } else {
        return None;
    };
    let Expr::Rel(RelOp::Le, bl, br) = brel else {
        return None;
    };
    let broots = v_certified_roots(&UniPoly::from_expr(&v_diff_expr(bl, br), &x).ok()??)?;
    if broots.len() != 2 || !broots[0].b().is_zero() || !broots[1].b().is_zero() {
        return None;
    }
    let (lo, hi) = (broots[0].a().clone(), broots[1].a().clone());
    let Expr::Rel(pop, pl, pr) = prel else {
        return None;
    };
    if v_as_rat(pr) != Some(Rat::zero()) {
        return None;
    }
    let Expr::Mul(facs) = pl.as_ref() else {
        return None;
    };
    if facs.len() != 2 {
        return None;
    }
    let mut syms = prel.free_symbols();
    syms.remove(&x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (f0, f1) = (
        MultiPoly::from_expr(&facs[0]).ok()??,
        MultiPoly::from_expr(&facs[1]).ok()??,
    );
    let crit_polys = v_set_inter_crits(&f0, &f1, &x, &param, &lo, &hi)?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| v_set_inter_empty_at(&f0, &f1, &x, &param, &lo, &hi, *pop, pv),
    ))
}

fn v_unwrap_set_inter_empty(input: &Expr) -> Option<(&Expr, &Expr)> {
    match input {
        Expr::Rel(RelOp::Eq, l, r) if v_func_args(r, "set_empty", 1).is_some() => {
            let [a, b] = v_func_args(l, "set_inter", 2)? else {
                return None;
            };
            Some((a, b))
        }
        other => {
            let [a, Expr::Rel(RelOp::Eq, b, emp)] = v_func_args(other, "set_inter", 2)? else {
                return None;
            };
            v_func_args(emp, "set_empty", 1)?;
            Some((a, b.as_ref()))
        }
    }
}

fn v_parse_two_reals<'a>(s1: &'a Expr, s2: &'a Expr) -> Option<(SymbolId, &'a Expr, &'a Expr)> {
    let [b1, p1] = v_func_args(s1, "set_builder", 2)? else {
        return None;
    };
    let [b2, p2] = v_func_args(s2, "set_builder", 2)? else {
        return None;
    };
    let [Expr::Symbol(x1), r1] = v_func_args(b1, "set_in", 2)? else {
        return None;
    };
    let [Expr::Symbol(x2), r2] = v_func_args(b2, "set_in", 2)? else {
        return None;
    };
    v_func_args(r1, "set_R", 1)?;
    v_func_args(r2, "set_R", 1)?;
    (x1 == x2).then(|| (x1.clone(), p1, p2))
}

fn v_set_inter_crits(
    f0: &MultiPoly,
    f1: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
) -> Option<Vec<UniPoly>> {
    let mut crit_polys = Vec::new();
    for f in [f0, f1] {
        for xv in [lo, hi] {
            crit_polys.push(v_mp_to_uni(
                &f.substitute_var(x, &MultiPoly::constant(xv.clone())).ok()?,
                param,
            )?);
        }
        if f.degree_in(x) == 2 {
            let cs = f.coeffs_in(x);
            let a = v_mp_to_uni(cs.get(&2)?, param)?;
            let b = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
            let c = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
            crit_polys.push(
                b.checked_mul(&b)
                    .ok()?
                    .checked_sub(
                        &a.checked_mul(&c)
                            .ok()?
                            .checked_scale(&Rat::from_i64(4))
                            .ok()?,
                    )
                    .ok()?,
            );
        }
    }
    Some(crit_polys)
}

#[allow(clippy::too_many_arguments)]
fn v_set_inter_empty_at(
    f0: &MultiPoly,
    f1: &MultiPoly,
    x: &SymbolId,
    param: &SymbolId,
    lo: &Rat,
    hi: &Rat,
    pop: RelOp,
    pv: &QuadSurd,
) -> Option<bool> {
    let (u0, u1) = (
        v_sub_param_uni(f0, param, pv, x)?,
        v_sub_param_uni(f1, param, pv, x)?,
    );
    let (ls, hs) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut xcs = vec![ls.clone(), hs.clone()];
    for r in v_certified_roots(&u0)?
        .into_iter()
        .chain(v_certified_roots(&u1)?)
    {
        if compare_surds(&r, &ls)? == Ordering::Greater && compare_surds(&r, &hs)? == Ordering::Less
        {
            xcs.push(r);
        }
    }
    let xcs = sorted_critical(xcs)?;
    let ph = |xv: &QuadSurd| -> Option<bool> {
        Some(v_rel_holds(
            pop,
            u0.eval_surd(xv)
                .ok()?
                .checked_mul(&u1.eval_surd(xv).ok()?)
                .ok()?
                .sign_real()
                .ok()?,
        ))
    };
    if xcs.iter().any(|pt| ph(pt) == Some(true)) {
        return Some(false);
    }
    for pair in xcs.windows(2) {
        if ph(&v_between_rat(&pair[0], &pair[1])?)? {
            return Some(false);
        }
    }
    Some(true)
}
