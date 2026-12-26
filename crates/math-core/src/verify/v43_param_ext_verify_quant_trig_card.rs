//! Independent verifier for Family D3 Part 5b: `[0, 2*pi]` trigonometric
//! `card_set = 3` queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, MathConst, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::{compare_surds, sorted_critical};
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_quant_trig::v_sin_poly;
use super::v43_param_ext_verify_util::{
    v_as_i64, v_certified_roots, v_diff_expr, v_exact_poly_sqrt, v_func_args, v_mp_to_uni,
};

pub(super) fn verify_trig_card3(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (x, param, diff) = parse_trig_card3(ctx.original_problem)?;
    let ss = SymbolId::new("__vcs");
    let mp = v_sin_poly(&diff, &x, &ss)?;
    if mp.degree_in(&ss) != 2 || mp.coeffs_in(&ss).get(&2)?.as_constant() != Some(&Rat::one()) {
        return None;
    }
    let cs = mp.coeffs_in(&ss);
    let bu = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let cu = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    let extra = v_collect_card3_crits(&bu, &cu)?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &[],
        &extra,
        |pv| v_count_sin_quad_is_3(&bu, &cu, pv),
    ))
}

fn parse_trig_card3(problem: &Expr) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = problem else {
        return None;
    };
    let ([sb], Some(3)) = (v_func_args(l, "card_set", 1)?, v_as_i64(r)) else {
        return None;
    };
    let [b, Expr::Rel(RelOp::Eq, el, er)] = v_func_args(sb, "set_builder", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), iv] = v_func_args(b, "set_in", 2)? else {
        return None;
    };
    let [lo, hi] = v_func_args(iv, "interval_cc", 2)? else {
        return None;
    };
    let two_pi = matches!(hi, Expr::Mul(xs) if xs.len() == 2 && xs.contains(&Expr::int(2)) && xs.contains(&Expr::Const(MathConst::Pi)));
    if v_as_i64(lo) != Some(0) || !two_pi {
        return None;
    }
    let mut syms = el.free_symbols();
    syms.extend(er.free_symbols());
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    Some((x.clone(), syms.into_iter().next()?, v_diff_expr(el, er)))
}

fn v_collect_card3_crits(bu: &UniPoly, cu: &UniPoly) -> Option<Vec<QuadSurd>> {
    let p1 = UniPoly::one().checked_add(bu).ok()?.checked_add(cu).ok()?;
    let pm1 = UniPoly::one().checked_sub(bu).ok()?.checked_add(cu).ok()?;
    let mut extra = v_certified_roots(cu)?;
    let b_nonneg =
        bu.leading_coeff().is_some_and(Rat::is_positive) && v_exact_poly_sqrt(bu).is_some();
    if let Some(rs) = v_certified_roots(&p1) {
        extra.extend(rs);
    } else if !b_nonneg {
        return None;
    }
    let b_nonpos = bu.checked_neg().ok().is_some_and(|n| {
        n.leading_coeff().is_some_and(Rat::is_positive) && v_exact_poly_sqrt(&n).is_some()
    });
    if let Some(rs) = v_certified_roots(&pm1) {
        extra.extend(rs);
    } else if !b_nonpos {
        return None;
    }
    sorted_critical(extra)
}

fn v_count_sin_quad_is_3(b: &UniPoly, c: &UniPoly, av: &QuadSurd) -> Option<bool> {
    let (bv, cv) = (b.eval_surd(av).ok()?, c.eval_surd(av).ok()?);
    let (z, m1, p1) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    );
    let cnt = |s: &QuadSurd| -> Option<usize> {
        if compare_surds(s, &z)? == Ordering::Equal {
            Some(3)
        } else if compare_surds(s, &m1)? == Ordering::Equal
            || compare_surds(s, &p1)? == Ordering::Equal
        {
            Some(1)
        } else if compare_surds(s, &m1)? == Ordering::Greater
            && compare_surds(s, &p1)? == Ordering::Less
        {
            Some(2)
        } else {
            Some(0)
        }
    };
    let (s1, s2) = if cv.is_zero() {
        (z.clone(), z.checked_sub(&bv).ok()?)
    } else if p1.checked_add(&bv).ok()?.checked_add(&cv).ok()?.is_zero() {
        (p1.clone(), m1.checked_sub(&bv).ok()?)
    } else if p1.checked_sub(&bv).ok()?.checked_add(&cv).ok()?.is_zero() {
        (m1.clone(), p1.checked_sub(&bv).ok()?)
    } else {
        return Some(false);
    };
    let total = if compare_surds(&s1, &s2)? == Ordering::Equal {
        cnt(&s1)?
    } else {
        cnt(&s1)? + cnt(&s2)?
    };
    Some(total == 3)
}
