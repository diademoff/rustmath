//! Family D3 Part 5b: `[0, 2*pi]` trigonometric `card_set = 3` queries.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, Interval, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_quant_trig::rewrite_pure_sin_poly;
use super::v43_param_ext_util::{
    as_i64, certified_uni_roots, clean_expr, diff_expr, exact_poly_sqrt, func_call_args, mp_to_uni,
    sort_surds,
};

pub(super) fn try_trig_card3_0_2pi(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (x, param, diff) = parse_card3_0_2pi(input, tv)?;
    let s_sym = SymbolId::new("__cs");
    let mp = rewrite_pure_sin_poly(&diff, &x, &s_sym)?;
    if mp.degree_in(&s_sym) != 2 || mp.coeffs_in(&s_sym).get(&2)?.as_constant() != Some(&Rat::one())
    {
        return None;
    }
    let cs = mp.coeffs_in(&s_sym);
    let b_u = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), &param)?;
    let c_u = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), &param)?;
    let cands = collect_card3_cands(&b_u, &c_u)?;
    let mut out = Vec::new();
    for av in sort_surds(cands)? {
        if count_sin_quad_0_2pi(&b_u, &c_u, &av)? == 3 {
            out.push(Interval::point(clean_expr(av.to_expr())));
        }
    }
    Some((param, out))
}

fn parse_card3_0_2pi(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, SymbolId, Expr)> {
    let Expr::Rel(RelOp::Eq, l, r) = input else {
        return None;
    };
    let ([sb], Some(3)) = (func_call_args(l, "card_set", 1)?, as_i64(r)) else {
        return None;
    };
    let [binder, Expr::Rel(RelOp::Eq, el, er)] = func_call_args(sb, "set_builder", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), iv] = func_call_args(binder, "set_in", 2)? else {
        return None;
    };
    let [lo, hi] = func_call_args(iv, "interval_cc", 2)? else {
        return None;
    };
    let two_pi = matches!(hi, Expr::Mul(xs) if xs.len() == 2 && xs.contains(&Expr::int(2)) && xs.contains(&Expr::Const(MathConst::Pi)));
    if as_i64(lo) != Some(0) || !two_pi {
        return None;
    }
    let mut syms = el.free_symbols();
    syms.extend(er.free_symbols());
    syms.remove(x);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    Some((x.clone(), param, diff_expr(el, er)))
}

fn collect_card3_cands(b_u: &UniPoly, c_u: &UniPoly) -> Option<Vec<QuadSurd>> {
    let p1 = UniPoly::one()
        .checked_add(b_u)
        .ok()?
        .checked_add(c_u)
        .ok()?;
    let pm1 = UniPoly::one()
        .checked_sub(b_u)
        .ok()?
        .checked_add(c_u)
        .ok()?;
    let mut cands = certified_uni_roots(c_u)?;
    if let Some(rs) = certified_uni_roots(&p1) {
        cands.extend(rs);
    } else if !poly_always_nonneg(b_u) {
        return None;
    }
    if let Some(rs) = certified_uni_roots(&pm1) {
        cands.extend(rs);
    } else if !b_u
        .checked_neg()
        .ok()
        .is_some_and(|n| poly_always_nonneg(&n))
    {
        return None;
    }
    Some(cands)
}

fn poly_always_nonneg(u: &UniPoly) -> bool {
    u.is_zero() || (u.leading_coeff().is_some_and(Rat::is_positive) && exact_poly_sqrt(u).is_some())
}

fn count_sin_quad_0_2pi(b: &UniPoly, c: &UniPoly, av: &QuadSurd) -> Option<usize> {
    let (bv, cv) = (b.eval_surd(av).ok()?, c.eval_surd(av).ok()?);
    let (z, m1, p1) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    );
    let count_s = |s: &QuadSurd| -> Option<usize> {
        if s.cmp_real(&z).ok()? == Ordering::Equal {
            Some(3)
        } else if s.cmp_real(&m1).ok()? == Ordering::Equal
            || s.cmp_real(&p1).ok()? == Ordering::Equal
        {
            Some(1)
        } else if s.cmp_real(&m1).ok()? == Ordering::Greater
            && s.cmp_real(&p1).ok()? == Ordering::Less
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
        return None;
    };
    if s1.cmp_real(&s2).ok()? == Ordering::Equal {
        count_s(&s1)
    } else {
        Some(count_s(&s1)? + count_s(&s2)?)
    }
}
