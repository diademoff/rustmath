//! Family D3 (bounded trig `forall` Part 2): Linear-in-parameter trig
//! polynomials and `|a|*b*sin(x) <= c2*a^2 + c0`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Bound, Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_quant_trig_bnd::{replace_trig_sc, unwrap_forall_x};
use super::v43_param_ext_util::{
    certified_uni_roots, diff_expr, func_call_args, mp_to_uni, sturm_roots_in_open,
};

pub(super) fn try_trig_lin_forall(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_linear_param_trig_forall(input, tv).or_else(|| try_forall_a_x_abs_sin(input, tv))
}

fn try_linear_param_trig_forall(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (var, body) = unwrap_forall_x(input)?;
    let Expr::Rel(op @ (RelOp::Gt | RelOp::Ge), l, r) = body else {
        return None;
    };
    let diff = diff_expr(l, r);
    let mut syms = diff.free_symbols();
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let (ss, cs) = (SymbolId::new("__ls"), SymbolId::new("__lc"));
    let sw = replace_trig_sc(&diff, &var, &ss, &cs);
    if sw.free_symbols().contains(&var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&sw).ok()??;
    if mp.degree_in(&param) != 1 {
        return None;
    }
    let (lo, hi) = (Rat::from_i64(-1), Rat::one());
    for use_cos in [true, false] {
        let Some((p_u, q_u)) = reduce_trig_to_single(&mp, &ss, &cs, &param, use_cos) else {
            continue;
        };
        if !p_u.eval_rat(&lo).ok()?.is_positive()
            || !p_u.eval_rat(&hi).ok()?.is_positive()
            || sturm_roots_in_open(&p_u, &lo, &hi)? != 0
        {
            continue;
        }
        let max_r = max_rat_on_unit(&q_u, &p_u, &lo, &hi)?;
        let bound = if *op == RelOp::Gt {
            Bound::open(max_r.to_expr())
        } else {
            Bound::closed(max_r.to_expr())
        };
        return Some((param, vec![Interval::new(bound, Bound::pos_inf()).ok()?]));
    }
    None
}

fn reduce_trig_to_single(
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
    let mut reduced = MultiPoly::zero();
    for (mon, coeff) in mp.terms() {
        let de = mon.get(elim).copied().unwrap_or(0);
        if de % 2 != 0 {
            return None;
        }
        let mut bm = mon.clone();
        bm.remove(elim);
        let bp = MultiPoly::from_terms(BTreeMap::from([(bm, coeff.clone())])).ok()?;
        reduced = reduced
            .checked_add(&bp.checked_mul(&one_mk2.checked_pow(de / 2).ok()?).ok()?)
            .ok()?;
    }
    let rcs = reduced.coeffs_in(param);
    Some((
        mp_to_uni(rcs.get(&1)?, keep)?,
        mp_to_uni(rcs.get(&0).unwrap_or(&MultiPoly::zero()), keep)?
            .checked_neg()
            .ok()?,
    ))
}

fn max_rat_on_unit(q: &UniPoly, p: &UniPoly, lo: &Rat, hi: &Rat) -> Option<QuadSurd> {
    let num_d = q
        .derivative()
        .ok()?
        .checked_mul(p)
        .ok()?
        .checked_sub(&q.checked_mul(&p.derivative().ok()?).ok()?)
        .ok()?;
    let (m1, p1) = (QuadSurd::from_rat(lo), QuadSurd::from_rat(hi));
    let mut cands = vec![m1.clone(), p1.clone()];
    if sturm_roots_in_open(&num_d, lo, hi)? > 0 {
        for r in certified_uni_roots(&num_d)? {
            if r.cmp_real(&m1).ok()? != Ordering::Less && r.cmp_real(&p1).ok()? != Ordering::Greater
            {
                cands.push(r);
            }
        }
    }
    let mut best: Option<QuadSurd> = None;
    for t in &cands {
        let v = q
            .eval_surd(t)
            .ok()?
            .checked_div(&p.eval_surd(t).ok()?)
            .ok()?;
        if best
            .as_ref()
            .is_none_or(|b| v.cmp_real(b).ok() == Some(Ordering::Greater))
        {
            best = Some(v);
        }
    }
    best
}

fn try_forall_a_x_abs_sin(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (a, x, op, l, r) = parse_forall_a_x_le(input)?;
    let Expr::Mul(facs) = l else { return None };
    if facs.len() != 3 {
        return None;
    }
    let abs_a = Expr::func(FuncKind::Abs, vec![Expr::Symbol(a.clone())]);
    let sin_x = Expr::func(FuncKind::Sin, vec![Expr::Symbol(x.clone())]);
    if !facs.contains(&abs_a) || !facs.contains(&sin_x) {
        return None;
    }
    let b_sym = facs.iter().find_map(|f| match f {
        Expr::Symbol(s) if *s != a && *s != x => Some(s.clone()),
        _ => None,
    })?;
    if tv.is_some_and(|t| t != &b_sym) {
        return None;
    }
    let ru = UniPoly::from_expr(r, &a).ok()??;
    if ru.degree() != Some(2)
        || !ru.coeff(1).is_zero()
        || !ru.coeff(2).is_positive()
        || !ru.coeff(0).is_positive()
    {
        return None;
    }
    let lim_sq = ru
        .coeff(2)
        .checked_mul(&ru.coeff(0))
        .ok()?
        .checked_mul(&Rat::from_i64(4))
        .ok()?;
    let lim = QuadSurd::from_sqrt_rat(&lim_sq).ok()?;
    let neg_lim = QuadSurd::from_rat(&Rat::zero()).checked_sub(&lim).ok()?;
    let (lo_b, hi_b) = if op == RelOp::Le {
        (
            Bound::closed(neg_lim.to_expr()),
            Bound::closed(lim.to_expr()),
        )
    } else {
        (Bound::open(neg_lim.to_expr()), Bound::open(lim.to_expr()))
    };
    Some((b_sym, vec![Interval::new(lo_b, hi_b).ok()?]))
}

fn parse_forall_a_x_le(input: &Expr) -> Option<(SymbolId, SymbolId, RelOp, &Expr, &Expr)> {
    let [ba, inner] = func_call_args(input, "forall_rel", 2)? else {
        return None;
    };
    let [bx, Expr::Rel(op @ (RelOp::Le | RelOp::Lt), l, r)] =
        func_call_args(inner, "forall_rel", 2)?
    else {
        return None;
    };
    let [Expr::Symbol(a), ra] = func_call_args(ba, "set_in", 2)? else {
        return None;
    };
    let [Expr::Symbol(x), rx] = func_call_args(bx, "set_in", 2)? else {
        return None;
    };
    func_call_args(ra, "set_R", 1)?;
    func_call_args(rx, "set_R", 1)?;
    Some((a.clone(), x.clone(), *op, l.as_ref(), r.as_ref()))
}
