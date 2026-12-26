//! Independent verifier for Family D3 Part 3a: variable-base log `forall x`
//! quantifiers and sub-dispatcher.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_util::{
    v_as_i64, v_as_rat, v_collect_syms, v_flip_op, v_func_args, v_mp_to_uni, v_rel_holds,
};

enum VArgLo {
    Poly(UniPoly),
    AbsScale(Rat),
}

pub(super) fn check_step(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_log_base_forall(ctx, step)
        .or_else(|| super::v43_param_ext_verify_quant_range::check_step(ctx, step))
}

fn verify_log_base_forall(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (var, body) = v_unwrap_forall_or_set_r(ctx.original_problem)?;
    let (base_e, arg_e, op, rhs_c) = v_parse_log_rel(body, &var)?;
    let mut syms = BTreeSet::new();
    v_collect_syms(body, &mut syms);
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (b_num, b_den) = extract_multivar_rational(&base_e).ok()??;
    let (bn, bd) = (v_mp_to_uni(&b_num, &param)?, v_mp_to_uni(&b_den, &param)?);
    let (arg_lo, arg_hi) = v_arg_range(&arg_e, &var, &param)?;
    let (bpn, bpd) = v_pow_rat_uni(&bn, &bd, rhs_c)?;
    let crit_polys = v_log_forall_crits(&bn, &bd, &bpn, &bpd, &arg_lo, arg_hi.as_ref())?;
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| v_log_forall_at(&bn, &bd, &bpn, &bpd, &arg_lo, arg_hi.as_ref(), op, pv),
    ))
}

fn v_pow_rat_uni(bn: &UniPoly, bd: &UniPoly, rhs_c: i64) -> Option<(UniPoly, UniPoly)> {
    if rhs_c >= 0 {
        Some((v_pow_uni(bn, rhs_c as u32)?, v_pow_uni(bd, rhs_c as u32)?))
    } else {
        Some((
            v_pow_uni(bd, (-rhs_c) as u32)?,
            v_pow_uni(bn, (-rhs_c) as u32)?,
        ))
    }
}

fn v_log_forall_crits(
    bn: &UniPoly,
    bd: &UniPoly,
    bpn: &UniPoly,
    bpd: &UniPoly,
    arg_lo: &VArgLo,
    arg_hi: Option<&UniPoly>,
) -> Option<Vec<UniPoly>> {
    let mut crit_polys = vec![bn.clone(), bd.clone(), bn.checked_sub(bd).ok()?];
    match arg_lo {
        VArgLo::Poly(lo) => {
            crit_polys.push(lo.clone());
            crit_polys.push(lo.checked_mul(bpd).ok()?.checked_sub(bpn).ok()?);
        }
        VArgLo::AbsScale(k) => {
            let lin = UniPoly::from_coeffs(vec![Rat::zero(), k.clone()]).ok()?;
            crit_polys.push(lin.clone());
            crit_polys.push(lin.checked_mul(bpd).ok()?.checked_sub(bpn).ok()?);
            crit_polys.push(lin.checked_mul(bpd).ok()?.checked_add(bpn).ok()?);
        }
    }
    if let Some(hi) = arg_hi {
        crit_polys.push(hi.checked_mul(bpd).ok()?.checked_sub(bpn).ok()?);
    }
    Some(crit_polys)
}

#[allow(clippy::too_many_arguments)]
fn v_log_forall_at(
    bn: &UniPoly,
    bd: &UniPoly,
    bpn: &UniPoly,
    bpd: &UniPoly,
    arg_lo: &VArgLo,
    arg_hi: Option<&UniPoly>,
    op: RelOp,
    pv: &QuadSurd,
) -> Option<bool> {
    let (vn, vd) = (bn.eval_surd(pv).ok()?, bd.eval_surd(pv).ok()?);
    if vd.is_zero() {
        return Some(false);
    }
    let bv = vn.checked_div(&vd).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    if bv.sign_real().ok()? != Ordering::Greater || compare_surds(&bv, &one)? == Ordering::Equal {
        return Some(false);
    }
    let eff_op = if compare_surds(&bv, &one)? == Ordering::Greater {
        op
    } else {
        v_flip_op(op)
    };
    let rv = bpn
        .eval_surd(pv)
        .ok()?
        .checked_div(&bpd.eval_surd(pv).ok()?)
        .ok()?;
    let lv = v_eval_arg_lo(arg_lo, pv)?;
    if lv.sign_real().ok()? != Ordering::Greater {
        return Some(false);
    }
    let lo_ok = v_rel_holds(eff_op, compare_surds(&lv, &rv)?);
    let hi_ok = match arg_hi {
        Some(hi) => v_rel_holds(eff_op, compare_surds(&hi.eval_surd(pv).ok()?, &rv)?),
        None => matches!(eff_op, RelOp::Gt | RelOp::Ge),
    };
    Some(lo_ok && hi_ok)
}

fn v_eval_arg_lo(arg_lo: &VArgLo, pv: &QuadSurd) -> Option<QuadSurd> {
    match arg_lo {
        VArgLo::Poly(lo) => lo.eval_surd(pv).ok(),
        VArgLo::AbsScale(k) => {
            let ap = if pv.sign_real().ok()? == Ordering::Less {
                QuadSurd::from_rat(&Rat::zero()).checked_sub(pv).ok()?
            } else {
                pv.clone()
            };
            QuadSurd::from_rat(k).checked_mul(&ap).ok()
        }
    }
}

fn v_unwrap_forall_or_set_r(input: &Expr) -> Option<(SymbolId, &Expr)> {
    if let Some([b, body]) = v_func_args(input, "forall_rel", 2) {
        let x = match b {
            Expr::Symbol(s) => s.clone(),
            other => match v_func_args(other, "set_in", 2)? {
                [Expr::Symbol(s), r] if v_func_args(r, "set_R", 1).is_some() => s.clone(),
                _ => return None,
            },
        };
        return Some((x, body));
    }
    if let Expr::Rel(RelOp::Eq, l, r) = input
        && v_func_args(r, "set_R", 1).is_some()
        && let Some([b, body]) = v_func_args(l, "set_builder", 2)
        && let Some([Expr::Symbol(x), sr]) = v_func_args(b, "set_in", 2)
        && v_func_args(sr, "set_R", 1).is_some()
    {
        return Some((x.clone(), body));
    }
    None
}

fn v_parse_log_rel(body: &Expr, var: &SymbolId) -> Option<(Expr, Expr, RelOp, i64)> {
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    if let Expr::Func(FuncKind::Log, args) = l.as_ref()
        && args.len() == 2
        && !args[1].free_symbols().contains(var)
        && let Some(c) = v_as_i64(r)
        && c.unsigned_abs() <= 2
    {
        return Some((args[1].clone(), args[0].clone(), *op, c));
    }
    v_parse_neg_sum_logs(l, r, *op, var)
}

fn v_parse_neg_sum_logs(
    l: &Expr,
    r: &Expr,
    op: RelOp,
    var: &SymbolId,
) -> Option<(Expr, Expr, RelOp, i64)> {
    if v_as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Add(ts) = l else { return None };
    if ts.len() != 3 {
        return None;
    }
    let (mut cv, mut base, mut prods) = (None, None, Vec::new());
    for t in ts {
        if let Some(c) = v_as_i64(t) {
            cv = Some(c);
        } else if let Expr::Mul(ms) = t
            && ms.len() == 2
            && ms[0] == Expr::int(-1)
            && let Expr::Func(FuncKind::Log, args) = &ms[1]
            && args.len() == 2
        {
            if base.as_ref().is_some_and(|b| b != &args[1]) {
                return None;
            }
            base = Some(args[1].clone());
            prods.push(args[0].clone());
        } else {
            return None;
        }
    }
    let (c, b) = (cv?, base?);
    if prods.len() == 2 && !b.free_symbols().contains(var) {
        return Some((b, Expr::mul(prods), v_flip_op(op), c));
    }
    None
}

fn v_arg_range(arg: &Expr, var: &SymbolId, param: &SymbolId) -> Option<(VArgLo, Option<UniPoly>)> {
    if let Some((lo, hi)) = v_trig_arg_range(arg, var, param) {
        return Some((VArgLo::Poly(lo), hi));
    }
    if let Some(k) = v_match_x2_abs(arg, var, param) {
        return Some((VArgLo::AbsScale(k), None));
    }
    if let Ok(Some(mp)) = MultiPoly::from_expr(arg)
        && mp.degree_in(var) == 2
    {
        let cs = mp.coeffs_in(var);
        let a = v_mp_to_uni(cs.get(&2)?, param)?;
        let b = v_mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
        let c = v_mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
        if a.degree() == Some(0) && a.coeff(0).is_positive() {
            let fa = a.coeff(0).checked_mul(&Rat::from_i64(4)).ok()?;
            return Some((
                VArgLo::Poly(
                    c.checked_scale(&fa)
                        .ok()?
                        .checked_sub(&b.checked_mul(&b).ok()?)
                        .ok()?
                        .checked_scale(&fa.checked_recip().ok()?)
                        .ok()?,
                ),
                None,
            ));
        }
    }
    None
}

fn v_match_x2_abs(arg: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Rat> {
    let Expr::Add(ts) = arg else { return None };
    if ts.len() != 2 {
        return None;
    }
    let abs_a = Expr::func(FuncKind::Abs, vec![Expr::Symbol(param.clone())]);
    let (mut x2_ok, mut ak) = (false, None);
    for t in ts {
        if let Ok(Some(u)) = UniPoly::from_expr(t, var)
            && u.degree() == Some(2)
            && u.coeff(1).is_zero()
            && u.coeff(0).is_zero()
            && u.coeff(2).is_positive()
        {
            x2_ok = true;
        } else if *t == abs_a {
            ak = Some(Rat::one());
        } else if let Expr::Mul(fs) = t
            && fs.len() == 2
        {
            match (v_as_rat(&fs[0]), &fs[1], &fs[0], v_as_rat(&fs[1])) {
                (Some(r), e, _, _) | (_, _, e, Some(r)) if *e == abs_a && r.is_positive() => {
                    ak = Some(r)
                }
                _ => return None,
            }
        } else {
            return None;
        }
    }
    x2_ok.then_some(ak).flatten()
}

fn v_trig_arg_range(
    arg: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, Option<UniPoly>)> {
    let sin_x = Expr::func(FuncKind::Sin, vec![Expr::Symbol(var.clone())]);
    let cos_x = Expr::func(FuncKind::Cos, vec![Expr::Symbol(var.clone())]);
    if let Expr::Mul(fs) = arg
        && fs.len() == 2
    {
        let (ps, ts) = if !fs[0].free_symbols().contains(var) {
            (&fs[0], &fs[1])
        } else if !fs[1].free_symbols().contains(var) {
            (&fs[1], &fs[0])
        } else {
            return None;
        };
        if let Ok(Some(pu)) = UniPoly::from_expr(ps, param)
            && let Expr::Add(xs) = ts
            && xs.len() == 2
        {
            let c_opt = match (v_as_rat(&xs[0]), &xs[1], &xs[0], v_as_rat(&xs[1])) {
                (Some(r), x, _, _) | (_, _, x, Some(r)) if x == &sin_x || x == &cos_x => Some(r),
                _ => None,
            };
            if let Some(c) = c_opt {
                let (lo, hi) = (
                    c.checked_sub(&Rat::one()).ok()?,
                    c.checked_add(&Rat::one()).ok()?,
                );
                if lo.is_positive() {
                    return Some((
                        pu.checked_scale(&lo).ok()?,
                        Some(pu.checked_scale(&hi).ok()?),
                    ));
                }
            }
        }
    }
    v_trig_shift_range(arg, var, param, &sin_x, &cos_x)
}

fn v_trig_shift_range(
    arg: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    sin_x: &Expr,
    cos_x: &Expr,
) -> Option<(UniPoly, Option<UniPoly>)> {
    let (scale, inner) = v_strip_pos_scale(arg)?;
    let Expr::Add(terms) = inner else { return None };
    let (mut sc, mut csq, mut rest) = (Rat::zero(), Rat::zero(), Vec::new());
    for t in terms {
        if t == sin_x {
            sc = sc.checked_add(&Rat::one()).ok()?;
        } else if let Some(s) = v_sqrt3_cos(t, cos_x) {
            csq = csq.checked_add(&s).ok()?;
        } else if !t.free_symbols().contains(var) {
            rest.push(t.clone());
        } else {
            return None;
        }
    }
    let amp = sc
        .checked_mul(&sc)
        .ok()?
        .checked_add(&csq)
        .ok()?
        .checked_exact_sqrt()
        .ok()??;
    if amp.is_zero() {
        return None;
    }
    let re = match rest.len() {
        0 => Expr::int(0),
        1 => rest.remove(0),
        _ => Expr::add(rest),
    };
    let ru = UniPoly::from_expr(&re, param).ok()??;
    let au = UniPoly::constant(amp);
    let lo = ru.checked_sub(&au).ok()?.checked_scale(&scale).ok()?;
    let hi = ru.checked_add(&au).ok()?.checked_scale(&scale).ok()?;
    Some((lo, Some(hi)))
}

fn v_strip_pos_scale(arg: &Expr) -> Option<(Rat, &Expr)> {
    match arg {
        Expr::Mul(fs) if fs.len() == 2 => {
            match (v_as_rat(&fs[0]), &fs[1], &fs[0], v_as_rat(&fs[1])) {
                (Some(r), e, _, _) | (_, _, e, Some(r)) if r.is_positive() => Some((r, e)),
                _ => None,
            }
        }
        e => Some((Rat::one(), e)),
    }
}

fn v_sqrt3_cos(t: &Expr, cos_x: &Expr) -> Option<Rat> {
    let Expr::Mul(fs) = t else { return None };
    if !fs.contains(cos_x) {
        return None;
    }
    let mut sq = Rat::one();
    for f in fs {
        if f == cos_x {
            continue;
        }
        if let Some(r) = v_as_rat(f) {
            sq = sq.checked_mul(&r.checked_mul(&r).ok()?).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, a) = f
            && a.len() == 1
            && let Some(r) = v_as_rat(&a[0])
            && r.is_positive()
        {
            sq = sq.checked_mul(&r).ok()?;
        } else {
            return None;
        }
    }
    Some(sq)
}

fn v_pow_uni(u: &UniPoly, exp: u32) -> Option<UniPoly> {
    let mut acc = UniPoly::one();
    for _ in 0..exp {
        acc = acc.checked_mul(u).ok()?;
    }
    Some(acc)
}

pub(super) fn v_rep_exact(e: &Expr, from: &Expr, to: &Expr) -> Expr {
    if e == from {
        return to.clone();
    }
    match e {
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| v_rep_exact(i, from, to)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| v_rep_exact(i, from, to)).collect()),
        Expr::Pow(b, p) => Expr::pow(v_rep_exact(b, from, to), v_rep_exact(p, from, to)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|i| v_rep_exact(i, from, to)).collect()),
        _ => e.clone(),
    }
}
