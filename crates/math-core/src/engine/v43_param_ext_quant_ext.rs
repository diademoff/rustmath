//! Family D3 Part 3a: Variable-base log `forall x` quantifiers and sub-dispatcher.
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeSet;

use crate::ast::{Expr, FuncKind, Interval, Opts, RelOp, Report, Solution, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::poly::rational::extract_multivar_rational;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::{assemble_intervals, finalize_param_set};
use super::v43_param_ext_util::{
    as_i64, as_rat, certified_uni_roots, collect_math_symbols, flip_op, func_call_args, mp_to_uni,
    rel_holds, sort_surds, surd_cell_samples,
};

enum ArgLo {
    Poly(UniPoly),
    AbsScale(Rat),
}

pub(super) fn try_solve_quant_ext(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    let tv = opts.target_var();
    if let Some((p, ivs)) = try_log_base_forall(input, tv)
        .or_else(|| super::v43_param_ext_quant_range::try_quant_range(input, tv))
        .or_else(|| super::v43_param_ext_quant_exp::try_exp_quant_or_card(input, tv))
        .or_else(|| super::v43_param_ext_quant_trig::try_trig_quant_ext(input, tv))
    {
        return Ok(finalize_param_set(input, &p, ivs));
    }
    Ok(None)
}

/// Solves `forall x: log_{B(a)}(P(x, a)) op c` (incl. `x^2 + k|a|` and trig args).
fn try_log_base_forall(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, Vec<Interval>)> {
    let (var, body) = unwrap_forall_or_set_r(input)?;
    let (base_e, arg_e, op, rhs_c) = parse_log_rel_const(body, &var)?;
    let mut syms = BTreeSet::new();
    collect_math_symbols(body, &mut syms);
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let (b_num, b_den) = extract_multivar_rational(&base_e).ok()??;
    let (bn, bd) = (mp_to_uni(&b_num, &param)?, mp_to_uni(&b_den, &param)?);
    let (arg_lo, arg_hi) = arg_range_in_param(&arg_e, &var, &param)?;
    let (bpn, bpd) = pow_rat_uni(&bn, &bd, rhs_c)?;
    let crit = log_forall_crits(&bn, &bd, &bpn, &bpd, &arg_lo, arg_hi.as_ref())?;
    let probes = surd_cell_samples(&crit)?;
    let check = |pv: &QuadSurd| -> Option<bool> {
        log_forall_holds_at(&bn, &bd, &bpn, &bpd, &arg_lo, arg_hi.as_ref(), op, pv)
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    Some((param, assemble_intervals(&crit, &open_h, &pt_h)?))
}

fn pow_rat_uni(bn: &UniPoly, bd: &UniPoly, rhs_c: i64) -> Option<(UniPoly, UniPoly)> {
    let (n, d, exp) = if rhs_c >= 0 {
        (bn, bd, rhs_c as u32)
    } else {
        (bd, bn, (-rhs_c) as u32)
    };
    let mut an = UniPoly::one();
    let mut ad = UniPoly::one();
    for _ in 0..exp {
        an = an.checked_mul(n).ok()?;
        ad = ad.checked_mul(d).ok()?;
    }
    Some((an, ad))
}

fn log_forall_crits(
    bn: &UniPoly,
    bd: &UniPoly,
    bpn: &UniPoly,
    bpd: &UniPoly,
    arg_lo: &ArgLo,
    arg_hi: Option<&UniPoly>,
) -> Option<Vec<QuadSurd>> {
    let mut polys = vec![bn.clone(), bd.clone(), bn.checked_sub(bd).ok()?];
    match arg_lo {
        ArgLo::Poly(lo) => {
            polys.push(lo.clone());
            polys.push(lo.checked_mul(bpd).ok()?.checked_sub(bpn).ok()?);
        }
        ArgLo::AbsScale(k) => {
            let lin = UniPoly::from_coeffs(vec![Rat::zero(), k.clone()]).ok()?;
            polys.push(lin.clone());
            polys.push(lin.checked_mul(bpd).ok()?.checked_sub(bpn).ok()?);
            polys.push(lin.checked_mul(bpd).ok()?.checked_add(bpn).ok()?);
        }
    }
    if let Some(hi) = arg_hi {
        polys.push(hi.checked_mul(bpd).ok()?.checked_sub(bpn).ok()?);
    }
    let mut crit = Vec::new();
    for p in &polys {
        crit.extend(certified_uni_roots(p)?);
    }
    sort_surds(crit)
}

#[allow(clippy::too_many_arguments)]
fn log_forall_holds_at(
    bn: &UniPoly,
    bd: &UniPoly,
    bpn: &UniPoly,
    bpd: &UniPoly,
    arg_lo: &ArgLo,
    arg_hi: Option<&UniPoly>,
    op: RelOp,
    pv: &QuadSurd,
) -> Option<bool> {
    let (vn, vd) = (bn.eval_surd(pv).ok()?, bd.eval_surd(pv).ok()?);
    if vd.is_zero() {
        return Some(false);
    }
    let b_val = vn.checked_div(&vd).ok()?;
    let one = QuadSurd::from_rat(&Rat::one());
    if b_val.sign_real().ok()? != Ordering::Greater || b_val.cmp_real(&one).ok()? == Ordering::Equal
    {
        return Some(false);
    }
    let eff_op = if b_val.cmp_real(&one).ok()? == Ordering::Greater {
        op
    } else {
        flip_op(op)
    };
    let rhs_v = bpn
        .eval_surd(pv)
        .ok()?
        .checked_div(&bpd.eval_surd(pv).ok()?)
        .ok()?;
    let lo_v = eval_arg_lo(arg_lo, pv)?;
    if lo_v.sign_real().ok()? != Ordering::Greater {
        return Some(false);
    }
    let lo_ok = rel_holds(eff_op, lo_v.cmp_real(&rhs_v).ok()?);
    let hi_ok = match arg_hi {
        Some(hi) => rel_holds(eff_op, hi.eval_surd(pv).ok()?.cmp_real(&rhs_v).ok()?),
        None => matches!(eff_op, RelOp::Gt | RelOp::Ge),
    };
    Some(lo_ok && hi_ok)
}

fn eval_arg_lo(arg_lo: &ArgLo, pv: &QuadSurd) -> Option<QuadSurd> {
    match arg_lo {
        ArgLo::Poly(lo) => lo.eval_surd(pv).ok(),
        ArgLo::AbsScale(k) => {
            let ap = if pv.sign_real().ok()? == Ordering::Less {
                QuadSurd::from_rat(&Rat::zero()).checked_sub(pv).ok()?
            } else {
                pv.clone()
            };
            QuadSurd::from_rat(k).checked_mul(&ap).ok()
        }
    }
}

fn unwrap_forall_or_set_r(input: &Expr) -> Option<(SymbolId, &Expr)> {
    if let Some([b, body]) = func_call_args(input, "forall_rel", 2) {
        let x = match b {
            Expr::Symbol(s) => s.clone(),
            other => match func_call_args(other, "set_in", 2)? {
                [Expr::Symbol(s), r] if func_call_args(r, "set_R", 1).is_some() => s.clone(),
                _ => return None,
            },
        };
        return Some((x, body));
    }
    if let Expr::Rel(RelOp::Eq, l, r) = input
        && func_call_args(r, "set_R", 1).is_some()
        && let Some([b, body]) = func_call_args(l, "set_builder", 2)
        && let Some([Expr::Symbol(x), sr]) = func_call_args(b, "set_in", 2)
        && func_call_args(sr, "set_R", 1).is_some()
    {
        return Some((x.clone(), body));
    }
    None
}

fn parse_log_rel_const(body: &Expr, var: &SymbolId) -> Option<(Expr, Expr, RelOp, i64)> {
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    if matches!(op, RelOp::Eq | RelOp::Neq) {
        return None;
    }
    if let Expr::Func(FuncKind::Log, args) = l.as_ref()
        && args.len() == 2
        && !args[1].free_symbols().contains(var)
        && let Some(c) = as_i64(r)
        && c.unsigned_abs() <= 2
    {
        return Some((args[1].clone(), args[0].clone(), *op, c));
    }
    parse_neg_sum_logs_const(l, r, *op, var)
}

fn parse_neg_sum_logs_const(
    l: &Expr,
    r: &Expr,
    op: RelOp,
    var: &SymbolId,
) -> Option<(Expr, Expr, RelOp, i64)> {
    if as_i64(r) != Some(0) {
        return None;
    }
    let Expr::Add(ts) = l else { return None };
    if ts.len() != 3 {
        return None;
    }
    let (mut const_val, mut base, mut prods) = (None, None, Vec::new());
    for t in ts {
        if let Some(c) = as_i64(t) {
            const_val = Some(c);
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
    let (c, b) = (const_val?, base?);
    if prods.len() == 2 && !b.free_symbols().contains(var) {
        return Some((b, Expr::mul(prods), flip_op(op), c));
    }
    None
}

fn arg_range_in_param(
    arg: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(ArgLo, Option<UniPoly>)> {
    if let Some((lo, hi)) = trig_arg_range(arg, var, param) {
        return Some((ArgLo::Poly(lo), hi));
    }
    if let Some(k) = match_x2_plus_abs_param(arg, var, param) {
        return Some((ArgLo::AbsScale(k), None));
    }
    if let Ok(Some(mp)) = MultiPoly::from_expr(arg)
        && mp.degree_in(var) == 2
    {
        let cs = mp.coeffs_in(var);
        let a = mp_to_uni(cs.get(&2)?, param)?;
        let b = mp_to_uni(cs.get(&1).unwrap_or(&MultiPoly::zero()), param)?;
        let c = mp_to_uni(cs.get(&0).unwrap_or(&MultiPoly::zero()), param)?;
        if a.degree() == Some(0) && a.coeff(0).is_positive() {
            let fa = a.coeff(0).checked_mul(&Rat::from_i64(4)).ok()?;
            let min_u = c
                .checked_scale(&fa)
                .ok()?
                .checked_sub(&b.checked_mul(&b).ok()?)
                .ok()?
                .checked_scale(&fa.checked_recip().ok()?)
                .ok()?;
            return Some((ArgLo::Poly(min_u), None));
        }
    }
    None
}

/// Matches `c2*x^2 + k*|a|` with `c2 > 0, k > 0`.
fn match_x2_plus_abs_param(arg: &Expr, var: &SymbolId, param: &SymbolId) -> Option<Rat> {
    let Expr::Add(ts) = arg else { return None };
    if ts.len() != 2 {
        return None;
    }
    let abs_a = Expr::func(FuncKind::Abs, vec![Expr::Symbol(param.clone())]);
    let (mut x2_pos, mut abs_k) = (false, None);
    for t in ts {
        if let Ok(Some(u)) = UniPoly::from_expr(t, var)
            && u.degree() == Some(2)
            && u.coeff(1).is_zero()
            && u.coeff(0).is_zero()
            && u.coeff(2).is_positive()
        {
            x2_pos = true;
        } else if *t == abs_a {
            abs_k = Some(Rat::one());
        } else if let Expr::Mul(fs) = t
            && fs.len() == 2
        {
            match (as_rat(&fs[0]), &fs[1], &fs[0], as_rat(&fs[1])) {
                (Some(r), e, _, _) | (_, _, e, Some(r)) if *e == abs_a && r.is_positive() => {
                    abs_k = Some(r);
                }
                _ => return None,
            }
        } else {
            return None;
        }
    }
    x2_pos.then_some(abs_k).flatten()
}

fn trig_arg_range(
    arg: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, Option<UniPoly>)> {
    let sin_x = Expr::func(FuncKind::Sin, vec![Expr::Symbol(var.clone())]);
    let cos_x = Expr::func(FuncKind::Cos, vec![Expr::Symbol(var.clone())]);
    if let Expr::Mul(fs) = arg
        && fs.len() == 2
    {
        let (p_side, t_side) = if !fs[0].free_symbols().contains(var) {
            (&fs[0], &fs[1])
        } else if !fs[1].free_symbols().contains(var) {
            (&fs[1], &fs[0])
        } else {
            return None;
        };
        if let Ok(Some(p_u)) = UniPoly::from_expr(p_side, param)
            && let Some((lo_c, hi_c)) = pure_trig_const_range(t_side, &sin_x, &cos_x)
            && lo_c.is_positive()
        {
            return Some((
                p_u.checked_scale(&lo_c).ok()?,
                Some(p_u.checked_scale(&hi_c).ok()?),
            ));
        }
    }
    trig_linear_shift_range(arg, var, param, &sin_x, &cos_x)
}

fn trig_linear_shift_range(
    arg: &Expr,
    var: &SymbolId,
    param: &SymbolId,
    sin_x: &Expr,
    cos_x: &Expr,
) -> Option<(UniPoly, Option<UniPoly>)> {
    let (scale, inner) = strip_pos_scale(arg)?;
    let Expr::Add(terms) = inner else { return None };
    let (mut sin_c, mut cos_sq, mut rest_terms) = (Rat::zero(), Rat::zero(), Vec::new());
    for t in terms {
        if t == sin_x {
            sin_c = sin_c.checked_add(&Rat::one()).ok()?;
        } else if let Some(s) = match_sqrt3_cos(t, cos_x) {
            cos_sq = cos_sq.checked_add(&s).ok()?;
        } else if !t.free_symbols().contains(var) {
            rest_terms.push(t.clone());
        } else {
            return None;
        }
    }
    let s2 = sin_c.checked_mul(&sin_c).ok()?;
    let amp = s2.checked_add(&cos_sq).ok()?.checked_exact_sqrt().ok()??;
    if amp.is_zero() {
        return None;
    }
    let rest_e = match rest_terms.len() {
        0 => Expr::int(0),
        1 => rest_terms.remove(0),
        _ => Expr::add(rest_terms),
    };
    let rest_u = UniPoly::from_expr(&rest_e, param).ok()??;
    let amp_u = UniPoly::constant(amp);
    let lo = rest_u.checked_sub(&amp_u).ok()?;
    let hi = rest_u.checked_add(&amp_u).ok()?;
    Some((
        lo.checked_scale(&scale).ok()?,
        Some(hi.checked_scale(&scale).ok()?),
    ))
}

fn strip_pos_scale(arg: &Expr) -> Option<(Rat, &Expr)> {
    match arg {
        Expr::Mul(fs) if fs.len() == 2 => match (as_rat(&fs[0]), &fs[1], &fs[0], as_rat(&fs[1])) {
            (Some(r), e, _, _) | (_, _, e, Some(r)) if r.is_positive() => Some((r, e)),
            _ => None,
        },
        e => Some((Rat::one(), e)),
    }
}

fn pure_trig_const_range(e: &Expr, sin_x: &Expr, cos_x: &Expr) -> Option<(Rat, Rat)> {
    let Expr::Add(ts) = e else { return None };
    if ts.len() != 2 {
        return None;
    }
    let (c, t) = match (as_rat(&ts[0]), &ts[1], &ts[0], as_rat(&ts[1])) {
        (Some(r), x, _, _) | (_, _, x, Some(r)) => (r, x),
        _ => return None,
    };
    if t != sin_x && t != cos_x {
        return None;
    }
    Some((
        c.checked_sub(&Rat::one()).ok()?,
        c.checked_add(&Rat::one()).ok()?,
    ))
}

fn match_sqrt3_cos(t: &Expr, cos_x: &Expr) -> Option<Rat> {
    let Expr::Mul(fs) = t else { return None };
    if !fs.contains(cos_x) {
        return None;
    }
    let mut coeff_sq = Rat::one();
    for f in fs {
        if f == cos_x {
            continue;
        }
        if let Some(r) = as_rat(f) {
            coeff_sq = coeff_sq.checked_mul(&r.checked_mul(&r).ok()?).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, args) = f
            && args.len() == 1
            && let Some(r) = as_rat(&args[0])
            && r.is_positive()
        {
            coeff_sq = coeff_sq.checked_mul(&r).ok()?;
        } else {
            return None;
        }
    }
    Some(coeff_sq)
}

pub(super) use super::v43_param_ext_util::replace_exact;
