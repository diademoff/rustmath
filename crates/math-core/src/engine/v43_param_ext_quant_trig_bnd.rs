//! Family D3 (bounded trig `forall` Part 1): Double-angle abs bounds and
//! `sin^6 + cos^6` inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, Interval, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::v43_param_ext_build::assemble_intervals;
use super::v43_param_ext_util::{
    as_rat, certified_uni_roots, diff_expr, func_call_args, rel_holds, sort_surds,
    surd_cell_samples,
};

pub(super) fn try_bounded_trig_forall(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    try_double_angle_abs_forall(input, tv)
        .or_else(|| try_sin6_cos6_forall(input, tv))
        .or_else(|| super::v43_param_ext_quant_trig_lin::try_trig_lin_forall(input, tv))
}

pub(super) fn unwrap_forall_x(input: &Expr) -> Option<(SymbolId, &Expr)> {
    if let Some([e1, e2]) = func_call_args(input, "eval_where", 2) {
        if let Expr::Symbol(s) = e1
            && let Some(rest) = s.as_str().strip_prefix("forall ")
        {
            return Some((SymbolId::new(rest.trim()), e2));
        }
        if let Expr::Mul(xs) = e1
            && xs.len() == 2
            && xs[0] == Expr::sym("forall")
            && let Expr::Symbol(x) = &xs[1]
        {
            return Some((x.clone(), e2));
        }
    }
    let [binder, body] = func_call_args(input, "forall_rel", 2)? else {
        return None;
    };
    let x = match binder {
        Expr::Symbol(s) => s.clone(),
        other => match func_call_args(other, "set_in", 2)? {
            [Expr::Symbol(s), r] if func_call_args(r, "set_R", 1).is_some() => s.clone(),
            _ => return None,
        },
    };
    Some((x, body))
}

fn try_double_angle_abs_forall(
    input: &Expr,
    tv: Option<&SymbolId>,
) -> Option<(SymbolId, Vec<Interval>)> {
    let (var, body) = unwrap_forall_x(input)?;
    let Expr::Rel(op @ (RelOp::Le | RelOp::Lt), l, r) = body else {
        return None;
    };
    let Expr::Func(FuncKind::Abs, a_args) = l.as_ref() else {
        return None;
    };
    let [inside] = a_args.as_slice() else {
        return None;
    };
    let m_val = as_rat(r)?;
    if m_val.is_negative() {
        return None;
    }
    let mut syms = inside.free_symbols();
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    if tv.is_some_and(|t| t != &param) {
        return None;
    }
    let (c0, c1, c2) = extract_double_angle_coeffs(inside, &var, &param)?;
    Some((param, solve_double_angle_bound(&c0, &c1, &c2, &m_val, *op)?))
}

fn solve_double_angle_bound(
    c0: &UniPoly,
    c1: &UniPoly,
    c2: &UniPoly,
    m_val: &Rat,
    op: RelOp,
) -> Option<Vec<Interval>> {
    let m_u = UniPoly::constant(m_val.clone());
    let c12_sq = c1
        .checked_mul(c1)
        .ok()?
        .checked_add(&c2.checked_mul(c2).ok()?)
        .ok()?;
    let (gp, gn) = (m_u.checked_sub(c0).ok()?, m_u.checked_add(c0).ok()?);
    let mut crit = Vec::new();
    for cp in [
        c0.clone(),
        gp.clone(),
        gn.clone(),
        gp.checked_mul(&gp).ok()?.checked_sub(&c12_sq).ok()?,
        gn.checked_mul(&gn).ok()?.checked_sub(&c12_sq).ok()?,
    ] {
        crit.extend(certified_uni_roots(&cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let m_s = QuadSurd::from_rat(m_val);
    let check = |pv: &QuadSurd| -> Option<bool> {
        let v0 = c0.eval_surd(pv).ok()?;
        let av0 = if v0.sign_real().ok()? == Ordering::Less {
            QuadSurd::from_rat(&Rat::zero()).checked_sub(&v0).ok()?
        } else {
            v0
        };
        let gap = m_s.checked_sub(&av0).ok()?;
        let gs = gap.sign_real().ok()?;
        if gs == Ordering::Less || (op == RelOp::Lt && gs == Ordering::Equal) {
            return Some(false);
        }
        Some(rel_holds(
            op,
            c12_sq
                .eval_surd(pv)
                .ok()?
                .cmp_real(&gap.checked_mul(&gap).ok()?)
                .ok()?,
        ))
    };
    let open_h = probes.iter().map(check).collect::<Option<Vec<_>>>()?;
    let pt_h = crit.iter().map(check).collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn extract_double_angle_coeffs(
    expr: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (ss, cs) = (SymbolId::new("__dsin"), SymbolId::new("__dcos"));
    let sw = replace_trig_sc(expr, var, &ss, &cs);
    if sw.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&sw).ok()??;
    let (mut a, mut b, mut c, mut d) = (
        UniPoly::zero(),
        UniPoly::zero(),
        UniPoly::zero(),
        UniPoly::zero(),
    );
    for (mon, coeff) in mp.terms() {
        let (ds, dc, dp) = (
            mon.get(&ss).copied().unwrap_or(0),
            mon.get(&cs).copied().unwrap_or(0),
            mon.get(param).copied().unwrap_or(0),
        );
        if mon.len() > usize::from(ds > 0) + usize::from(dc > 0) + usize::from(dp > 0) {
            return None;
        }
        let mut pv = vec![Rat::zero(); dp as usize + 1];
        pv[dp as usize] = coeff.clone();
        let term = UniPoly::from_coeffs(pv).ok()?;
        match (ds, dc) {
            (2, 0) => a = a.checked_add(&term).ok()?,
            (1, 1) => b = b.checked_add(&term).ok()?,
            (0, 2) => c = c.checked_add(&term).ok()?,
            (0, 0) => d = d.checked_add(&term).ok()?,
            _ => return None,
        }
    }
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    Some((
        a.checked_add(&c)
            .ok()?
            .checked_scale(&half)
            .ok()?
            .checked_add(&d)
            .ok()?,
        b.checked_scale(&half).ok()?,
        c.checked_sub(&a).ok()?.checked_scale(&half).ok()?,
    ))
}

pub(super) fn replace_trig_sc(expr: &Expr, var: &SymbolId, ss: &SymbolId, cs: &SymbolId) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sin, a) if a.as_slice() == [Expr::Symbol(var.clone())] => {
            Expr::Symbol(ss.clone())
        }
        Expr::Func(FuncKind::Cos, a) if a.as_slice() == [Expr::Symbol(var.clone())] => {
            Expr::Symbol(cs.clone())
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| replace_trig_sc(x, var, ss, cs)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| replace_trig_sc(x, var, ss, cs)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            replace_trig_sc(b, var, ss, cs),
            replace_trig_sc(e, var, ss, cs),
        ),
        _ => expr.clone(),
    }
}

fn try_sin6_cos6_forall(input: &Expr, tv: Option<&SymbolId>) -> Option<(SymbolId, Vec<Interval>)> {
    let (var, body) = unwrap_forall_x(input)?;
    let Expr::Rel(op, l, r) = body else {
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
    let (c2, c1, c0) = extract_sin6_cos6_quad(&diff, &var, &param)?;
    Some((param, solve_quad_forall_on_unit_iv(&c2, &c1, &c0, *op)?))
}

fn extract_sin6_cos6_quad(
    diff: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (ss, cs) = (SymbolId::new("__s6"), SymbolId::new("__c6"));
    let sw = replace_trig_sc(diff, var, &ss, &cs);
    if sw.free_symbols().contains(var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&sw).ok()??;
    let s6_c6 = MultiPoly::var(ss.clone())
        .checked_pow(6)
        .ok()?
        .checked_add(&MultiPoly::var(cs.clone()).checked_pow(6).ok()?)
        .ok()?;
    let rem = mp.checked_sub(&s6_c6).ok()?;
    let mut c2 = UniPoly::constant(Rat::new(Int::from_i64(-3), Int::from_i64(4)).ok()?);
    let (mut c1, mut c0) = (UniPoly::zero(), UniPoly::one());
    let (half, quarter) = (
        Rat::new(Int::one(), Int::from_i64(2)).ok()?,
        Rat::new(Int::one(), Int::from_i64(4)).ok()?,
    );
    for (mon, coeff) in rem.terms() {
        let (ds, dc, dp) = (
            mon.get(&ss).copied().unwrap_or(0),
            mon.get(&cs).copied().unwrap_or(0),
            mon.get(param).copied().unwrap_or(0),
        );
        if mon.len() > usize::from(ds > 0) + usize::from(dc > 0) + usize::from(dp > 0) {
            return None;
        }
        let mut pv = vec![Rat::zero(); dp as usize + 1];
        pv[dp as usize] = coeff.clone();
        let term = UniPoly::from_coeffs(pv).ok()?;
        match (ds, dc) {
            (1, 1) => c1 = c1.checked_add(&term.checked_scale(&half).ok()?).ok()?,
            (0, 0) => c0 = c0.checked_add(&term).ok()?,
            (2, 2) => c2 = c2.checked_add(&term.checked_scale(&quarter).ok()?).ok()?,
            _ => return None,
        }
    }
    Some((c2, c1, c0))
}

fn solve_quad_forall_on_unit_iv(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    op: RelOp,
) -> Option<Vec<Interval>> {
    let fm1 = c2.checked_sub(c1).ok()?.checked_add(c0).ok()?;
    let fp1 = c2.checked_add(c1).ok()?.checked_add(c0).ok()?;
    let disc = c1
        .checked_mul(c1)
        .ok()?
        .checked_sub(
            &c2.checked_mul(c0)
                .ok()?
                .checked_scale(&Rat::from_i64(4))
                .ok()?,
        )
        .ok()?;
    let mut crit = Vec::new();
    for cp in [c2, &fm1, &fp1, &disc] {
        crit.extend(certified_uni_roots(cp)?);
    }
    let crit = sort_surds(crit)?;
    let probes = surd_cell_samples(&crit)?;
    let open_h = probes
        .iter()
        .map(|pv| quad_holds_on_unit_at(c2, c1, c0, op, pv))
        .collect::<Option<Vec<_>>>()?;
    let pt_h = crit
        .iter()
        .map(|pv| quad_holds_on_unit_at(c2, c1, c0, op, pv))
        .collect::<Option<Vec<_>>>()?;
    assemble_intervals(&crit, &open_h, &pt_h)
}

fn quad_holds_on_unit_at(
    c2: &UniPoly,
    c1: &UniPoly,
    c0: &UniPoly,
    op: RelOp,
    pv: &QuadSurd,
) -> Option<bool> {
    let (a, b, c) = (
        c2.eval_surd(pv).ok()?,
        c1.eval_surd(pv).ok()?,
        c0.eval_surd(pv).ok()?,
    );
    let ev = |u: &QuadSurd| {
        a.checked_mul(&u.checked_mul(u).ok()?)
            .ok()?
            .checked_add(&b.checked_mul(u).ok()?)
            .ok()?
            .checked_add(&c)
            .ok()
    };
    let (m1, p1) = (
        QuadSurd::from_rat(&Rat::from_i64(-1)),
        QuadSurd::from_rat(&Rat::one()),
    );
    let mut pts = vec![m1.clone(), p1.clone()];
    if !a.is_zero() {
        let two_a = a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?;
        let v = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&b)
            .ok()?
            .checked_div(&two_a)
            .ok()?;
        if v.cmp_real(&m1).ok()? != Ordering::Less && v.cmp_real(&p1).ok()? != Ordering::Greater {
            pts.push(v);
        }
    }
    Some(pts.iter().all(|u| {
        ev(u)
            .and_then(|v| v.sign_real().ok())
            .is_some_and(|ord| rel_holds(op, ord))
    }))
}
