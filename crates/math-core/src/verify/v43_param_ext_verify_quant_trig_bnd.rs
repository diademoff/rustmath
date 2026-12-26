//! Independent verifier for Family D3 Part 2c: double-angle abs bounds and
//! `sin^6 + cos^6` `forall x` inequalities.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Confidence, Expr, FuncKind, RelOp, Step, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

use super::super::interval_roots::compare_surds;
use super::super::obligations::VerificationContext;
use super::v43_param_ext_verify_match::verify_param_oracle;
use super::v43_param_ext_verify_util::{v_as_rat, v_diff_expr, v_func_args, v_rel_holds};

pub(super) fn verify_bounded_trig(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    verify_double_angle_abs(ctx, step)
        .or_else(|| verify_sin6_cos6(ctx, step))
        .or_else(|| super::v43_param_ext_verify_quant_trig_lin::verify_trig_lin(ctx, step))
}

pub(super) fn v_unwrap_forall_x(input: &Expr) -> Option<(SymbolId, &Expr)> {
    if let Some([e1, e2]) = v_func_args(input, "eval_where", 2) {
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
    let [b, body] = v_func_args(input, "forall_rel", 2)? else {
        return None;
    };
    let x = match b {
        Expr::Symbol(s) => s.clone(),
        other => match v_func_args(other, "set_in", 2)? {
            [Expr::Symbol(s), r] if v_func_args(r, "set_R", 1).is_some() => s.clone(),
            _ => return None,
        },
    };
    Some((x, body))
}

fn verify_double_angle_abs(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, op, mv, c0, c1, c2) = parse_double_angle_abs(ctx.original_problem)?;
    let mu = UniPoly::constant(mv.clone());
    let c12 = c1
        .checked_mul(&c1)
        .ok()?
        .checked_add(&c2.checked_mul(&c2).ok()?)
        .ok()?;
    let (gp, gn) = (mu.checked_sub(&c0).ok()?, mu.checked_add(&c0).ok()?);
    let crit_polys = vec![
        c0.clone(),
        gp.clone(),
        gn.clone(),
        gp.checked_mul(&gp).ok()?.checked_sub(&c12).ok()?,
        gn.checked_mul(&gn).ok()?.checked_sub(&c12).ok()?,
    ];
    let ms = QuadSurd::from_rat(&mv);
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| {
            let v0 = c0.eval_surd(pv).ok()?;
            let av0 = if v0.sign_real().ok()? == Ordering::Less {
                QuadSurd::from_rat(&Rat::zero()).checked_sub(&v0).ok()?
            } else {
                v0
            };
            let gap = ms.checked_sub(&av0).ok()?;
            let gs = gap.sign_real().ok()?;
            if gs == Ordering::Less || (op == RelOp::Lt && gs == Ordering::Equal) {
                return Some(false);
            }
            Some(v_rel_holds(
                op,
                compare_surds(&c12.eval_surd(pv).ok()?, &gap.checked_mul(&gap).ok()?)?,
            ))
        },
    ))
}

fn parse_double_angle_abs(
    problem: &Expr,
) -> Option<(SymbolId, RelOp, Rat, UniPoly, UniPoly, UniPoly)> {
    let (var, body) = v_unwrap_forall_x(problem)?;
    let Expr::Rel(op @ (RelOp::Le | RelOp::Lt), l, r) = body else {
        return None;
    };
    let Expr::Func(FuncKind::Abs, aa) = l.as_ref() else {
        return None;
    };
    let [inside] = aa.as_slice() else { return None };
    let mv = v_as_rat(r)?;
    if mv.is_negative() {
        return None;
    }
    let mut syms = inside.free_symbols();
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (c0, c1, c2) = v_double_angle_coeffs(inside, &var, &param)?;
    Some((param, *op, mv, c0, c1, c2))
}

fn v_double_angle_coeffs(
    e: &Expr,
    var: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let (ss, cs) = (SymbolId::new("__vds"), SymbolId::new("__vdc"));
    let sw = v_rep_sc(e, var, &ss, &cs);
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
        let t = UniPoly::from_coeffs(pv).ok()?;
        match (ds, dc) {
            (2, 0) => a = a.checked_add(&t).ok()?,
            (1, 1) => b = b.checked_add(&t).ok()?,
            (0, 2) => c = c.checked_add(&t).ok()?,
            (0, 0) => d = d.checked_add(&t).ok()?,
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

pub(super) fn v_rep_sc(e: &Expr, var: &SymbolId, ss: &SymbolId, cs: &SymbolId) -> Expr {
    match e {
        Expr::Func(FuncKind::Sin, a) if a.as_slice() == [Expr::Symbol(var.clone())] => {
            Expr::Symbol(ss.clone())
        }
        Expr::Func(FuncKind::Cos, a) if a.as_slice() == [Expr::Symbol(var.clone())] => {
            Expr::Symbol(cs.clone())
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|i| v_rep_sc(i, var, ss, cs)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|i| v_rep_sc(i, var, ss, cs)).collect()),
        Expr::Pow(b, p) => Expr::pow(v_rep_sc(b, var, ss, cs), v_rep_sc(p, var, ss, cs)),
        _ => e.clone(),
    }
}

fn verify_sin6_cos6(
    ctx: &VerificationContext<'_>,
    step: &Step,
) -> Option<Result<Confidence, VerifyFailure>> {
    let (param, op, c2, c1, c0) = parse_sin6_cos6(ctx.original_problem)?;
    let crit_polys = vec![
        c2.clone(),
        c2.checked_sub(&c1).ok()?.checked_add(&c0).ok()?,
        c2.checked_add(&c1).ok()?.checked_add(&c0).ok()?,
        c1.checked_mul(&c1)
            .ok()?
            .checked_sub(
                &c2.checked_mul(&c0)
                    .ok()?
                    .checked_scale(&Rat::from_i64(4))
                    .ok()?,
            )
            .ok()?,
    ];
    Some(verify_param_oracle(
        ctx,
        step,
        &param,
        false,
        &crit_polys,
        &[],
        |pv| v_quad_holds_unit_interval(&c2, &c1, &c0, op, pv),
    ))
}

fn parse_sin6_cos6(problem: &Expr) -> Option<(SymbolId, RelOp, UniPoly, UniPoly, UniPoly)> {
    let (var, body) = v_unwrap_forall_x(problem)?;
    let Expr::Rel(op, l, r) = body else {
        return None;
    };
    let diff = v_diff_expr(l, r);
    let mut syms = diff.free_symbols();
    syms.remove(&var);
    if syms.len() != 1 {
        return None;
    }
    let param = syms.into_iter().next()?;
    let (ss, cs) = (SymbolId::new("__vs6"), SymbolId::new("__vc6"));
    let sw = v_rep_sc(&diff, &var, &ss, &cs);
    if sw.free_symbols().contains(&var) {
        return None;
    }
    let mp = MultiPoly::from_expr(&sw).ok()??;
    let rem = mp
        .checked_sub(
            &MultiPoly::var(ss.clone())
                .checked_pow(6)
                .ok()?
                .checked_add(&MultiPoly::var(cs.clone()).checked_pow(6).ok()?)
                .ok()?,
        )
        .ok()?;
    let (c2, c1, c0) = extract_sin2x_quad_coeffs(&rem, &ss, &cs, &param)?;
    Some((param, *op, c2, c1, c0))
}

fn extract_sin2x_quad_coeffs(
    rem: &MultiPoly,
    ss: &SymbolId,
    cs: &SymbolId,
    param: &SymbolId,
) -> Option<(UniPoly, UniPoly, UniPoly)> {
    let mut c2 = UniPoly::constant(Rat::new(Int::from_i64(-3), Int::from_i64(4)).ok()?);
    let (mut c1, mut c0) = (UniPoly::zero(), UniPoly::one());
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let quarter = Rat::new(Int::one(), Int::from_i64(4)).ok()?;
    for (mon, coeff) in rem.terms() {
        let (ds, dc, dp) = (
            mon.get(ss).copied().unwrap_or(0),
            mon.get(cs).copied().unwrap_or(0),
            mon.get(param).copied().unwrap_or(0),
        );
        if mon.len() > usize::from(ds > 0) + usize::from(dc > 0) + usize::from(dp > 0) {
            return None;
        }
        let mut pv = vec![Rat::zero(); dp as usize + 1];
        pv[dp as usize] = coeff.clone();
        let t = UniPoly::from_coeffs(pv).ok()?;
        match (ds, dc) {
            (1, 1) => c1 = c1.checked_add(&t.checked_scale(&half).ok()?).ok()?,
            (0, 0) => c0 = c0.checked_add(&t).ok()?,
            (2, 2) => c2 = c2.checked_add(&t.checked_scale(&quarter).ok()?).ok()?,
            _ => return None,
        }
    }
    Some((c2, c1, c0))
}

fn v_quad_holds_unit_interval(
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
        let v = QuadSurd::from_rat(&Rat::zero())
            .checked_sub(&b)
            .ok()?
            .checked_div(&a.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(2))).ok()?)
            .ok()?;
        if compare_surds(&v, &m1)? != Ordering::Less && compare_surds(&v, &p1)? != Ordering::Greater
        {
            pts.push(v);
        }
    }
    Some(pts.iter().all(|u| {
        ev(u)
            .and_then(|v| v.sign_real().ok())
            .is_some_and(|ord| v_rel_holds(op, ord))
    }))
}
