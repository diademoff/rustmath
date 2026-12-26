//! Independent TCB evaluation of trigonometric target expressions
//! (multiple-angle, half-angle, angle-shift, and `compare_real`) for Case F.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::super::super::super::{compare_verify, trig_equiv_angles};
use super::super::super::{
    as_small_rat_tcb, eval_const_tcb, half_rat_tcb, map_vec, pi_multiple_rat_tcb,
    quad_surd_const_tcb, rat_to_expr_tcb,
};
use super::TrigStateTcb;

/// Independently evaluates a trig target expression under a certified `(sin, cos)` state.
pub(super) fn eval_trig_tcb(
    expr: &Expr,
    st: &TrigStateTcb,
    var: &SymbolId,
    scale_k: &Rat,
    depth: usize,
) -> Option<Expr> {
    if depth > 32 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } => eval_trig_call_tcb(name, args, st, var, scale_k, next),
        Expr::Func(k, args) if is_trig_kind(*k) && args.len() == 1 => {
            eval_single_trig_tcb(*k, &args[0], st, var, scale_k)
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let inner = eval_trig_tcb(&args[0], st, var, scale_k, next)?;
            Some(eval_const_tcb(&Expr::func(FuncKind::Abs, vec![inner])))
        }
        Expr::Add(xs) => map_vec(xs, |x| eval_trig_tcb(x, st, var, scale_k, next))
            .map(|v| eval_const_tcb(&Expr::add(v))),
        Expr::Mul(xs) => map_vec(xs, |x| eval_trig_tcb(x, st, var, scale_k, next))
            .map(|v| eval_const_tcb(&Expr::mul(v))),
        Expr::Pow(b, e) => {
            let nb = eval_trig_tcb(b, st, var, scale_k, next)?;
            let ne = eval_trig_tcb(e, st, var, scale_k, next)?;
            Some(eval_const_tcb(&Expr::pow(nb, ne)))
        }
        other if other.free_symbols().is_empty() => Some(eval_const_tcb(other)),
        _ => None,
    }
}

fn eval_trig_call_tcb(
    name: &SymbolId,
    args: &[Expr],
    st: &TrigStateTcb,
    var: &SymbolId,
    scale_k: &Rat,
    next: usize,
) -> Option<Expr> {
    if name.as_str() == "tuple_expr" {
        return map_vec(args, |a| eval_trig_tcb(a, st, var, scale_k, next))
            .map(|v| Expr::func_call(name.clone(), 0, v));
    }
    if matches!(name.as_str(), "compare" | "compare_real") && args.len() == 2 {
        let a = eval_trig_tcb(&args[0], st, var, scale_k, next)?;
        let b = eval_trig_tcb(&args[1], st, var, scale_k, next)?;
        let ord = compare_verify::prove_real_ordering(&a, &b, 0)?;
        let op = match ord {
            Ordering::Less => RelOp::Lt,
            Ordering::Equal => RelOp::Eq,
            Ordering::Greater => RelOp::Gt,
        };
        return Some(Expr::rel(op, a, b));
    }
    None
}

fn eval_single_trig_tcb(
    kind: FuncKind,
    arg: &Expr,
    st: &TrigStateTcb,
    var: &SymbolId,
    scale_k: &Rat,
) -> Option<Expr> {
    let (off_pi, coeff_var) = parse_pi_linear_tcb(arg, var)?;
    let ratio = coeff_var.checked_div(scale_k).ok()?;
    let (sp, cp) = if ratio == half_rat_tcb(1)? {
        if kind == FuncKind::Tan && off_pi.is_zero() {
            return eval_half_tan_tcb(st);
        }
        eval_half_sc_tcb(st)?
    } else if ratio.is_integer()
        && let Some(m) = ratio.numer().to_i64()
        && m.unsigned_abs() <= 8
    {
        let (ms, mc) = mult_sc_tcb(&st.sin, &st.cos, m)?;
        (ms.to_expr(), mc.to_expr())
    } else {
        return None;
    };
    let (sv, cv) = shift_pi_tcb(&off_pi, sp, cp)?;
    combine_kind_tcb(kind, sv, cv)
}

fn shift_pi_tcb(off_pi: &Rat, sp: Expr, cp: Expr) -> Option<(Expr, Expr)> {
    if off_pi.is_zero() {
        return Some((sp, cp));
    }
    let ang = if off_pi.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_to_expr_tcb(off_pi), Expr::constant(MathConst::Pi)])
    };
    let so = trig_equiv_angles::special_value(FuncKind::Sin, &ang)?;
    let co = trig_equiv_angles::special_value(FuncKind::Cos, &ang)?;
    let st = eval_const_tcb(&Expr::add(vec![
        Expr::mul(vec![so.clone(), cp.clone()]),
        Expr::mul(vec![co.clone(), sp.clone()]),
    ]));
    let ct = eval_const_tcb(&Expr::add(vec![
        Expr::mul(vec![co, cp]),
        Expr::mul(vec![Expr::int(-1), so, sp]),
    ]));
    Some((st, ct))
}

fn eval_half_tan_tcb(st: &TrigStateTcb) -> Option<Expr> {
    let one = QuadSurd::from_rat(&Rat::one());
    if !st.sin.is_zero() {
        return Some(
            one.checked_sub(&st.cos)
                .ok()?
                .checked_div(&st.sin)
                .ok()?
                .to_expr(),
        );
    }
    let den = one.checked_add(&st.cos).ok()?;
    (!den.is_zero())
        .then(|| st.sin.checked_div(&den).ok().map(|v| v.to_expr()))
        .flatten()
}

fn eval_half_sc_tcb(st: &TrigStateTcb) -> Option<(Expr, Expr)> {
    let (hs_sgn, hc_sgn) = (st.half_sin?, st.half_cos?);
    if !st.cos.b().is_zero() {
        return None;
    }
    let two = Rat::from_i64(2);
    let s2 = Rat::one()
        .checked_sub(st.cos.a())
        .ok()?
        .checked_div(&two)
        .ok()?;
    let c2 = Rat::one()
        .checked_add(st.cos.a())
        .ok()?
        .checked_div(&two)
        .ok()?;
    let mut hs = QuadSurd::from_sqrt_rat(&s2).ok()?;
    let mut hc = QuadSurd::from_sqrt_rat(&c2).ok()?;
    let neg = QuadSurd::from_rat(&Rat::from_i64(-1));
    if hs_sgn < 0 {
        hs = hs.checked_mul(&neg).ok()?;
    }
    if hc_sgn < 0 {
        hc = hc.checked_mul(&neg).ok()?;
    }
    Some((hs.to_expr(), hc.to_expr()))
}

fn mult_sc_tcb(s: &QuadSurd, c: &QuadSurd, m: i64) -> Option<(QuadSurd, QuadSurd)> {
    let (mut cs, mut cc) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
    );
    let neg = QuadSurd::from_rat(&Rat::from_i64(-1));
    let step_s = if m < 0 {
        s.checked_mul(&neg).ok()?
    } else {
        s.clone()
    };
    for _ in 0..m.unsigned_abs() {
        let ns = cs
            .checked_mul(c)
            .ok()?
            .checked_add(&cc.checked_mul(&step_s).ok()?)
            .ok()?;
        let nc = cc
            .checked_mul(c)
            .ok()?
            .checked_sub(&cs.checked_mul(&step_s).ok()?)
            .ok()?;
        cs = ns;
        cc = nc;
    }
    Some((cs, cc))
}

fn combine_kind_tcb(kind: FuncKind, sv: Expr, cv: Expr) -> Option<Expr> {
    if let (Some(s), Some(c)) = (quad_surd_const_tcb(&sv), quad_surd_const_tcb(&cv)) {
        let one = QuadSurd::from_rat(&Rat::one());
        return match kind {
            FuncKind::Sin => Some(s.to_expr()),
            FuncKind::Cos => Some(c.to_expr()),
            FuncKind::Tan if !c.is_zero() => Some(s.checked_div(&c).ok()?.to_expr()),
            FuncKind::Cot if !s.is_zero() => Some(c.checked_div(&s).ok()?.to_expr()),
            FuncKind::Sec if !c.is_zero() => Some(one.checked_div(&c).ok()?.to_expr()),
            FuncKind::Csc if !s.is_zero() => Some(one.checked_div(&s).ok()?.to_expr()),
            _ => None,
        };
    }
    let raw = match kind {
        FuncKind::Sin => sv,
        FuncKind::Cos => cv,
        FuncKind::Tan => Expr::mul(vec![sv, Expr::pow(cv, Expr::int(-1))]),
        FuncKind::Cot => Expr::mul(vec![cv, Expr::pow(sv, Expr::int(-1))]),
        FuncKind::Sec => Expr::pow(cv, Expr::int(-1)),
        FuncKind::Csc => Expr::pow(sv, Expr::int(-1)),
        _ => return None,
    };
    Some(eval_const_tcb(&raw))
}

pub(super) fn extract_scaled_var_tcb(expr: &Expr) -> Option<(SymbolId, Rat)> {
    match expr {
        Expr::Symbol(s) => Some((s.clone(), Rat::one())),
        Expr::Mul(xs) => {
            let (mut var, mut k) = (None, Rat::one());
            for x in xs {
                if let Some((v, vk)) = extract_scaled_var_tcb(x) {
                    if var.replace(v).is_some() {
                        return None;
                    }
                    k = k.checked_mul(&vk).ok()?;
                } else {
                    k = k.checked_mul(&as_small_rat_tcb(x)?).ok()?;
                }
            }
            var.map(|v| (v, k))
        }
        _ => None,
    }
}

fn parse_pi_linear_tcb(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut off, mut coeff) = (Rat::zero(), Rat::zero());
    accum_pi_lin_tcb(expr, var, &mut off, &mut coeff)?;
    Some((off, coeff))
}

fn accum_pi_lin_tcb(expr: &Expr, var: &SymbolId, off: &mut Rat, coeff: &mut Rat) -> Option<()> {
    if let Expr::Add(xs) = expr {
        for x in xs {
            accum_pi_lin_tcb(x, var, off, coeff)?;
        }
        return Some(());
    }
    if let Some((v, k)) = extract_scaled_var_tcb(expr) {
        if &v != var {
            return None;
        }
        *coeff = coeff.checked_add(&k).ok()?;
        return Some(());
    }
    *off = off.checked_add(&pi_multiple_rat_tcb(expr)?).ok()?;
    Some(())
}

fn is_trig_kind(k: FuncKind) -> bool {
    matches!(
        k,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    )
}
