//! Trigonometric target evaluation (multiple-angle, half-angle, angle-shift,
//! and `compare_real` inside `tuple_expr`) for `eval_where_v43_trig`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::verify::compare_verify;

use super::super::super::super::deriv_eval_v43::eval_closed_with_abs;
use super::super::super::super::poly_extract::rat_expr;
use super::super::super::as_exact_rat;
use super::{TrigState, half_rat};

/// Recursively evaluates a trig target expression under a certified `(sin, cos)` state.
pub(super) fn eval_trig_target(
    expr: &Expr,
    state: &TrigState,
    var: &SymbolId,
    scale_k: &Rat,
    depth: usize,
) -> Result<Option<Expr>, Unsupported> {
    if depth > 32 {
        return Ok(None);
    }
    let next = depth + 1;
    match expr {
        Expr::FuncCall {
            name,
            order: 0,
            args,
        } => eval_trig_func_call(name, args, state, var, scale_k, next),
        Expr::Func(kind, args) if is_circular_trig(*kind) && args.len() == 1 => {
            eval_single_trig(*kind, &args[0], state, var, scale_k)
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            let Some(inner) = eval_trig_target(&args[0], state, var, scale_k, next)? else {
                return Ok(None);
            };
            Ok(Some(eval_closed_with_abs(&Expr::func(
                FuncKind::Abs,
                vec![inner],
            ))?))
        }
        Expr::Add(xs) => eval_trig_list(xs, state, var, scale_k, next, Expr::add),
        Expr::Mul(xs) => eval_trig_list(xs, state, var, scale_k, next, Expr::mul),
        Expr::Pow(b, e) => {
            let (Some(nb), Some(ne)) = (
                eval_trig_target(b, state, var, scale_k, next)?,
                eval_trig_target(e, state, var, scale_k, next)?,
            ) else {
                return Ok(None);
            };
            Ok(Some(eval_closed_with_abs(&Expr::pow(nb, ne))?))
        }
        other if other.free_symbols().is_empty() => Ok(Some(eval_closed_with_abs(other)?)),
        _ => Ok(None),
    }
}

fn eval_trig_func_call(
    name: &SymbolId,
    args: &[Expr],
    state: &TrigState,
    var: &SymbolId,
    scale_k: &Rat,
    next: usize,
) -> Result<Option<Expr>, Unsupported> {
    if name.as_str() == "tuple_expr" {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            let Some(v) = eval_trig_target(a, state, var, scale_k, next)? else {
                return Ok(None);
            };
            out.push(v);
        }
        return Ok(Some(Expr::func_call(name.clone(), 0, out)));
    }
    if matches!(name.as_str(), "compare" | "compare_real") && args.len() == 2 {
        return eval_trig_compare(&args[0], &args[1], state, var, scale_k, next);
    }
    Ok(None)
}

fn eval_trig_compare(
    lhs: &Expr,
    rhs: &Expr,
    state: &TrigState,
    var: &SymbolId,
    scale_k: &Rat,
    next: usize,
) -> Result<Option<Expr>, Unsupported> {
    let (Some(a), Some(b)) = (
        eval_trig_target(lhs, state, var, scale_k, next)?,
        eval_trig_target(rhs, state, var, scale_k, next)?,
    ) else {
        return Ok(None);
    };
    let Some(ord) = compare_verify::prove_real_ordering(&a, &b, 0) else {
        return Ok(None);
    };
    let op = match ord {
        Ordering::Less => RelOp::Lt,
        Ordering::Equal => RelOp::Eq,
        Ordering::Greater => RelOp::Gt,
    };
    Ok(Some(Expr::rel(op, a, b)))
}

fn eval_trig_list(
    xs: &[Expr],
    state: &TrigState,
    var: &SymbolId,
    scale_k: &Rat,
    next: usize,
    build: fn(Vec<Expr>) -> Expr,
) -> Result<Option<Expr>, Unsupported> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        let Some(v) = eval_trig_target(x, state, var, scale_k, next)? else {
            return Ok(None);
        };
        out.push(v);
    }
    Ok(Some(eval_closed_with_abs(&build(out))?))
}

fn eval_single_trig(
    kind: FuncKind,
    arg: &Expr,
    state: &TrigState,
    var: &SymbolId,
    scale_k: &Rat,
) -> Result<Option<Expr>, Unsupported> {
    let Some((offset_pi, coeff_var)) = parse_pi_linear_angle(arg, var) else {
        return Ok(None);
    };
    let ratio = coeff_var
        .checked_div(scale_k)
        .map_err(|_| Unsupported::OutOfScope("division_by_zero"))?;
    let (s_part, c_part) = if ratio == half_rat(1)? {
        if kind == FuncKind::Tan && offset_pi.is_zero() {
            return eval_half_tan(state);
        }
        let Some(pair) = eval_half_sin_cos(state)? else {
            return Ok(None);
        };
        pair
    } else if ratio.is_integer()
        && let Some(m) = ratio.numer().to_i64()
        && m.unsigned_abs() <= 8
    {
        let (ms, mc) = mult_angle_sc(&state.sin, &state.cos, m)?;
        (ms.to_expr(), mc.to_expr())
    } else {
        return Ok(None);
    };
    let (sin_total, cos_total) = shift_by_pi_offset(&offset_pi, s_part, c_part)?;
    combine_trig_kind(kind, sin_total, cos_total)
}

fn shift_by_pi_offset(
    offset_pi: &Rat,
    s_part: Expr,
    c_part: Expr,
) -> Result<(Expr, Expr), Unsupported> {
    if offset_pi.is_zero() {
        return Ok((s_part, c_part));
    }
    let ang = if offset_pi.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![rat_expr(offset_pi), Expr::constant(MathConst::Pi)])
    };
    let so = canon(&Expr::func(FuncKind::Sin, vec![ang.clone()]))?;
    let co = canon(&Expr::func(FuncKind::Cos, vec![ang]))?;
    let st = eval_closed_with_abs(&Expr::add(vec![
        Expr::mul(vec![so.clone(), c_part.clone()]),
        Expr::mul(vec![co.clone(), s_part.clone()]),
    ]))?;
    let ct = eval_closed_with_abs(&Expr::add(vec![
        Expr::mul(vec![co, c_part]),
        Expr::mul(vec![Expr::int(-1), so, s_part]),
    ]))?;
    Ok((st, ct))
}

fn eval_half_tan(state: &TrigState) -> Result<Option<Expr>, Unsupported> {
    let one = QuadSurd::from_rat(&Rat::one());
    let num = one.checked_sub(&state.cos)?;
    if !state.sin.is_zero() {
        return Ok(Some(num.checked_div(&state.sin)?.to_expr()));
    }
    let den = one.checked_add(&state.cos)?;
    (!den.is_zero())
        .then(|| state.sin.checked_div(&den).map(|v| v.to_expr()))
        .transpose()
}

fn eval_half_sin_cos(state: &TrigState) -> Result<Option<(Expr, Expr)>, Unsupported> {
    let (Some(hs_sgn), Some(hc_sgn)) = (state.half_sin_sign, state.half_cos_sign) else {
        return Ok(None);
    };
    if !state.cos.b().is_zero() {
        return Ok(None);
    }
    let two = Rat::from_i64(2);
    let s2 = Rat::one()
        .checked_sub(state.cos.a())
        .and_then(|v| v.checked_div(&two))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let c2 = Rat::one()
        .checked_add(state.cos.a())
        .and_then(|v| v.checked_div(&two))
        .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
    let mut hs = QuadSurd::from_sqrt_rat(&s2)?;
    let mut hc = QuadSurd::from_sqrt_rat(&c2)?;
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    if hs_sgn < 0 {
        hs = hs.checked_mul(&neg_one)?;
    }
    if hc_sgn < 0 {
        hc = hc.checked_mul(&neg_one)?;
    }
    Ok(Some((hs.to_expr(), hc.to_expr())))
}

fn mult_angle_sc(s: &QuadSurd, c: &QuadSurd, m: i64) -> Result<(QuadSurd, QuadSurd), Unsupported> {
    let (mut cur_s, mut cur_c) = (
        QuadSurd::from_rat(&Rat::zero()),
        QuadSurd::from_rat(&Rat::one()),
    );
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let step_s = if m < 0 {
        s.checked_mul(&neg_one)?
    } else {
        s.clone()
    };
    for _ in 0..m.unsigned_abs() {
        let next_s = cur_s
            .checked_mul(c)?
            .checked_add(&cur_c.checked_mul(&step_s)?)?;
        let next_c = cur_c
            .checked_mul(c)?
            .checked_sub(&cur_s.checked_mul(&step_s)?)?;
        cur_s = next_s;
        cur_c = next_c;
    }
    Ok((cur_s, cur_c))
}

fn combine_trig_kind(
    kind: FuncKind,
    sin_v: Expr,
    cos_v: Expr,
) -> Result<Option<Expr>, Unsupported> {
    let (sv, cv) = (
        QuadSurd::try_from_expr(&sin_v)?,
        QuadSurd::try_from_expr(&cos_v)?,
    );
    if let (Some(s), Some(c)) = (sv, cv) {
        let one = QuadSurd::from_rat(&Rat::one());
        let val = match kind {
            FuncKind::Sin => Some(s),
            FuncKind::Cos => Some(c),
            FuncKind::Tan if !c.is_zero() => Some(s.checked_div(&c)?),
            FuncKind::Cot if !s.is_zero() => Some(c.checked_div(&s)?),
            FuncKind::Sec if !c.is_zero() => Some(one.checked_div(&c)?),
            FuncKind::Csc if !s.is_zero() => Some(one.checked_div(&s)?),
            _ => None,
        };
        return Ok(val.map(|v| v.to_expr()));
    }
    let raw = match kind {
        FuncKind::Sin => sin_v,
        FuncKind::Cos => cos_v,
        FuncKind::Tan => Expr::mul(vec![sin_v, Expr::pow(cos_v, Expr::int(-1))]),
        FuncKind::Cot => Expr::mul(vec![cos_v, Expr::pow(sin_v, Expr::int(-1))]),
        FuncKind::Sec => Expr::pow(cos_v, Expr::int(-1)),
        FuncKind::Csc => Expr::pow(sin_v, Expr::int(-1)),
        _ => return Ok(None),
    };
    Ok(Some(eval_closed_with_abs(&raw)?))
}

/// Extracts `(var, k)` from `k * var` (supports nested products).
pub(super) fn extract_scaled_var(expr: &Expr) -> Option<(SymbolId, Rat)> {
    match expr {
        Expr::Symbol(s) => Some((s.clone(), Rat::one())),
        Expr::Mul(xs) => {
            let mut var = None;
            let mut k = Rat::one();
            for x in xs {
                if let Some((v, vk)) = extract_scaled_var(x) {
                    if var.replace(v).is_some() {
                        return None;
                    }
                    k = k.checked_mul(&vk).ok()?;
                } else {
                    k = k.checked_mul(&as_exact_rat(x)?).ok()?;
                }
            }
            var.map(|v| (v, k))
        }
        _ => None,
    }
}

fn parse_pi_linear_angle(expr: &Expr, var: &SymbolId) -> Option<(Rat, Rat)> {
    let (mut off, mut coeff) = (Rat::zero(), Rat::zero());
    accumulate_pi_linear(expr, var, &mut off, &mut coeff)?;
    Some((off, coeff))
}

fn accumulate_pi_linear(expr: &Expr, var: &SymbolId, off: &mut Rat, coeff: &mut Rat) -> Option<()> {
    if let Expr::Add(xs) = expr {
        for x in xs {
            accumulate_pi_linear(x, var, off, coeff)?;
        }
        return Some(());
    }
    if let Some((v, k)) = extract_scaled_var(expr) {
        if &v != var {
            return None;
        }
        *coeff = coeff.checked_add(&k).ok()?;
        return Some(());
    }
    *off = off.checked_add(&pi_multiple_rat(expr)?).ok()?;
    Some(())
}

/// Extracts rational `r` from `r * pi` (or `0`, supporting nested products).
pub(super) fn pi_multiple_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) if i.is_zero() => Some(Rat::zero()),
        Expr::Const(MathConst::Pi) => Some(Rat::one()),
        Expr::Mul(xs) => {
            let mut seen_pi = false;
            let mut k = Rat::one();
            for x in xs {
                if let Some(sub_pi) = pi_multiple_rat(x) {
                    if sub_pi.is_zero() {
                        return Some(Rat::zero());
                    }
                    if seen_pi {
                        return None;
                    }
                    seen_pi = true;
                    k = k.checked_mul(&sub_pi).ok()?;
                } else {
                    k = k.checked_mul(&as_exact_rat(x)?).ok()?;
                }
            }
            seen_pi.then_some(k)
        }
        _ => None,
    }
}

fn is_circular_trig(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    )
}
