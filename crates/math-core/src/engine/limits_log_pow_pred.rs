//! Predicate and finite-evaluation helpers for `limits_log_pow`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, LimitDir, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;

use super::deriv_rules;
use super::limits_helpers::{self, LimitValue};

pub(super) fn direct_finite_eval(body: &Expr, var: &SymbolId, point: &Expr) -> Option<Expr> {
    let sub = limits_helpers::substitute(body, var, point);
    let c = canon(&sub).ok()?;
    if c.free_symbols().contains(var) {
        return None;
    }
    is_clean_real(&c).then_some(c)
}

pub(super) fn is_clean_real(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(MathConst::E | MathConst::Pi)
        | Expr::Symbol(_) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs.iter().all(is_clean_real),
        Expr::Pow(b, e) => {
            if !is_clean_real(b) || !is_clean_real(e) {
                return false;
            }
            if let Some(br) = as_rat(b) {
                if br.is_zero() {
                    return as_rat(e).is_some_and(|r| r.is_positive());
                }
                if br.is_negative() {
                    return as_rat(e).is_some_and(|r| r.is_integer());
                }
            }
            true
        }
        Expr::Func(FuncKind::Sin | FuncKind::Cos | FuncKind::Atan, args) => {
            args.len() == 1 && is_clean_real(&args[0])
        }
        Expr::Func(FuncKind::Ln, args) => {
            args.len() == 1
                && (as_rat(&args[0]).is_some_and(|r| r.is_positive())
                    || matches!(
                        args[0],
                        Expr::Const(MathConst::E | MathConst::Pi) | Expr::Symbol(_)
                    ))
        }
        Expr::Func(FuncKind::Sqrt, args) => {
            args.len() == 1 && as_rat(&args[0]).is_some_and(|r| !r.is_negative())
        }
        _ => false,
    }
}

/// Compositional finite evaluation at `±inf` (handles `atan(x) -> ±pi/2`, `e^{c/x} -> 1`, etc.).
pub(super) fn eval_compositional_inf(
    expr: &Expr,
    var: &SymbolId,
    pos_inf: bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 6 {
        return None;
    }
    if !expr.free_symbols().contains(var) {
        return canon(expr).ok().filter(is_clean_real);
    }
    if let Some(LimitValue::Finite(v)) = super::limits_asym::infinity_limit(expr, var, pos_inf) {
        return Some(v);
    }
    if let Some(v) = super::limits_asym_dom::eval_dom_value(expr, var, pos_inf)
        .ok()
        .flatten()
    {
        return Some(v);
    }
    match expr {
        Expr::Add(xs) => {
            let mut vals = Vec::with_capacity(xs.len());
            for x in xs {
                vals.push(eval_compositional_inf(x, var, pos_inf, depth + 1)?);
            }
            canon(&Expr::add(vals)).ok().filter(is_clean_real)
        }
        Expr::Mul(xs) => eval_mul_inf(xs, var, pos_inf, depth),
        Expr::Pow(b, e) => {
            let bv = eval_compositional_inf(b, var, pos_inf, depth + 1)?;
            let ev = eval_compositional_inf(e, var, pos_inf, depth + 1)?;
            let res = canon(&Expr::pow(bv, ev)).ok()?;
            is_clean_real(&res).then_some(res)
        }
        Expr::Func(FuncKind::Atan, args) if args.len() == 1 => {
            let arg = &args[0];
            if pos_inf && diverges_pos_inf(arg, var) {
                return canon(&Expr::mul(vec![
                    Expr::rat(1, 2),
                    Expr::Const(MathConst::Pi),
                ]))
                .ok();
            }
            let av = eval_compositional_inf(arg, var, pos_inf, depth + 1)?;
            canon(&Expr::func(FuncKind::Atan, vec![av]))
                .ok()
                .filter(is_clean_real)
        }
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Ln | FuncKind::Sqrt), args)
            if args.len() == 1 =>
        {
            let av = eval_compositional_inf(&args[0], var, pos_inf, depth + 1)?;
            canon(&Expr::func(*k, vec![av])).ok().filter(is_clean_real)
        }
        _ => None,
    }
}

fn eval_mul_inf(xs: &[Expr], var: &SymbolId, pos_inf: bool, depth: usize) -> Option<Expr> {
    let mut resolved = Vec::new();
    let mut pending = Vec::new();
    for f in xs {
        if !f.free_symbols().contains(var) {
            resolved.push(f.clone());
        } else if matches!(f, Expr::Pow(b, _) if matches!(b.as_ref(), Expr::Const(MathConst::E)))
            || matches!(
                f,
                Expr::Func(FuncKind::Atan | FuncKind::Sin | FuncKind::Cos, _)
            )
        {
            if let Some(v) = eval_compositional_inf(f, var, pos_inf, depth + 1) {
                resolved.push(v);
            } else {
                pending.push(f.clone());
            }
        } else {
            pending.push(f.clone());
        }
    }
    if !pending.is_empty() && pending.len() < xs.len() {
        let rem = if pending.len() == 1 {
            pending.remove(0)
        } else {
            Expr::mul(pending)
        };
        resolved.push(eval_compositional_inf(&rem, var, pos_inf, depth + 1)?);
        return canon(&Expr::mul(resolved)).ok().filter(is_clean_real);
    }
    let mut vals = Vec::with_capacity(xs.len());
    for x in xs {
        vals.push(eval_compositional_inf(x, var, pos_inf, depth + 1)?);
    }
    canon(&Expr::mul(vals)).ok().filter(is_clean_real)
}

pub(super) fn tends_to_zero(expr: &Expr, var: &SymbolId, point: &Expr, _dir: LimitDir) -> bool {
    if point.is_pos_infinity() || point.is_neg_infinity() {
        return eval_compositional_inf(expr, var, point.is_pos_infinity(), 0)
            .is_some_and(|v| matches!(v, Expr::Int(n) if n.is_zero()));
    }
    let sub = limits_helpers::substitute(expr, var, point);
    canon(&sub)
        .ok()
        .is_some_and(|c| matches!(c, Expr::Int(n) if n.is_zero()))
}

pub(super) fn diverges_log_like(expr: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> bool {
    match expr {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => {
            if point.is_pos_infinity() {
                return diverges_pos_inf(&args[0], var);
            }
            tends_to_zero(&args[0], var, point, dir) || diverges_pole(&args[0], var, point, dir)
        }
        Expr::Pow(b, e) if as_rat(e).is_some_and(|r| r.is_positive()) => {
            diverges_log_like(b, var, point, dir)
        }
        Expr::Add(xs) => xs.iter().any(|x| diverges_log_like(x, var, point, dir)),
        Expr::Mul(xs) => {
            xs.iter().any(|x| diverges_log_like(x, var, point, dir))
                && !xs.iter().any(|x| tends_to_zero(x, var, point, dir))
        }
        _ => false,
    }
}

pub(super) fn diverges_pole(expr: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> bool {
    match expr {
        Expr::Pow(b, e) if as_rat(e).is_some_and(|r| r.is_negative()) => {
            tends_to_zero(b, var, point, dir)
        }
        Expr::Pow(b, e) if as_rat(e).is_some_and(|r| r.is_positive()) => {
            diverges_pole(b, var, point, dir)
        }
        Expr::Func(FuncKind::Cot, args) if args.len() == 1 => {
            tends_to_zero(&Expr::func(FuncKind::Sin, args.clone()), var, point, dir)
        }
        Expr::Func(FuncKind::Tan, args) if args.len() == 1 => {
            tends_to_zero(&Expr::func(FuncKind::Cos, args.clone()), var, point, dir)
        }
        Expr::Mul(xs) => {
            xs.iter().any(|x| diverges_pole(x, var, point, dir))
                && !xs.iter().any(|x| tends_to_zero(x, var, point, dir))
        }
        _ => false,
    }
}

pub(super) fn diverges_pos_inf(expr: &Expr, var: &SymbolId) -> bool {
    if !expr.free_symbols().contains(var) {
        return false;
    }
    if matches!(
        super::limits_asym::infinity_limit(expr, var, true),
        Some(LimitValue::PosInfinity)
    ) {
        return true;
    }
    if matches!(
        super::limits_asym_dom::eval_dom_limit(expr, var, true)
            .ok()
            .flatten(),
        Some(LimitValue::PosInfinity)
    ) {
        return true;
    }
    matches!(expr, Expr::Add(xs) if xs.iter().any(|x| diverges_pos_inf(x, var)))
}

pub(super) fn is_indeterminate_general(
    num: &Expr,
    den: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> bool {
    if tends_to_zero(num, var, point, dir) && tends_to_zero(den, var, point, dir) {
        return true;
    }
    let num_inf = if point.is_pos_infinity() {
        diverges_pos_inf(num, var) || diverges_log_like(num, var, point, dir)
    } else {
        diverges_log_like(num, var, point, dir) || diverges_pole(num, var, point, dir)
    };
    let den_inf = if point.is_pos_infinity() {
        diverges_pos_inf(den, var) || diverges_log_like(den, var, point, dir)
    } else {
        diverges_log_like(den, var, point, dir) || diverges_pole(den, var, point, dir)
    };
    num_inf && den_inf
}

pub(super) fn base_positive_near(base: &Expr, var: &SymbolId, point: &Expr, dir: LimitDir) -> bool {
    if point.is_pos_infinity() {
        return diverges_pos_inf(base, var);
    }
    if let Some(sub) = direct_finite_eval(base, var, point)
        && as_rat(&sub).is_some_and(|r| r.is_positive())
    {
        return true;
    }
    match (dir, base) {
        (LimitDir::Right, Expr::Symbol(s)) if s == var && *point == Expr::int(0) => true,
        (LimitDir::Right, Expr::Func(FuncKind::Sin | FuncKind::Asin | FuncKind::Cot, args))
            if args == &[Expr::Symbol(var.clone())] && *point == Expr::int(0) =>
        {
            true
        }
        (LimitDir::Left, Expr::Func(FuncKind::Tan, args))
            if args == &[Expr::Symbol(var.clone())]
                && canon(point).ok()
                    == canon(&Expr::mul(vec![
                        Expr::rat(1, 2),
                        Expr::Const(MathConst::Pi),
                    ]))
                    .ok() =>
        {
            true
        }
        (LimitDir::Left | LimitDir::Right, _) if tends_to_zero(base, var, point, dir) => {
            if let Ok((d, _)) = deriv_rules::differentiate(base, var)
                && let Some(dv) = direct_finite_eval(&d, var, point)
            {
                return match dir {
                    LimitDir::Right => as_rat(&dv).is_some_and(|r| r.is_positive()),
                    LimitDir::Left => as_rat(&dv).is_some_and(|r| r.is_negative()),
                    LimitDir::Both => false,
                };
            }
            false
        }
        _ => false,
    }
}
