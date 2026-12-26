//! Point simplification, constant ordering, pole checks, and substitution
//! helpers for independent multivariable trigonometric system verification.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;

use super::super::{
    compare_verify, eval, exact_eval, rat_interval, trig_equiv, trig_equiv_angles,
    trig_equiv_identities,
};

pub(super) fn simplify_trig_point(expr: &Expr, depth: usize) -> Expr {
    if depth > 48 {
        return expr.clone();
    }
    let folded = fold_pi_sums(expr);
    let next = depth + 1;
    let rewritten = match &folded {
        Expr::Func(kind, args) if args.len() == 1 => {
            let arg = simplify_trig_point(&args[0], next);
            simplify_trig_call(*kind, &arg)
        }
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| simplify_trig_point(x, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| simplify_trig_point(x, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(simplify_trig_point(b, next), simplify_trig_point(e, next)),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|x| simplify_trig_point(x, next)).collect(),
        ),
        other => other.clone(),
    };
    trig_equiv_identities::exact_values(&rewritten, 0)
}

fn simplify_trig_call(kind: FuncKind, arg: &Expr) -> Expr {
    let arg = fold_pi_sums(arg);
    if let Some(val) = trig_equiv_angles::special_value(kind, &arg) {
        return val;
    }
    if matches!(
        kind,
        FuncKind::Sin
            | FuncKind::Cos
            | FuncKind::Tan
            | FuncKind::Cot
            | FuncKind::Sec
            | FuncKind::Csc
    ) && let Some((rest, pi_coeff)) = split_pi_shift(&arg)
    {
        if matches!(kind, FuncKind::Tan | FuncKind::Cot) && pi_coeff.is_integer() {
            return trig_equiv_identities::exact_values(&Expr::func(kind, vec![rest]), 0);
        }
        if let Some(expanded) = expand_pi_shifted_trig(kind, &rest, &pi_coeff) {
            return expanded;
        }
    }
    Expr::func(kind, vec![arg])
}

fn expand_pi_shifted_trig(kind: FuncKind, rest: &Expr, pi_coeff: &Rat) -> Option<Expr> {
    let shift_expr = pi_rat_expr(pi_coeff);
    let sc = trig_equiv_angles::special_value(FuncKind::Sin, &shift_expr)?;
    let cc = trig_equiv_angles::special_value(FuncKind::Cos, &shift_expr)?;
    let sr = trig_equiv_identities::exact_values(&Expr::func(FuncKind::Sin, vec![rest.clone()]), 0);
    let cr = trig_equiv_identities::exact_values(&Expr::func(FuncKind::Cos, vec![rest.clone()]), 0);
    let s_sum = Expr::add(vec![
        Expr::mul(vec![sr.clone(), cc.clone()]),
        Expr::mul(vec![cr.clone(), sc.clone()]),
    ]);
    let c_sum = Expr::add(vec![
        Expr::mul(vec![cr, cc]),
        Expr::mul(vec![Expr::int(-1), sr, sc]),
    ]);
    Some(match kind {
        FuncKind::Sin => s_sum,
        FuncKind::Cos => c_sum,
        FuncKind::Tan => Expr::mul(vec![s_sum, Expr::pow(c_sum, Expr::int(-1))]),
        FuncKind::Cot => Expr::mul(vec![c_sum, Expr::pow(s_sum, Expr::int(-1))]),
        FuncKind::Sec => Expr::pow(c_sum, Expr::int(-1)),
        FuncKind::Csc => Expr::pow(s_sum, Expr::int(-1)),
        _ => return None,
    })
}

fn split_pi_shift(expr: &Expr) -> Option<(Expr, Rat)> {
    let Expr::Add(items) = expr else {
        return None;
    };
    let mut pi_sum = Rat::zero();
    let mut rest = Vec::new();
    for item in items {
        if let Some(r) = trig_equiv_angles::pi_multiple(item) {
            pi_sum = pi_sum.checked_add(&r).ok()?;
        } else {
            rest.push(item.clone());
        }
    }
    if rest.is_empty() || pi_sum.is_zero() {
        return None;
    }
    let rem = if rest.len() == 1 {
        rest.remove(0)
    } else {
        Expr::add(rest)
    };
    Some((rem, pi_sum))
}

pub(super) fn fold_pi_sums(expr: &Expr) -> Expr {
    if let Some(r) = trig_equiv_angles::pi_multiple(expr) {
        return pi_rat_expr(&r);
    }
    match expr {
        Expr::Add(xs) => {
            let mut pi_sum = Rat::zero();
            let mut other = Vec::new();
            for x in xs {
                let fx = fold_pi_sums(x);
                if let Some(r) = trig_equiv_angles::pi_multiple(&fx) {
                    pi_sum = pi_sum.checked_add(&r).unwrap_or(pi_sum);
                } else {
                    other.push(fx);
                }
            }
            if !pi_sum.is_zero() {
                other.push(pi_rat_expr(&pi_sum));
            }
            match other.len() {
                0 => Expr::int(0),
                1 => other.remove(0),
                _ => Expr::add(other),
            }
        }
        Expr::Mul(xs) => Expr::mul(xs.iter().map(fold_pi_sums).collect()),
        Expr::Pow(b, e) => Expr::pow(fold_pi_sums(b), fold_pi_sums(e)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(fold_pi_sums).collect()),
        other => other.clone(),
    }
}

fn pi_rat_expr(r: &Rat) -> Expr {
    if r.is_zero() {
        Expr::int(0)
    } else if r.is_one() {
        Expr::constant(MathConst::Pi)
    } else {
        Expr::mul(vec![Expr::Rat(r.clone()), Expr::constant(MathConst::Pi)])
    }
}

pub(super) fn compare_const(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if trig_equiv::equivalent(lhs, rhs) || eval::eval_diff_is_zero(lhs, rhs) {
        return Some(Ordering::Equal);
    }
    if let (Some(a), Some(b)) = (
        trig_equiv_angles::pi_multiple(lhs),
        trig_equiv_angles::pi_multiple(rhs),
    ) {
        return Some(a.cmp(&b));
    }
    if let Some(ord) = compare_verify::prove_real_ordering(lhs, rhs, 0) {
        return Some(ord);
    }
    let diff = Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ]);
    let (lo, hi) = rat_interval::rat_interval(&diff, 0)?;
    if lo.is_positive() {
        Some(Ordering::Greater)
    } else if hi.is_negative() {
        Some(Ordering::Less)
    } else {
        None
    }
}

pub(super) fn has_closed_pole(expr: &Expr) -> bool {
    let own = match expr {
        Expr::Func(k, args) if args.len() == 1 => trig_equiv_angles::is_closed_pole(*k, &args[0]),
        Expr::Pow(b, e) => {
            exact_eval::constant_rational(e).is_some_and(|r| r.is_negative())
                && eval::eval_diff_is_zero(b, &Expr::int(0))
        }
        _ => false,
    };
    own || expr.any_child(has_closed_pole)
}

pub(super) fn sub_map(expr: &Expr, map: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => map.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Pow(b, e) => Expr::pow(sub_map(b, map), sub_map(e, map)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|e| sub_map(e, map)).collect()),
        Expr::Rel(op, l, r) => Expr::rel(*op, sub_map(l, map), sub_map(r, map)),
        other => other.clone(),
    }
}
