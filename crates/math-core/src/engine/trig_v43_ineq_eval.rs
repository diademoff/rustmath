//! Solver-side numeric evaluation, AST predicates, and intrinsic domain guards
//! for `trig_v43_ineq`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::num::{Int, Rat};

pub(super) fn rat_f64(r: &Rat) -> Option<f64> {
    let n: f64 = r.numer().to_string().parse().ok()?;
    let d: f64 = r.denom().to_string().parse().ok()?;
    (d != 0.0 && (n / d).is_finite()).then_some(n / d)
}

pub(super) fn any_node(e: &Expr, pred: &impl Fn(&Expr) -> bool) -> bool {
    pred(e) || e.any_child(|c| any_node(c, pred))
}

pub(super) fn is_circ(k: FuncKind) -> bool {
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

pub(super) fn is_inv_trig(k: FuncKind) -> bool {
    matches!(
        k,
        FuncKind::Asin | FuncKind::Acos | FuncKind::Atan | FuncKind::Acot
    )
}

pub(super) fn has_trig_or_inv(e: &Expr) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Func(k, _) if is_circ(*k) || is_inv_trig(*k)),
    )
}

pub(super) fn has_var_trig(e: &Expr, var: &SymbolId) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Func(k, a) if is_circ(*k) && a.iter().any(|c| c.free_symbols().contains(var))),
    )
}

pub(super) fn has_var_inv_trig(e: &Expr, var: &SymbolId) -> bool {
    any_node(
        e,
        &|x| matches!(x, Expr::Func(k, a) if is_inv_trig(*k) && a.iter().any(|c| c.free_symbols().contains(var))),
    )
}

pub(super) fn flatten_add<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Add(xs) => xs.iter().for_each(|x| flatten_add(x, out)),
        other => out.push(other),
    }
}

pub(super) fn flatten_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(xs) => xs.iter().for_each(|x| flatten_mul(x, out)),
        other => out.push(other),
    }
}

/// Numeric evaluator for solver-side point ordering and sampling (never trusted by TCB).
pub(super) fn eval_f64(expr: &Expr, var: &SymbolId, x: f64) -> Option<f64> {
    eval_f64_d(expr, Some((var, x)), 0)
}

pub(super) fn const_f64(expr: &Expr) -> Option<f64> {
    eval_f64_d(expr, None, 0)
}

fn eval_f64_d(expr: &Expr, bind: Option<(&SymbolId, f64)>, d: usize) -> Option<f64> {
    if d > 80 {
        return None;
    }
    let v = match expr {
        Expr::Int(n) => n.to_string().parse::<f64>().ok()?,
        Expr::Rat(r) => rat_f64(r)?,
        Expr::Const(MathConst::Pi) => core::f64::consts::PI,
        Expr::Const(MathConst::E) => core::f64::consts::E,
        Expr::Symbol(s) => bind.and_then(|(v, val)| (v == s).then_some(val))?,
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0.0, |a, e| Some(a + eval_f64_d(e, bind, d + 1)?))?,
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1.0, |a, e| Some(a * eval_f64_d(e, bind, d + 1)?))?,
        Expr::Pow(b, e) => eval_pow_f64(eval_f64_d(b, bind, d + 1)?, eval_f64_d(e, bind, d + 1)?)?,
        Expr::Func(k, args) => {
            let vals: Vec<f64> = args
                .iter()
                .map(|a| eval_f64_d(a, bind, d + 1))
                .collect::<Option<Vec<_>>>()?;
            eval_func_f64(*k, &vals)?
        }
        _ => return None,
    };
    (v.is_finite() && v.abs() <= 1e140).then_some(v)
}

fn eval_pow_f64(b: f64, e: f64) -> Option<f64> {
    if b == 0.0 && e <= 0.0 {
        return None;
    }
    if b < 0.0 {
        let r = e.round();
        if (e - r).abs() > 1e-11 || r.abs() > 1e9 {
            return None;
        }
        let m = b.abs().powf(r);
        return Some(if r % 2.0 == 0.0 { m } else { -m });
    }
    Some(b.powf(e))
}

fn eval_func_f64(k: FuncKind, v: &[f64]) -> Option<f64> {
    let u = *v.first()?;
    match k {
        FuncKind::Sqrt => (u >= -1e-13).then(|| if u <= 1e-13 { 0.0 } else { u.sqrt() }),
        FuncKind::Abs => Some(u.abs()),
        FuncKind::Root => eval_root_f64(u, *v.get(1)?),
        FuncKind::Ln => (u > 0.0).then(|| u.ln()),
        FuncKind::Log10 => (u > 0.0).then(|| u.log10()),
        FuncKind::Log => {
            let b = *v.get(1)?;
            (u > 0.0 && b > 0.0 && (b - 1.0).abs() > 1e-12).then(|| u.ln() / b.ln())
        }
        FuncKind::Sin => Some(u.sin()),
        FuncKind::Cos => Some(u.cos()),
        FuncKind::Tan => (u.cos().abs() > 1e-12).then(|| u.sin() / u.cos()),
        FuncKind::Cot => (u.sin().abs() > 1e-12).then(|| u.cos() / u.sin()),
        FuncKind::Sec => (u.cos().abs() > 1e-12).then(|| 1.0 / u.cos()),
        FuncKind::Csc => (u.sin().abs() > 1e-12).then(|| 1.0 / u.sin()),
        FuncKind::Asin => (-1.0..=1.0).contains(&u).then(|| u.asin()),
        FuncKind::Acos => (-1.0..=1.0).contains(&u).then(|| u.acos()),
        FuncKind::Atan => Some(u.atan()),
        FuncKind::Acot => Some(core::f64::consts::FRAC_PI_2 - u.atan()),
        _ => None,
    }
}

fn eval_root_f64(deg: f64, rad: f64) -> Option<f64> {
    let n = deg.round();
    if n <= 0.0 || (deg - n).abs() > 1e-11 || (rad < 0.0 && (n as i64) % 2 == 0) {
        return None;
    }
    Some(if rad < 0.0 {
        -(-rad).powf(1.0 / n)
    } else {
        rad.powf(1.0 / n)
    })
}

pub(super) fn holds_f64(op: RelOp, l: f64, r: f64, tol: f64) -> bool {
    match op {
        RelOp::Lt => l < r - tol,
        RelOp::Le => l <= r + tol,
        RelOp::Gt => l > r + tol,
        RelOp::Ge => l >= r - tol,
        RelOp::Eq => (l - r).abs() <= tol,
        RelOp::Neq => (l - r).abs() > tol,
    }
}

/// Collects intrinsic real-domain guards matching `verify::domain_check`.
pub(super) fn intrinsic_domain(expr: &Expr) -> Domain {
    let mut dom = Domain::real();
    collect_guards(expr, &mut dom.constraints);
    dom
}

fn collect_guards(expr: &Expr, out: &mut BTreeSet<Constraint>) {
    match expr {
        Expr::Pow(b, e) => {
            if let Some(r) = crate::canon::eval::as_rat(e) {
                if (r.is_negative() || r.is_zero()) && !b.free_symbols().is_empty() {
                    out.insert(Constraint::NonZero(b.as_ref().clone()));
                }
                if r.denom()
                    .checked_rem_euclid(&Int::from_i64(2))
                    .is_ok_and(|x| x.is_zero())
                    && !b.free_symbols().is_empty()
                {
                    out.insert(Constraint::NonNegative(b.as_ref().clone()));
                }
            } else if !b.free_symbols().is_empty() {
                out.insert(Constraint::Positive(b.as_ref().clone()));
            }
            collect_guards(b, out);
            collect_guards(e, out);
        }
        Expr::Func(k, args) => {
            collect_func_guards(*k, args, out);
            args.iter().for_each(|a| collect_guards(a, out));
        }
        Expr::Add(xs) | Expr::Mul(xs) | Expr::System(xs) => {
            xs.iter().for_each(|x| collect_guards(x, out));
        }
        Expr::Rel(_, l, r) => {
            collect_guards(l, out);
            collect_guards(r, out);
        }
        _ => {}
    }
}

fn collect_func_guards(k: FuncKind, args: &[Expr], out: &mut BTreeSet<Constraint>) {
    match (k, args) {
        (FuncKind::Tan | FuncKind::Sec, [a]) if !a.free_symbols().is_empty() => {
            out.insert(Constraint::NonZero(Expr::func(
                FuncKind::Cos,
                vec![a.clone()],
            )));
        }
        (FuncKind::Cot | FuncKind::Csc, [a]) if !a.free_symbols().is_empty() => {
            out.insert(Constraint::NonZero(Expr::func(
                FuncKind::Sin,
                vec![a.clone()],
            )));
        }
        (FuncKind::Sqrt, [a]) if !a.free_symbols().is_empty() => {
            out.insert(Constraint::NonNegative(a.clone()));
        }
        (FuncKind::Root, [deg, rad])
            if !rad.free_symbols().is_empty()
                && matches!(deg, Expr::Int(v) if v.to_i64().is_some_and(|n| n >= 2 && n % 2 == 0)) =>
        {
            out.insert(Constraint::NonNegative(rad.clone()));
        }
        (FuncKind::Ln | FuncKind::Log10, [a]) if !a.free_symbols().is_empty() => {
            out.insert(Constraint::Positive(a.clone()));
        }
        (FuncKind::Log, [a, b]) => {
            if !a.free_symbols().is_empty() {
                out.insert(Constraint::Positive(a.clone()));
            }
            if !b.free_symbols().is_empty() {
                out.insert(Constraint::Positive(b.clone()));
                out.insert(Constraint::NonZero(Expr::add(vec![
                    b.clone(),
                    Expr::int(-1),
                ])));
            }
        }
        (FuncKind::Asin | FuncKind::Acos, [a]) if !a.free_symbols().is_empty() => {
            let rad = Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(a.clone(), Expr::int(2))]),
            ]);
            out.insert(Constraint::NonNegative(rad));
        }
        _ => {}
    }
}
