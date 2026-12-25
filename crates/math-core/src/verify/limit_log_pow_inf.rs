//! Compositional finite-limit evaluator at `±inf` for `verify::limit_log_pow`.
#![forbid(unsafe_code)]

use crate::ast::{Domain, Expr, FuncKind, MathConst, SymbolId};

use super::calc_step_support::is_zero;
use super::limit_log_pow::diverges_pos_inf_tcb;
use super::{eval, exact_eval, limit_asym_dom, limit_infinity, limit_param_dom};

fn const_rat_eval(expr: &Expr) -> Option<crate::num::Rat> {
    exact_eval::constant_rational(expr).or_else(|| {
        eval::constant_value(expr)
            .filter(|v| v.b().is_zero())
            .map(|v| v.a().clone())
    })
}

fn is_literal_zero_term(expr: &Expr) -> bool {
    match expr {
        Expr::Int(n) => n.is_zero(),
        Expr::Rat(r) => r.is_zero(),
        Expr::Mul(xs) => xs.iter().any(is_literal_zero_term),
        _ => false,
    }
}

fn strip_zero_add(expr: &Expr) -> &Expr {
    if let Expr::Add(xs) = expr {
        let mut nonzero = xs.iter().filter(|x| !is_literal_zero_term(x));
        if let (Some(only), None) = (nonzero.next(), nonzero.next()) {
            return strip_zero_add(only);
        }
    }
    expr
}

fn flatten_mul_factors(expr: &Expr, out: &mut Vec<Expr>) {
    match strip_zero_add(expr) {
        Expr::Mul(xs) => {
            for x in xs {
                flatten_mul_factors(x, out);
            }
        }
        Expr::Pow(b, e) => {
            let b_clean = strip_zero_add(b);
            if let Some(r) = const_rat_eval(e)
                && r.is_integer()
                && !r.is_zero()
            {
                match b_clean {
                    Expr::Mul(xs) => {
                        for x in xs {
                            flatten_mul_factors(&Expr::pow(x.clone(), e.as_ref().clone()), out);
                        }
                        return;
                    }
                    Expr::Pow(ib, ie) => {
                        if let Some(ir) = const_rat_eval(ie)
                            && let Ok(prod) = ir.checked_mul(&r)
                        {
                            out.push(if prod.is_one() {
                                ib.as_ref().clone()
                            } else if prod.is_integer() {
                                Expr::pow(ib.as_ref().clone(), Expr::Int(prod.numer()))
                            } else {
                                Expr::pow(ib.as_ref().clone(), Expr::Rat(prod))
                            });
                            return;
                        }
                        if matches!(ib.as_ref(), Expr::Const(MathConst::E)) {
                            out.push(Expr::pow(
                                ib.as_ref().clone(),
                                Expr::mul(vec![ie.as_ref().clone(), Expr::Rat(r)]),
                            ));
                            return;
                        }
                    }
                    _ => {}
                }
            }
            out.push(Expr::pow(b_clean.clone(), e.as_ref().clone()));
        }
        other => out.push(other.clone()),
    }
}

pub(super) fn eval_compositional_inf_tcb(
    expr: &Expr,
    var: &SymbolId,
    pos_inf: bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 6 {
        return None;
    }
    let expr = strip_zero_add(expr);
    if !expr.free_symbols().contains(var) {
        return limit_param_dom::is_defined_at_point(expr, &Domain::real(), 0)
            .then(|| expr.clone());
    }
    let point = if pos_inf {
        Expr::infinity()
    } else {
        Expr::neg_infinity()
    };
    if let Some(r) = limit_infinity::finite_rational_at_infinity(expr, var, &point) {
        return Some(Expr::Rat(r));
    }
    if limit_asym_dom::dominant_radical_or_exp_limit(
        expr,
        var,
        &point,
        &Expr::int(0),
        &Domain::real(),
    ) {
        return Some(Expr::int(0));
    }
    match expr {
        Expr::Add(xs) => {
            let vals: Option<Vec<Expr>> = xs
                .iter()
                .filter(|x| !is_literal_zero_term(x))
                .map(|x| eval_compositional_inf_tcb(x, var, pos_inf, depth + 1))
                .collect();
            vals.map(Expr::add)
        }
        Expr::Mul(_) => eval_mul_inf_tcb(expr, var, pos_inf, depth),
        Expr::Pow(b, e) => {
            let bv = eval_compositional_inf_tcb(b, var, pos_inf, depth + 1)?;
            let ev = eval_compositional_inf_tcb(e, var, pos_inf, depth + 1)?;
            if is_zero(&ev) {
                return (!is_zero(&bv)).then(|| Expr::int(1));
            }
            Some(Expr::pow(bv, ev))
        }
        Expr::Func(FuncKind::Atan, args) if args.len() == 1 => {
            if pos_inf && diverges_pos_inf_tcb(&args[0], var) {
                return Some(Expr::mul(vec![Expr::rat(1, 2), Expr::Const(MathConst::Pi)]));
            }
            let av = eval_compositional_inf_tcb(&args[0], var, pos_inf, depth + 1)?;
            Some(Expr::func(FuncKind::Atan, vec![av]))
        }
        Expr::Func(k @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Ln | FuncKind::Sqrt), args)
            if args.len() == 1 =>
        {
            let av = eval_compositional_inf_tcb(&args[0], var, pos_inf, depth + 1)?;
            Some(Expr::func(*k, vec![av]))
        }
        _ => None,
    }
}

fn eval_mul_inf_tcb(expr: &Expr, var: &SymbolId, pos_inf: bool, depth: usize) -> Option<Expr> {
    let mut flat = Vec::new();
    flatten_mul_factors(expr, &mut flat);
    let mut resolved = Vec::new();
    let mut pending = Vec::new();
    for f in &flat {
        if !f.free_symbols().contains(var) {
            resolved.push(f.clone());
        } else if matches!(f, Expr::Pow(b, _) if matches!(b.as_ref(), Expr::Const(MathConst::E)))
            || matches!(
                f,
                Expr::Func(FuncKind::Atan | FuncKind::Sin | FuncKind::Cos, _)
            )
        {
            if let Some(v) = eval_compositional_inf_tcb(f, var, pos_inf, depth + 1) {
                resolved.push(v);
            } else {
                pending.push(f.clone());
            }
        } else {
            pending.push(f.clone());
        }
    }
    if !pending.is_empty() && pending.len() < flat.len() {
        let rem = if pending.len() == 1 {
            pending.remove(0)
        } else {
            Expr::mul(pending)
        };
        resolved.push(eval_compositional_inf_tcb(&rem, var, pos_inf, depth + 1)?);
        return Some(Expr::mul(resolved));
    }
    let vals: Option<Vec<Expr>> = flat
        .iter()
        .map(|x| eval_compositional_inf_tcb(x, var, pos_inf, depth + 1))
        .collect();
    vals.map(Expr::mul)
}
