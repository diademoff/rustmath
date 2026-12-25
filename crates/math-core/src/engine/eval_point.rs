//! Multi-binding point evaluation (`eval_at(expr, v1, a1, v2, a2, ...)`) with
//! simultaneous substitution and exact real constant reduction (rationals, radicals,
//! and rational exponents).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{Answer, Expr, FuncKind, Obligation, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::{Int, Rat};

use super::kernels::KernelOutcome;
use super::m4_complex_steps::assemble;
use super::m4_ode_support::kernel;
use super::poly_extract::rat_expr;

/// Validates `eval_at(body, v1, a1, ...)` argument pairs and returns the first bound var.
pub(crate) fn validate_multi_eval_at(args: &[Expr]) -> Option<SymbolId> {
    if args.len() < 3 || args.len().is_multiple_of(2) {
        return None;
    }
    let body = &args[0];
    let body_syms = body.free_symbols();
    let mut seen = BTreeSet::new();
    let mut first_used = None;
    for [var_e, _] in args[1..].as_chunks::<2>().0 {
        let Expr::Symbol(sym) = var_e else {
            return None;
        };
        if !seen.insert(sym.clone()) {
            return None;
        }
        if first_used.is_none() && body_syms.contains(sym) {
            first_used = Some(sym.clone());
        }
    }
    first_used
}

/// Evaluates `eval_at(body, v1, a1, v2, a2, ...)` when `body` is not a derivative.
pub(crate) fn eval_multi_point(args: &[Expr]) -> Result<Option<KernelOutcome>, Unsupported> {
    if args.len() < 3 || args.len().is_multiple_of(2) {
        return Ok(None);
    }
    let body = &args[0];
    let mut bindings = BTreeMap::new();
    for [var_e, val_e] in args[1..].as_chunks::<2>().0 {
        let Expr::Symbol(sym) = var_e else {
            return Ok(None);
        };
        if bindings.insert(sym.clone(), val_e.clone()).is_some() {
            return Ok(None);
        }
    }
    let raw = substitute_many(body, &bindings);
    let evaluated = eval_closed_real(&raw, 0)?;
    let value = canon(&evaluated)?;
    let step = |rule, e| kernel(rule, e, Obligation::DerivativeCheck);
    let mut steps = vec![step("deriv_eval_terms", raw.clone())];
    if raw != value && !crate::verify::is_no_op(&raw, &value) {
        steps.push(step("deriv_simplify", value.clone()));
    }
    Ok(assemble(steps, Some(Answer::Expr(value))))
}

/// Simultaneous substitution of all `bindings` into `expr`.
pub(crate) fn substitute_many(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => bindings.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| substitute_many(e, bindings)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| substitute_many(e, bindings)).collect()),
        Expr::Pow(b, e) => Expr::pow(substitute_many(b, bindings), substitute_many(e, bindings)),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter().map(|a| substitute_many(a, bindings)).collect(),
        ),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter().map(|a| substitute_many(a, bindings)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            substitute_many(l, bindings),
            substitute_many(r, bindings),
        ),
        other => other.clone(),
    }
}

/// Evaluates closed real subexpressions with exact rational exponents and nth roots,
/// strictly failing closed on division by zero, `0^0`, or even roots of negatives.
pub(crate) fn eval_closed_real(expr: &Expr, depth: usize) -> Result<Expr, Unsupported> {
    if depth > 48 {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) | Expr::Symbol(_) => Ok(expr.clone()),
        Expr::Add(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(eval_closed_real(x, next)?);
            }
            canon(&Expr::add(out))
        }
        Expr::Mul(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(eval_closed_real(x, next)?);
            }
            canon(&Expr::mul(out))
        }
        Expr::Pow(base, exp) => {
            let b = eval_closed_real(base, next)?;
            let e = eval_closed_real(exp, next)?;
            eval_pow_real(&b, &e)
        }
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let inner = eval_closed_real(&args[0], next)?;
            eval_nth_root_real(&inner, 2)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = eval_closed_real(&args[0], next)?;
            let inner = eval_closed_real(&args[1], next)?;
            if let Some(n) = as_small_pos_int(&deg) {
                return eval_nth_root_real(&inner, n);
            }
            Ok(Expr::func(FuncKind::Root, vec![deg, inner]))
        }
        Expr::Func(k, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(eval_closed_real(a, next)?);
            }
            canon(&Expr::func(*k, out))
        }
        other => Ok(other.clone()),
    }
}

fn eval_pow_real(base: &Expr, exp: &Expr) -> Result<Expr, Unsupported> {
    let Some(er) = as_rat(exp) else {
        return canon(&Expr::pow(base.clone(), exp.clone()));
    };
    if let Some(br) = as_rat(base) {
        if br.is_zero() {
            if er.is_positive() {
                return Ok(Expr::int(0));
            }
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        if er.is_zero() {
            return Ok(Expr::int(1));
        }
        if er.is_integer() {
            let k = er
                .numer()
                .to_i64()
                .and_then(|v| i32::try_from(v).ok())
                .ok_or(Unsupported::OutOfScope("exponent_budget"))?;
            let val = br
                .checked_pow(k)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            return Ok(rat_expr(&val));
        }
        let den = er
            .denom()
            .to_i64()
            .and_then(|v| u32::try_from(v).ok())
            .filter(|&d| (2..=12).contains(&d))
            .ok_or(Unsupported::OutOfScope("root_index_budget"))?;
        let num = er
            .numer()
            .to_i64()
            .and_then(|v| i32::try_from(v).ok())
            .filter(|v| v.unsigned_abs() <= 24)
            .ok_or(Unsupported::OutOfScope("exponent_budget"))?;
        if br.is_negative() && den.is_multiple_of(2) {
            return Err(Unsupported::OutOfScope("even_root_of_negative"));
        }
        if let Some(root_val) = exact_rat_nth_root(&br, den) {
            let powered = root_val
                .checked_pow(num)
                .map_err(|_| Unsupported::OutOfScope("arithmetic_overflow"))?;
            return Ok(rat_expr(&powered));
        }
    }
    canon(&Expr::pow(base.clone(), exp.clone()))
}

fn eval_nth_root_real(inner: &Expr, n: u32) -> Result<Expr, Unsupported> {
    if let Some(br) = as_rat(inner) {
        if br.is_negative() && n.is_multiple_of(2) {
            return Err(Unsupported::OutOfScope("even_root_of_negative"));
        }
        if let Some(root_val) = exact_rat_nth_root(&br, n) {
            return Ok(rat_expr(&root_val));
        }
        if n == 2 {
            return canon(&Expr::func(FuncKind::Sqrt, vec![inner.clone()]));
        }
    }
    if n == 2 {
        canon(&Expr::func(FuncKind::Sqrt, vec![inner.clone()]))
    } else {
        Ok(Expr::func(
            FuncKind::Root,
            vec![Expr::int(i64::from(n)), inner.clone()],
        ))
    }
}

/// Computes the exact rational `n`-th root of `r` if one exists.
pub(crate) fn exact_rat_nth_root(r: &Rat, n: u32) -> Option<Rat> {
    if n == 0 {
        return None;
    }
    if r.is_zero() {
        return Some(Rat::zero());
    }
    let neg = r.is_negative();
    if neg && n.is_multiple_of(2) {
        return None;
    }
    let num_abs = r.numer().abs();
    let den = r.denom();
    let rn = exact_int_nth_root(&num_abs, n)?;
    let rd = exact_int_nth_root(&den, n)?;
    let signed_n = if neg { rn.neg_val() } else { rn };
    Rat::new(signed_n, rd).ok()
}

fn exact_int_nth_root(val: &Int, n: u32) -> Option<Int> {
    let v = val.to_i64()?;
    if v < 0 {
        return None;
    }
    if v <= 1 {
        return Some(Int::from_i64(v));
    }
    let target = i128::from(v);
    let mut lo: i128 = 1;
    let mut hi: i128 = if n == 1 {
        target
    } else {
        (v as f64).powf(1.0 / f64::from(n)).ceil() as i128 + 2
    };
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let pow = checked_pow_i128(mid, n);
        match pow {
            Some(p) if p == target => return Some(Int::from_i64(i64::try_from(mid).ok()?)),
            Some(p) if p < target => lo = mid + 1,
            _ => hi = mid - 1,
        }
    }
    None
}

fn checked_pow_i128(mut base: i128, mut exp: u32) -> Option<i128> {
    let mut acc: i128 = 1;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.checked_mul(base)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = base.checked_mul(base)?;
        }
    }
    Some(acc)
}

fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        _ => None,
    }
}

fn as_small_pos_int(expr: &Expr) -> Option<u32> {
    let r = as_rat(expr)?;
    if !r.is_integer() {
        return None;
    }
    let v = r.numer().to_i64()?;
    u32::try_from(v).ok().filter(|&n| (2..=12).contains(&n))
}
