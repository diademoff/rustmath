//! Independent TCB verification for multi-binding point evaluation (`eval_at`)
//! with exact rational roots and real well-definedness guards (poles/domain errors rejected).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{BaseSet, Domain, Expr, FuncKind, MathConst, Step, SymbolId};
use crate::num::{Int, Rat};

use super::{
    calc_deriv_equiv, eval, exact_eval::constant_expr_value as value,
    obligations::VerificationContext as Ctx, trig_equiv,
};

/// Independently reduces exact rational powers and nth roots on closed rational bases.
pub(crate) fn eval_exact_roots(expr: &Expr, depth: usize) -> Expr {
    if depth > 32 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Add(xs) => Expr::add(xs.iter().map(|e| eval_exact_roots(e, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|e| eval_exact_roots(e, next)).collect()),
        Expr::Pow(b, e) => eval_exact_pow(&eval_exact_roots(b, next), &eval_exact_roots(e, next)),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            eval_exact_nth(&eval_exact_roots(&args[0], next), 2)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let deg = eval_exact_roots(&args[0], next);
            let inner = eval_exact_roots(&args[1], next);
            if let Some(dv) = value(&deg)
                && dv.b().is_zero()
                && dv.a().is_integer()
                && let Some(n) = dv.a().numer().to_i64()
                && (2..=12).contains(&n)
            {
                return eval_exact_nth(&inner, u32::try_from(n).unwrap_or(2));
            }
            Expr::func(FuncKind::Root, vec![deg, inner])
        }
        Expr::Func(k, args) => {
            Expr::func(*k, args.iter().map(|a| eval_exact_roots(a, next)).collect())
        }
        other => other.clone(),
    }
}

fn eval_exact_pow(nb: &Expr, ne: &Expr) -> Expr {
    if let (Some(bv), Some(ev)) = (value(nb), value(ne))
        && bv.b().is_zero()
        && ev.b().is_zero()
    {
        let (br, er) = (bv.a(), ev.a());
        if !(br.is_zero() && !er.is_positive())
            && let Some(res) = exact_rat_pow_tcb(br, er)
        {
            return rat_to_expr(&res);
        }
    }
    Expr::pow(nb.clone(), ne.clone())
}

fn eval_exact_nth(inner: &Expr, n: u32) -> Expr {
    if let Some(bv) = value(inner)
        && bv.b().is_zero()
        && let Ok(exp) = Rat::new(Int::from_i64(1), Int::from_i64(i64::from(n)))
        && let Some(res) = exact_rat_pow_tcb(bv.a(), &exp)
    {
        return rat_to_expr(&res);
    }
    if n == 2 {
        Expr::func(FuncKind::Sqrt, vec![inner.clone()])
    } else {
        Expr::func(FuncKind::Root, vec![Expr::int(i64::from(n)), inner.clone()])
    }
}

fn rat_to_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

fn exact_rat_pow_tcb(base: &Rat, exp: &Rat) -> Option<Rat> {
    if exp.is_zero() {
        return (!base.is_zero()).then(Rat::one);
    }
    if base.is_zero() {
        return exp.is_positive().then(Rat::zero);
    }
    if exp.is_integer() {
        let k = i32::try_from(exp.numer().to_i64()?).ok()?;
        return (k.unsigned_abs() <= 24).then(|| base.checked_pow(k).ok())?;
    }
    let den = u32::try_from(exp.denom().to_i64()?).ok()?;
    let num = i32::try_from(exp.numer().to_i64()?).ok()?;
    if !(2..=12).contains(&den) || num.unsigned_abs() > 24 {
        return None;
    }
    let neg = base.is_negative();
    if neg && den.is_multiple_of(2) {
        return None;
    }
    let rn = int_nth_root_tcb(base.numer().abs().to_i64()?, den)?;
    let rd = int_nth_root_tcb(base.denom().to_i64()?, den)?;
    let signed = if neg {
        Int::from_i64(-rn)
    } else {
        Int::from_i64(rn)
    };
    let root = Rat::new(signed, Int::from_i64(rd)).ok()?;
    root.checked_pow(num).ok()
}

fn int_nth_root_tcb(val: i64, n: u32) -> Option<i64> {
    if val < 0 {
        return None;
    }
    if val <= 1 {
        return Some(val);
    }
    let target = i128::from(val);
    let mut lo: i128 = 1;
    let mut hi: i128 = (val as f64).powf(1.0 / f64::from(n)).ceil() as i128 + 2;
    while lo <= hi {
        let mid = lo + (hi - lo) / 2;
        let mut acc: i128 = 1;
        let mut ok = true;
        for _ in 0..n {
            match acc.checked_mul(mid) {
                Some(p) if p <= target => acc = p,
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && acc == target {
            return i64::try_from(mid).ok();
        }
        if ok && acc < target {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    None
}

fn substitute_many_tcb(expr: &Expr, bindings: &BTreeMap<SymbolId, Expr>) -> Expr {
    match expr {
        Expr::Symbol(s) => bindings.get(s).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Add(xs) => Expr::add(
            xs.iter()
                .map(|e| substitute_many_tcb(e, bindings))
                .collect(),
        ),
        Expr::Mul(xs) => Expr::mul(
            xs.iter()
                .map(|e| substitute_many_tcb(e, bindings))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            substitute_many_tcb(b, bindings),
            substitute_many_tcb(e, bindings),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| substitute_many_tcb(a, bindings))
                .collect(),
        ),
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter()
                .map(|a| substitute_many_tcb(a, bindings))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Checks real well-definedness on a closed constant expression, rejecting `1/0`, `0^0`,
/// and even roots of negative numbers.
fn defined_real_const(
    expr: &Expr,
    depth: usize,
    is_smooth: fn(&Expr) -> Option<bool>,
    is_nonzero: fn(&Expr) -> bool,
) -> bool {
    if depth > 48 {
        return false;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(MathConst::Pi | MathConst::E) => true,
        Expr::Add(xs) | Expr::Mul(xs) => xs
            .iter()
            .all(|e| defined_real_const(e, next, is_smooth, is_nonzero)),
        Expr::Pow(b, e) => defined_pow_real(b, e, next, is_smooth, is_nonzero),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            defined_real_const(&args[0], next, is_smooth, is_nonzero)
                && value(&args[0])
                    .and_then(|v| v.sign_real().ok())
                    .is_none_or(|s| !s.is_lt())
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            defined_real_const(&args[0], next, is_smooth, is_nonzero)
                && defined_real_const(&args[1], next, is_smooth, is_nonzero)
                && value(&args[0])
                    .filter(|d| d.b().is_zero() && d.a().is_integer())
                    .and_then(|d| d.a().numer().to_i64())
                    .is_some_and(|n| {
                        n >= 2
                            && (n % 2 != 0
                                || value(&args[1])
                                    .and_then(|v| v.sign_real().ok())
                                    .is_none_or(|s| !s.is_lt()))
                    })
        }
        Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
            defined_real_const(&args[0], next, is_smooth, is_nonzero)
        }
        _ => is_smooth(expr) == Some(true),
    }
}

fn defined_pow_real(
    b: &Expr,
    e: &Expr,
    next: usize,
    is_smooth: fn(&Expr) -> Option<bool>,
    is_nonzero: fn(&Expr) -> bool,
) -> bool {
    if !defined_real_const(b, next, is_smooth, is_nonzero)
        || !defined_real_const(e, next, is_smooth, is_nonzero)
    {
        return false;
    }
    if let Some(ev) = value(e)
        && ev.b().is_zero()
    {
        let er = ev.a();
        if let Some(bv) = value(b)
            && bv.b().is_zero()
        {
            let br = bv.a();
            if br.is_zero() && !er.is_positive() {
                return false;
            }
            if br.is_negative()
                && !er.is_integer()
                && er.denom().to_i64().is_some_and(|d| d % 2 == 0)
            {
                return false;
            }
            return true;
        }
        if !er.is_positive() && !is_nonzero(b) {
            return false;
        }
    }
    true
}

/// Independently verifies multi-binding bare `eval_at(body, v1, a1, ...)`.
pub(crate) fn check_bare_eval(
    ctx: &Ctx<'_>,
    step: &Step,
    args: &[Expr],
    is_smooth: fn(&Expr) -> Option<bool>,
    is_nonzero: fn(&Expr) -> bool,
    vals_match: fn(&Expr, &Expr) -> bool,
) -> Option<bool> {
    if ctx.active_domain.base_set != BaseSet::Real || args.len() < 3 || args.len().is_multiple_of(2)
    {
        return None;
    }
    let body = &args[0];
    let mut bindings = BTreeMap::new();
    for [var_e, val_e] in args[1..].as_chunks::<2>().0 {
        let Expr::Symbol(sym) = var_e else {
            return None;
        };
        if bindings.insert(sym.clone(), val_e.clone()).is_some() {
            return None;
        }
    }
    let expected = substitute_many_tcb(body, &bindings);
    let reduced = eval_exact_roots(&expected, 0);
    if !expected.free_symbols().is_empty() {
        let ok = eval::eval_diff_is_zero(&reduced, &step.after)
            || trig_equiv::equivalent(&reduced, &step.after)
            || calc_deriv_equiv::equivalent_in_domain(&reduced, &step.after, ctx.active_domain)
            || calc_deriv_equiv::equivalent_in_domain(&reduced, &step.after, &Domain::real());
        return Some(ok);
    }
    if !defined_real_const(&reduced, 0, is_smooth, is_nonzero) && is_smooth(&reduced) != Some(true)
    {
        return None;
    }
    Some(vals_match(&reduced, &step.after))
}
