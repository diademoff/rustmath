//! Core algebraic, trigonometric, and logarithmic expression utilities for `param_v43_trans`.
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};
use crate::poly::multivar::MultiPoly;
use crate::poly::unipoly::UniPoly;

/// Reverses an inequality operator, leaving `Eq` and `Neq` unchanged.
pub(super) fn flip_op(op: RelOp) -> RelOp {
    match op {
        RelOp::Lt => RelOp::Gt,
        RelOp::Gt => RelOp::Lt,
        RelOp::Le => RelOp::Ge,
        RelOp::Ge => RelOp::Le,
        RelOp::Eq | RelOp::Neq => op,
    }
}

/// Evaluates whether a sign ordering satisfies a comparison operator.
pub(super) fn rel_holds(op: RelOp, ord: Ordering) -> bool {
    match op {
        RelOp::Eq => ord == Ordering::Equal,
        RelOp::Neq => ord != Ordering::Equal,
        RelOp::Lt => ord == Ordering::Less,
        RelOp::Le => ord != Ordering::Greater,
        RelOp::Gt => ord == Ordering::Greater,
        RelOp::Ge => ord != Ordering::Less,
    }
}

/// Builds a canonical `Expr` from an exact `Rat`.
pub(super) fn rat_to_expr(r: &Rat) -> Expr {
    if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    }
}

/// Builds `lhs - rhs`.
pub(super) fn diff_expr(lhs: &Expr, rhs: &Expr) -> Expr {
    Expr::add(vec![
        lhs.clone(),
        Expr::mul(vec![Expr::int(-1), rhs.clone()]),
    ])
}

/// Builds `-expr`, canonicalized when possible.
pub(super) fn neg_expr(expr: Expr) -> Expr {
    let raw = Expr::mul(vec![Expr::int(-1), expr]);
    canon(&raw).unwrap_or(raw)
}

/// Canonicalizes an expression, falling back to `expr` on budget refusal.
pub(super) fn clean_expr(expr: Expr) -> Expr {
    canon(&expr).unwrap_or(expr)
}

/// Extracts an exact rational constant from a constant expression.
pub(super) fn as_exact_rat(expr: &Expr) -> Option<Rat> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let surd = QuadSurd::try_from_expr(expr).ok()??;
    surd.b().is_zero().then(|| surd.a().clone())
}

/// Extracts an exact `i64` integer from a constant expression.
pub(super) fn as_exact_i64(expr: &Expr) -> Option<i64> {
    let r = as_exact_rat(expr)?;
    r.is_integer().then(|| r.numer().to_i64())?
}

/// Extracts `q` when `expr == q * pi` for rational `q` (including `0`).
pub(super) fn pi_multiple_rat(expr: &Expr) -> Option<Rat> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    if let Some(r) = as_exact_rat(expr) {
        return r.is_zero().then(Rat::zero);
    }
    let pi_sym = SymbolId::new("__pi_unit");
    let replaced = replace_pi(expr, &pi_sym);
    let uni = UniPoly::from_expr(&replaced, &pi_sym).ok()??;
    if uni.degree() == Some(1) && uni.coeff(0).is_zero() {
        Some(uni.coeff(1))
    } else {
        None
    }
}

fn replace_pi(expr: &Expr, sym: &SymbolId) -> Expr {
    match expr {
        Expr::Const(MathConst::Pi) => Expr::Symbol(sym.clone()),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| replace_pi(c, sym)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| replace_pi(c, sym)).collect()),
        Expr::Pow(b, e) => Expr::pow(replace_pi(b, sym), replace_pi(e, sym)),
        Expr::Func(k, xs) => Expr::func(*k, xs.iter().map(|c| replace_pi(c, sym)).collect()),
        _ => expr.clone(),
    }
}

/// Builds canonical `q * pi`.
pub(super) fn pi_expr(q: &Rat) -> Expr {
    if q.is_zero() {
        return Expr::int(0);
    }
    if q.is_one() {
        return Expr::constant(MathConst::Pi);
    }
    clean_expr(Expr::mul(vec![
        rat_to_expr(q),
        Expr::constant(MathConst::Pi),
    ]))
}

/// Evaluates `sin(q * pi)` or `cos(q * pi)` as an exact `QuadSurd` on the standard angle grid.
pub(super) fn trig_pi_rat(kind: FuncKind, q: &Rat) -> Option<QuadSurd> {
    let shift = match kind {
        FuncKind::Sin => q.clone(),
        FuncKind::Cos => {
            let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
            half.checked_sub(q).ok()?
        }
        _ => return None,
    };
    let scaled = shift.checked_mul(&Rat::from_i64(12)).ok()?;
    if !scaled.is_integer() {
        return None;
    }
    let m = scaled.numer().to_i64()?.rem_euclid(24);
    sin_twelfth_pi(m)
}

fn sin_twelfth_pi(m: i64) -> Option<QuadSurd> {
    let (neg, q) = if m > 12 { (true, 24 - m) } else { (false, m) };
    let r = if q > 6 { 12 - q } else { q };
    let half = Rat::new(Int::one(), Int::from_i64(2)).ok()?;
    let val = match r {
        0 => QuadSurd::from_rat(&Rat::zero()),
        2 => QuadSurd::from_rat(&half),
        3 => QuadSurd::new(Rat::zero(), half, Int::from_i64(2)).ok()?,
        4 => QuadSurd::new(Rat::zero(), half, Int::from_i64(3)).ok()?,
        6 => QuadSurd::from_rat(&Rat::one()),
        _ => return None,
    };
    if neg {
        val.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1)))
            .ok()
    } else {
        Some(val)
    }
}

/// Evaluates `tan(q * pi)` or `cot(q * pi)` as an exact `QuadSurd` on the standard angle grid.
pub(super) fn tan_cot_pi_rat(is_tan: bool, q: &Rat) -> Option<QuadSurd> {
    let s = trig_pi_rat(FuncKind::Sin, q)?;
    let c = trig_pi_rat(FuncKind::Cos, q)?;
    if is_tan {
        (!c.is_zero()).then(|| s.checked_div(&c).ok()).flatten()
    } else {
        (!s.is_zero()).then(|| c.checked_div(&s).ok()).flatten()
    }
}

/// Recursively substitutes `var -> replacement` inside `expr`.
pub(super) fn subst_expr(expr: &Expr, var: &SymbolId, repl: &Expr) -> Expr {
    subst_depth(expr, var, repl, 0)
}

fn subst_depth(expr: &Expr, var: &SymbolId, repl: &Expr, depth: usize) -> Expr {
    if depth > 96 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Symbol(s) if s == var => repl.clone(),
        Expr::Add(xs) => Expr::add(xs.iter().map(|c| subst_depth(c, var, repl, next)).collect()),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|c| subst_depth(c, var, repl, next)).collect()),
        Expr::Pow(b, e) => Expr::pow(
            subst_depth(b, var, repl, next),
            subst_depth(e, var, repl, next),
        ),
        Expr::Func(k, xs) => Expr::func(
            *k,
            xs.iter().map(|c| subst_depth(c, var, repl, next)).collect(),
        ),
        Expr::Rel(op, l, r) => Expr::rel(
            *op,
            subst_depth(l, var, repl, next),
            subst_depth(r, var, repl, next),
        ),
        Expr::System(xs) => {
            Expr::system(xs.iter().map(|c| subst_depth(c, var, repl, next)).collect())
        }
        Expr::FuncCall { name, order, args } => Expr::func_call(
            name.clone(),
            *order,
            args.iter()
                .map(|c| subst_depth(c, var, repl, next))
                .collect(),
        ),
        _ => expr.clone(),
    }
}

/// Simplifies `num / den` as a clean symbolic expression in `param`.
pub(super) fn poly_ratio_expr(num: &UniPoly, den: &UniPoly, param: &SymbolId) -> Option<Expr> {
    if den.is_zero() {
        return None;
    }
    if num.is_zero() {
        return Some(Expr::int(0));
    }
    let g = num.checked_gcd(den).ok()?;
    let (n2, _) = num.checked_div_rem(&g).ok()?;
    let (d2, _) = den.checked_div_rem(&g).ok()?;
    let (n_final, d_final) = if d2.leading_coeff().is_some_and(Rat::is_negative) {
        (n2.checked_neg().ok()?, d2.checked_neg().ok()?)
    } else {
        (n2, d2)
    };
    if d_final.degree() == Some(0) {
        let inv = d_final.coeff(0).checked_recip().ok()?;
        return Some(clean_expr(n_final.checked_scale(&inv).ok()?.to_expr(param)));
    }
    let raw = Expr::mul(vec![
        n_final.to_expr(param),
        Expr::pow(d_final.to_expr(param), Expr::int(-1)),
    ]);
    Some(clean_expr(raw))
}

/// Converts a `MultiPoly` univariate in `param` into a `UniPoly`.
pub(super) fn mp_to_uni(mp: &MultiPoly, param: &SymbolId) -> Option<UniPoly> {
    UniPoly::from_expr(&mp.to_expr(), param).ok()?
}

/// Builds `log_b(arg)` using `ln` for `e` and simplifying exact rational log powers.
pub(super) fn make_log_expr(arg: Expr, base: &Expr) -> Expr {
    if matches!(base, Expr::Const(MathConst::E)) {
        return clean_expr(Expr::ln(arg));
    }
    if let (Some(a_r), Some(b_r)) = (as_exact_rat(&arg), as_exact_rat(base))
        && let Some(k) = exact_rat_log(&a_r, &b_r)
    {
        return rat_to_expr(&k);
    }
    clean_expr(Expr::log(arg, base.clone()))
}

/// Returns exact rational `k` if `base^k == arg` for small integer or half-integer `k`.
pub(super) fn exact_rat_log(arg: &Rat, base: &Rat) -> Option<Rat> {
    if !arg.is_positive() || !base.is_positive() || base.is_one() {
        return None;
    }
    if arg.is_one() {
        return Some(Rat::zero());
    }
    for k in -8_i32..=8 {
        if base.checked_pow(k).ok().as_ref() == Some(arg) {
            return Some(Rat::from_i64(i64::from(k)));
        }
    }
    if let Ok(arg_sq) = arg.checked_mul(arg) {
        for k in [-7_i32, -5, -3, -1, 1, 3, 5, 7] {
            if base.checked_pow(k).ok().as_ref() == Some(&arg_sq) {
                return Rat::new(Int::from_i64(i64::from(k)), Int::from_i64(2)).ok();
            }
        }
    }
    None
}
