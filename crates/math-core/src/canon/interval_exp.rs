//! Exact ordering helpers for exponential (`b^e`) and logarithmic (`log_b(a)`)
//! interval endpoints with rational bases and quadratic-surd exponents.

#![forbid(unsafe_code)]

use core::cmp::Ordering;

use crate::ast::{Expr, FuncKind};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

fn as_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(v) => Some(Rat::from_int(v.clone())),
        Expr::Rat(v) => Some(v.clone()),
        _ => None,
    }
}

fn neg_surd(s: &QuadSurd) -> Option<QuadSurd> {
    s.checked_mul(&QuadSurd::from_rat(&Rat::from_i64(-1))).ok()
}

/// Extracts `sign * b^e` with `sign in {-1, +1}`, rational `b > 1`, `QuadSurd` `e`.
fn as_signed_exp(expr: &Expr) -> Option<(bool, Rat, QuadSurd)> {
    if let Expr::Mul(xs) = expr
        && xs.len() == 2
        && as_rat(&xs[0]) == Some(Rat::from_i64(-1))
        && let Some((neg, b, e)) = as_signed_exp(&xs[1])
    {
        return Some((!neg, b, e));
    }
    if let Expr::Pow(base, exp) = expr
        && let Some(b) = as_rat(base)
        && b.is_positive()
        && !b.is_one()
        && let Ok(Some(e)) = QuadSurd::try_from_expr(exp)
    {
        return if b > Rat::one() {
            Some((false, b, e))
        } else {
            let inv = Rat::one().checked_div(&b).ok()?;
            Some((false, inv, neg_surd(&e)?))
        };
    }
    if let Expr::Func(FuncKind::Root, args) = expr
        && args.len() == 2
        && let Some(n) = as_rat(&args[0])
            .filter(Rat::is_integer)
            .and_then(|r| r.numer().to_i64())
            .filter(|&n| n >= 2)
        && let Some(b) = as_rat(&args[1])
        && b.is_positive()
        && !b.is_one()
    {
        let inv_n = Rat::new(Int::one(), Int::from_i64(n)).ok()?;
        let e = QuadSurd::from_rat(&inv_n);
        return if b > Rat::one() {
            Some((false, b, e))
        } else {
            let inv = Rat::one().checked_div(&b).ok()?;
            Some((false, inv, neg_surd(&e)?))
        };
    }
    None
}

fn rat_pow_i32(base: &Rat, exp: i32) -> Option<Rat> {
    if exp == 0 {
        return Some(Rat::one());
    }
    if exp > 0 {
        base.checked_pow(exp).ok()
    } else {
        let p = base.checked_pow(-exp).ok()?;
        Rat::one().checked_div(&p).ok()
    }
}

/// Checks if positive rational `val` equals `base^r` for small rational `r`.
fn exact_rat_log(val: &Rat, base: &Rat) -> Option<Rat> {
    if !val.is_positive() || *base <= Rat::one() {
        return None;
    }
    if val.is_one() {
        return Some(Rat::zero());
    }
    for d in 1i32..=6 {
        let vp = val.checked_pow(d).ok()?;
        for n in -16i32..=16 {
            if let Some(bp) = rat_pow_i32(base, n)
                && bp == vp
            {
                return Rat::new(Int::from_i64(i64::from(n)), Int::from_i64(i64::from(d))).ok();
            }
        }
    }
    None
}

/// Compares `b^e` (`b > 1`) against a `QuadSurd` `s`.
fn cmp_exp_vs_surd(b: &Rat, e: &QuadSurd, s: &QuadSurd) -> Option<Ordering> {
    if s.sign_real().ok()? != Ordering::Greater {
        return Some(Ordering::Greater);
    }
    if *s == QuadSurd::from_rat(&Rat::one()) {
        return e.sign_real().ok();
    }
    if s.b().is_zero() {
        if let Some(r) = exact_rat_log(s.a(), b) {
            return e.cmp_real(&QuadSurd::from_rat(&r)).ok();
        }
        if e.b().is_zero()
            && let Some(p) = e.a().numer().to_i64().and_then(|v| i32::try_from(v).ok())
            && let Some(q) = e.a().denom().to_i64().and_then(|v| i32::try_from(v).ok())
            && p.abs() <= 16
            && (1..=12).contains(&q)
        {
            let lhs_q = rat_pow_i32(b, p)?;
            let rhs_q = s.a().checked_pow(q).ok()?;
            return Some(lhs_q.cmp(&rhs_q));
        }
    }
    // Check if `s^2` is an exact rational power of `b` (`s = sqrt(r)`).
    if let Ok(sq) = s.checked_mul(s)
        && sq.b().is_zero()
        && let Some(r2) = exact_rat_log(sq.a(), b)
    {
        let half = r2.checked_div(&Rat::from_i64(2)).ok()?;
        return e.cmp_real(&QuadSurd::from_rat(&half)).ok();
    }
    // Integer floor/ceil bracket for irrational `e`: `b^n <= b^e <= b^{n+1}`.
    for n in -12i32..=12 {
        let lo = QuadSurd::from_rat(&Rat::from_i64(i64::from(n)));
        let hi = QuadSurd::from_rat(&Rat::from_i64(i64::from(n + 1)));
        if e.cmp_real(&lo).ok()? != Ordering::Less && e.cmp_real(&hi).ok()? != Ordering::Greater {
            let b_lo = QuadSurd::from_rat(&rat_pow_i32(b, n)?);
            let b_hi = QuadSurd::from_rat(&rat_pow_i32(b, n + 1)?);
            if s.cmp_real(&b_lo).ok()? == Ordering::Less {
                return Some(Ordering::Greater);
            }
            if s.cmp_real(&b_hi).ok()? == Ordering::Greater {
                return Some(Ordering::Less);
            }
            return None;
        }
    }
    None
}

fn cmp_same_sign_exp(b1: &Rat, e1: &QuadSurd, b2: &Rat, e2: &QuadSurd) -> Option<Ordering> {
    if b1 == b2 {
        return e1.cmp_real(e2).ok();
    }
    if let Some(k) = exact_rat_log(b2, b1) {
        let rhs_e = e2.checked_mul(&QuadSurd::from_rat(&k)).ok()?;
        return e1.cmp_real(&rhs_e).ok();
    }
    if let Some(k) = exact_rat_log(b1, b2) {
        let lhs_e = e1.checked_mul(&QuadSurd::from_rat(&k)).ok()?;
        return lhs_e.cmp_real(e2).ok();
    }
    None
}

/// Compares `log_b(a)` against a rational `q` (`b > 0, b != 1, a > 0`).
fn cmp_log_vs_rat(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    let parse_log = |e: &Expr| match e {
        Expr::Func(FuncKind::Log, args) if args.len() == 2 => {
            Some((as_rat(&args[0])?, as_rat(&args[1])?))
        }
        Expr::Func(FuncKind::Log10, args) if args.len() == 1 => {
            Some((as_rat(&args[0])?, Rat::from_i64(10)))
        }
        _ => None,
    };
    if let Some((a, b)) = parse_log(lhs)
        && let Some(q) = as_rat(rhs)
    {
        return cmp_log_rat_inner(&a, &b, &q);
    }
    if let Some((a, b)) = parse_log(rhs)
        && let Some(q) = as_rat(lhs)
    {
        return cmp_log_rat_inner(&a, &b, &q).map(Ordering::reverse);
    }
    None
}

fn cmp_log_rat_inner(a: &Rat, b: &Rat, q: &Rat) -> Option<Ordering> {
    if !a.is_positive() || !b.is_positive() || b.is_one() {
        return None;
    }
    let p = i32::try_from(q.numer().to_i64()?).ok()?;
    let d = i32::try_from(q.denom().to_i64()?).ok()?;
    if p.abs() > 16 || !(1..=12).contains(&d) {
        return None;
    }
    let ord = a.checked_pow(d).ok()?.cmp(&rat_pow_i32(b, p)?);
    Some(if *b < Rat::one() { ord.reverse() } else { ord })
}

/// Exact comparison for signed exponential (`±b^e`) and log-vs-rational endpoints.
pub(super) fn cmp_pos_exp(lhs: &Expr, rhs: &Expr) -> Option<Ordering> {
    if let Some(ord) = cmp_log_vs_rat(lhs, rhs) {
        return Some(ord);
    }
    match (as_signed_exp(lhs), as_signed_exp(rhs)) {
        (Some((n1, b1, e1)), Some((n2, b2, e2))) => match (n1, n2) {
            (true, false) => Some(Ordering::Less),
            (false, true) => Some(Ordering::Greater),
            (false, false) => cmp_same_sign_exp(&b1, &e1, &b2, &e2),
            (true, true) => cmp_same_sign_exp(&b1, &e1, &b2, &e2).map(Ordering::reverse),
        },
        (Some((neg, b, e)), None) => {
            let s = QuadSurd::try_from_expr(rhs).ok()??;
            if !neg {
                cmp_exp_vs_surd(&b, &e, &s)
            } else {
                cmp_exp_vs_surd(&b, &e, &neg_surd(&s)?).map(Ordering::reverse)
            }
        }
        (None, Some((neg, b, e))) => {
            let s = QuadSurd::try_from_expr(lhs).ok()??;
            if !neg {
                cmp_exp_vs_surd(&b, &e, &s).map(Ordering::reverse)
            } else {
                cmp_exp_vs_surd(&b, &e, &neg_surd(&s)?)
            }
        }
        (None, None) => None,
    }
}
