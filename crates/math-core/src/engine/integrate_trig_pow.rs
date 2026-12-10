//! Unified integration of `c * sin(a*x)^m * cos(a*x)^n` for integer `m, n`.
//!
//! Normalizes products of `sin`, `cos`, `tan`, `cot`, `sec`, `csc` with common
//! linear argument `+-a*x` (applying odd/even parity) and dispatches:
//! - odd `m` or odd `n`: exact `u = cos(a*x)` / `u = sin(a*x)` substitution;
//! - even `m, n` with negative exponent: `tan`/`cot` substitution or reduction;
//! - even `m >= 0, n >= 0`: Pythagorean expansion + power reduction.

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, NumError, Rat};

use super::integrate::{self, SubstTrace};
use super::integrate_trig_pow_even::integrate_even_pair;

const MAX_ABS_EXP: i64 = 10;

struct TrigPow {
    scale: Rat,
    slope: Rat,
    arg: Expr,
    m: i64,
    n: i64,
}

/// Returns a verified `u`-substitution trace for odd-power or pure `csc^(2k)`/`sec^(2k)` forms.
pub(crate) fn subst_trace(body: &Expr, var: &SymbolId) -> Result<Option<SubstTrace>, Unsupported> {
    let Some(tp) = parse(body, var)? else {
        return Ok(None);
    };
    if tp.m == 0 && tp.n == 0 {
        return Ok(None);
    }
    if tp.m.rem_euclid(2) == 1 || tp.n.rem_euclid(2) == 1 {
        return odd_subst_trace(body, var, &tp);
    }
    if tp.m <= -2 && tp.n == 0 {
        return recip_even_subst_trace(body, var, &tp, true);
    }
    if tp.n <= -2 && tp.m == 0 {
        return recip_even_subst_trace(body, var, &tp, false);
    }
    Ok(None)
}

/// Integrates any `c * sin(a*x)^m * cos(a*x)^n` form directly (including even-even & `tan^(2k)`/`cot^(2k)`).
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(trace) = subst_trace(body, var)? {
        return Ok(Some(trace.result));
    }
    let Some(tp) = parse(body, var)? else {
        return Ok(None);
    };
    if tp.m == 0 && tp.n == 0 {
        return Ok(None);
    }
    let raw = integrate_even_pair(&tp.arg, &tp.slope, var, tp.m, tp.n)?;
    let Some(raw) = raw else {
        return Ok(None);
    };
    Ok(Some(canon(&scaled(raw, &tp.scale))?))
}

fn parse(body: &Expr, var: &SymbolId) -> Result<Option<TrigPow>, Unsupported> {
    let mut scale = Rat::one();
    let mut slope: Option<Rat> = None;
    let mut m: i64 = 0;
    let mut n: i64 = 0;
    let mut saw_trig = false;
    for factor in flat_mul(body) {
        if !factor.free_symbols().contains(var) {
            let Some(r) = const_rat(&factor) else {
                return Ok(None);
            };
            scale = scale.checked_mul(&r).map_err(num)?;
            continue;
        }
        let Some((kind, arg, power)) = trig_factor(&factor) else {
            return Ok(None);
        };
        if !within_exp_cap(power) {
            return Ok(None);
        }
        let Some((a, b)) = integrate::linear_slope(&arg, var) else {
            return Ok(None);
        };
        if !b.is_zero() || a.is_zero() {
            return Ok(None);
        }
        let neg_arg = a.is_negative();
        let abs_a = if neg_arg { a.neg_val() } else { a };
        if let Some(prev) = &slope
            && *prev != abs_a
        {
            return Ok(None);
        }
        slope = Some(abs_a);
        if neg_arg && is_odd_func(kind) && power.rem_euclid(2) == 1 {
            scale = scale.neg_val();
        }
        let (dm, dn) = trig_exponents(kind, power);
        m = m.saturating_add(dm);
        n = n.saturating_add(dn);
        saw_trig = true;
    }
    let Some(slope) = slope.filter(|_| saw_trig) else {
        return Ok(None);
    };
    if !within_exp_cap(m) || !within_exp_cap(n) || (m == 0 && n == 0) || handled_by_table_trig(m, n)
    {
        return Ok(None);
    }
    let arg = canon(&Expr::mul(vec![
        rat_to_expr(&slope),
        Expr::Symbol(var.clone()),
    ]))?;
    Ok(Some(TrigPow {
        scale,
        slope,
        arg,
        m,
        n,
    }))
}

fn odd_subst_trace(
    body: &Expr,
    var: &SymbolId,
    tp: &TrigPow,
) -> Result<Option<SubstTrace>, Unsupported> {
    let use_cos = choose_cos_sub(tp.m, tp.n);
    let u = integrate::fresh(var, &[body]);
    let u_sym = Expr::Symbol(u.clone());
    let (inner, diff_sign, k, p) = if use_cos {
        (
            Expr::func(FuncKind::Cos, vec![tp.arg.clone()]),
            Rat::from_i64(-1),
            (tp.m - 1) / 2,
            tp.n,
        )
    } else {
        (
            Expr::func(FuncKind::Sin, vec![tp.arg.clone()]),
            Rat::one(),
            (tp.n - 1) / 2,
            tp.m,
        )
    };
    let coeff = tp
        .scale
        .checked_div(&tp.slope)
        .map_err(num)?
        .checked_mul(&diff_sign)
        .map_err(num)?;
    let one_minus_u2 = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(u_sym.clone(), Expr::int(2))]),
    ]);
    let mut factors = vec![rat_to_expr(&coeff)];
    if p != 0 {
        factors.push(pow_expr(u_sym.clone(), p));
    }
    if k != 0 {
        factors.push(pow_expr(one_minus_u2, k));
    }
    let reduced = canon(&Expr::mul(factors))?;
    let primitive = canon(&scaled(integrate_u_pow_one_minus_u2(p, k, &u_sym)?, &coeff))?;
    let result = canon(&super::integrate::replace(&primitive, &u_sym, &inner))?;
    let differential = canon(&Expr::mul(vec![
        rat_to_expr(&tp.slope.checked_mul(&diff_sign).map_err(num)?),
        Expr::func(
            if use_cos {
                FuncKind::Sin
            } else {
                FuncKind::Cos
            },
            vec![tp.arg.clone()],
        ),
    ]))?;
    Ok(Some(SubstTrace {
        var: u,
        inner,
        differential,
        reduced,
        primitive,
        result,
    }))
}

fn choose_cos_sub(m: i64, n: i64) -> bool {
    let m_odd = m.rem_euclid(2) == 1;
    let n_odd = n.rem_euclid(2) == 1;
    if m_odd && !n_odd {
        return true;
    }
    if n_odd && !m_odd {
        return false;
    }
    if m >= 1 && n < 1 {
        return true;
    }
    if n >= 1 && m < 1 {
        return false;
    }
    (m - 1).abs() <= (n - 1).abs()
}

fn recip_even_subst_trace(
    body: &Expr,
    var: &SymbolId,
    tp: &TrigPow,
    is_sin: bool,
) -> Result<Option<SubstTrace>, Unsupported> {
    let exp = if is_sin { -tp.m } else { -tp.n };
    if exp < 2 || exp % 2 != 0 {
        return Ok(None);
    }
    let k = (exp / 2) - 1;
    let u = integrate::fresh(var, &[body]);
    let u_sym = Expr::Symbol(u.clone());
    let (inner_fn, sign) = if is_sin {
        (FuncKind::Cot, Rat::from_i64(-1))
    } else {
        (FuncKind::Tan, Rat::one())
    };
    let inner = Expr::func(inner_fn, vec![tp.arg.clone()]);
    let coeff = tp
        .scale
        .checked_div(&tp.slope)
        .map_err(num)?
        .checked_mul(&sign)
        .map_err(num)?;
    let one_plus_u2 = Expr::add(vec![Expr::int(1), Expr::pow(u_sym.clone(), Expr::int(2))]);
    let reduced = canon(&scaled(pow_expr(one_plus_u2, k), &coeff))?;
    let mut terms = Vec::new();
    for j in 0..=k {
        let c = binom(k, j)?
            .checked_div(&Rat::from_i64(2 * j + 1))
            .map_err(num)?;
        terms.push(scaled(pow_expr(u_sym.clone(), 2 * j + 1), &c));
    }
    let primitive = canon(&scaled(Expr::add(terms), &coeff))?;
    let result = canon(&super::integrate::replace(&primitive, &u_sym, &inner))?;
    let differential = canon(&Expr::mul(vec![
        rat_to_expr(&tp.slope.checked_mul(&sign).map_err(num)?),
        Expr::pow(
            Expr::func(
                if is_sin { FuncKind::Sin } else { FuncKind::Cos },
                vec![tp.arg.clone()],
            ),
            Expr::int(-2),
        ),
    ]))?;
    Ok(Some(SubstTrace {
        var: u,
        inner,
        differential,
        reduced,
        primitive,
        result,
    }))
}

/// Integrates `u^p * (1 - u^2)^k` for arbitrary integers `p, k` (`|p|, |k| <= 10`).
fn integrate_u_pow_one_minus_u2(p: i64, k: i64, u: &Expr) -> Result<Expr, Unsupported> {
    if k >= 0 {
        let mut terms = Vec::new();
        for j in 0..=k {
            let mut c = binom(k, j)?;
            if j % 2 == 1 {
                c = c.neg_val();
            }
            terms.push(scaled(integrate_u_power(p + 2 * j, u)?, &c));
        }
        return Ok(Expr::add(terms));
    }
    let s = -k;
    if p < 0 {
        // 1 / (u^r * (1 - u^2)^s) = 1 / (u^r * (1 - u^2)^(s-1)) + 1 / (u^(r-2) * (1 - u^2)^s).
        let a = integrate_u_pow_one_minus_u2(p, k + 1, u)?;
        let b = integrate_u_pow_one_minus_u2(p + 2, k, u)?;
        return Ok(Expr::add(vec![a, b]));
    }
    if p >= 2 {
        // u^p / (1 - u^2)^s = u^(p-2) / (1 - u^2)^s - u^(p-2) / (1 - u^2)^(s-1).
        let a = integrate_u_pow_one_minus_u2(p - 2, k, u)?;
        let b = integrate_u_pow_one_minus_u2(p - 2, k + 1, u)?;
        return Ok(Expr::add(vec![a, Expr::mul(vec![Expr::int(-1), b])]));
    }
    let one_minus_u2 = Expr::add(vec![
        Expr::int(1),
        Expr::mul(vec![Expr::int(-1), Expr::pow(u.clone(), Expr::int(2))]),
    ]);
    if p == 1 {
        return Ok(if s == 1 {
            Expr::mul(vec![Expr::rat(-1, 2), ln_abs(one_minus_u2)])
        } else {
            let scale = Rat::new(Int::one(), Int::from_i64(2 * (s - 1))).map_err(num)?;
            scaled(Expr::pow(one_minus_u2, Expr::int(1 - s)), &scale)
        });
    }
    integrate_inv_one_minus_u2_pow(s, u, &one_minus_u2)
}

fn integrate_inv_one_minus_u2_pow(
    s: i64,
    u: &Expr,
    one_minus_u2: &Expr,
) -> Result<Expr, Unsupported> {
    if s == 1 {
        let plus = Expr::add(vec![Expr::int(1), u.clone()]);
        let minus = Expr::add(vec![
            Expr::int(1),
            Expr::mul(vec![Expr::int(-1), u.clone()]),
        ]);
        return Ok(Expr::mul(vec![
            Expr::rat(1, 2),
            Expr::add(vec![
                ln_abs(plus),
                Expr::mul(vec![Expr::int(-1), ln_abs(minus)]),
            ]),
        ]));
    }
    let lead = Rat::new(Int::one(), Int::from_i64(2 * (s - 1))).map_err(num)?;
    let rec = Rat::new(Int::from_i64(2 * s - 3), Int::from_i64(2 * s - 2)).map_err(num)?;
    let term = Expr::mul(vec![
        rat_to_expr(&lead),
        u.clone(),
        Expr::pow(one_minus_u2.clone(), Expr::int(1 - s)),
    ]);
    let tail = integrate_inv_one_minus_u2_pow(s - 1, u, one_minus_u2)?;
    Ok(Expr::add(vec![term, scaled(tail, &rec)]))
}

fn integrate_u_power(exp: i64, u: &Expr) -> Result<Expr, Unsupported> {
    if exp == -1 {
        return Ok(ln_abs(u.clone()));
    }
    let next = exp + 1;
    let coeff = Rat::new(Int::one(), Int::from_i64(next)).map_err(num)?;
    Ok(scaled(pow_expr(u.clone(), next), &coeff))
}

fn trig_factor(expr: &Expr) -> Option<(FuncKind, Expr, i64)> {
    match expr {
        Expr::Func(kind, args) if is_trig_kind(*kind) && args.len() == 1 => {
            Some((*kind, args[0].clone(), 1))
        }
        Expr::Pow(base, exp) => {
            let Expr::Func(kind, args) = base.as_ref() else {
                return None;
            };
            if !is_trig_kind(*kind) || args.len() != 1 {
                return None;
            }
            let r = const_rat(exp)?;
            if !r.is_integer() {
                return None;
            }
            Some((*kind, args[0].clone(), r.numer().to_i64()?))
        }
        _ => None,
    }
}

fn is_trig_kind(kind: FuncKind) -> bool {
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

fn is_odd_func(kind: FuncKind) -> bool {
    matches!(
        kind,
        FuncKind::Sin | FuncKind::Tan | FuncKind::Cot | FuncKind::Csc
    )
}

fn trig_exponents(kind: FuncKind, p: i64) -> (i64, i64) {
    match kind {
        FuncKind::Sin => (p, 0),
        FuncKind::Cos => (0, p),
        FuncKind::Tan => (p, -p),
        FuncKind::Cot => (-p, p),
        FuncKind::Sec => (0, -p),
        FuncKind::Csc => (-p, 0),
        _ => (0, 0),
    }
}

fn flat_mul(expr: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    push_mul(expr, &mut out);
    out
}

fn within_exp_cap(exp: i64) -> bool {
    exp.unsigned_abs() <= u64::try_from(MAX_ABS_EXP).unwrap_or(10)
}

fn handled_by_table_trig(m: i64, n: i64) -> bool {
    (m == 0 && (1..=5).contains(&n))
        || (n == 0 && (1..=5).contains(&m))
        || matches!((m, n), (2, -2) | (3, -3) | (-2, 2) | (-3, 3))
}

fn push_mul(expr: &Expr, out: &mut Vec<Expr>) {
    match expr {
        Expr::Mul(items) => items.iter().for_each(|i| push_mul(i, out)),
        Expr::Pow(base, exp)
            if let Some(p) = const_rat(exp)
                .filter(Rat::is_integer)
                .and_then(|r| r.numer().to_i64()) =>
        {
            match base.as_ref() {
                Expr::Mul(items) => {
                    for item in items {
                        push_mul(&Expr::pow(item.clone(), Expr::int(p)), out);
                    }
                }
                Expr::Pow(inner, inner_exp)
                    if let Some(q) = const_rat(inner_exp)
                        .filter(Rat::is_integer)
                        .and_then(|r| r.numer().to_i64()) =>
                {
                    if let Some(prod) = p.checked_mul(q) {
                        push_mul(&Expr::pow(inner.as_ref().clone(), Expr::int(prod)), out);
                    } else {
                        out.push(expr.clone());
                    }
                }
                _ => out.push(expr.clone()),
            }
        }
        other => out.push(other.clone()),
    }
}

fn const_rat(expr: &Expr) -> Option<Rat> {
    as_rat(expr).or_else(|| canon(expr).ok().and_then(|e| as_rat(&e)))
}

pub(super) fn binom(n: i64, k: i64) -> Result<Rat, Unsupported> {
    let mut acc = Rat::one();
    for i in 1..=k {
        acc = acc
            .checked_mul(&Rat::from_i64(n - i + 1))
            .map_err(num)?
            .checked_div(&Rat::from_i64(i))
            .map_err(num)?;
    }
    Ok(acc)
}

pub(super) fn pow_expr(base: Expr, exp: i64) -> Expr {
    if exp == 1 {
        base
    } else if exp == 0 {
        Expr::int(1)
    } else {
        Expr::pow(base, Expr::int(exp))
    }
}

pub(super) fn scaled(value: Expr, scale: &Rat) -> Expr {
    if scale.is_one() {
        value
    } else {
        Expr::mul(vec![rat_to_expr(scale), value])
    }
}

fn ln_abs(value: Expr) -> Expr {
    Expr::ln(Expr::func(FuncKind::Abs, vec![value]))
}

pub(super) fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
