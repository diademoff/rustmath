//! Even-power trigonometric integration (`sin^m * cos^n`, `tan^(2k)`, `cot^(2k)`, `csc^(2k)`, `sec^(2k)`).

#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::num::Rat;

use super::integrate_trig_ext;
use super::integrate_trig_pow::{binom, num, pow_expr, scaled};

/// Integrates `sin(arg)^m * cos(arg)^n` for even integer exponents `m, n`.
pub(super) fn integrate_even_pair(
    arg: &Expr,
    slope: &Rat,
    var: &SymbolId,
    m: i64,
    n: i64,
) -> Result<Option<Expr>, Unsupported> {
    if m.rem_euclid(2) != 0 || n.rem_euclid(2) != 0 {
        return Ok(None);
    }
    let x = Expr::Symbol(var.clone());
    if m == 0 && n == 0 {
        return Ok(Some(x));
    }
    if m > 0 && n == -m {
        return Ok(Some(integrate_tan_cot_even(arg, slope, &x, m, false)?));
    }
    if n > 0 && m == -n {
        return Ok(Some(integrate_tan_cot_even(arg, slope, &x, n, true)?));
    }
    if m >= 0 && n >= 0 {
        return integrate_nonneg_even(arg, slope, &x, m, n).map(Some);
    }
    if m < 0 && n < 0 {
        let Some(a) = integrate_even_pair(arg, slope, var, m + 2, n)? else {
            return Ok(None);
        };
        let Some(b) = integrate_even_pair(arg, slope, var, m, n + 2)? else {
            return Ok(None);
        };
        return Ok(Some(Expr::add(vec![a, b])));
    }
    if m > 0 && n < 0 {
        return expand_mixed_even(arg, slope, var, m, n, true);
    }
    if n > 0 && m < 0 {
        return expand_mixed_even(arg, slope, var, n, m, false);
    }
    if m < 0 && n == 0 {
        return Ok(Some(integrate_recip_even_direct(arg, slope, -m, true)?));
    }
    if n < 0 && m == 0 {
        return Ok(Some(integrate_recip_even_direct(arg, slope, -n, false)?));
    }
    Ok(None)
}

fn expand_mixed_even(
    arg: &Expr,
    slope: &Rat,
    var: &SymbolId,
    pos_exp: i64,
    neg_exp: i64,
    sin_is_pos: bool,
) -> Result<Option<Expr>, Unsupported> {
    let half = pos_exp / 2;
    let mut terms = Vec::new();
    for j in 0..=half {
        let mut c = binom(half, j)?;
        if j % 2 == 1 {
            c = c.neg_val();
        }
        let (next_m, next_n) = if sin_is_pos {
            (0, neg_exp + 2 * j)
        } else {
            (neg_exp + 2 * j, 0)
        };
        let Some(part) = integrate_even_pair(arg, slope, var, next_m, next_n)? else {
            return Ok(None);
        };
        terms.push(scaled(part, &c));
    }
    Ok(Some(Expr::add(terms)))
}

fn integrate_tan_cot_even(
    arg: &Expr,
    slope: &Rat,
    x: &Expr,
    power: i64,
    is_cot: bool,
) -> Result<Expr, Unsupported> {
    let inv_a = slope.checked_recip().map_err(num)?;
    let kind = if is_cot { FuncKind::Cot } else { FuncKind::Tan };
    let base = Expr::func(kind, vec![arg.clone()]);
    let mut terms = Vec::new();
    let mut k = power;
    let mut flip = is_cot;
    while k >= 2 {
        let mut c = inv_a.checked_div(&Rat::from_i64(k - 1)).map_err(num)?;
        if flip {
            c = c.neg_val();
        }
        terms.push(scaled(pow_expr(base.clone(), k - 1), &c));
        flip = !flip;
        k -= 2;
    }
    let sign = if (power / 2) % 2 == 1 { -1 } else { 1 };
    terms.push(Expr::mul(vec![Expr::int(sign), x.clone()]));
    Ok(Expr::add(terms))
}

fn integrate_recip_even_direct(
    arg: &Expr,
    slope: &Rat,
    exp: i64,
    is_sin: bool,
) -> Result<Expr, Unsupported> {
    let k = (exp / 2) - 1;
    let sign = if is_sin {
        Rat::from_i64(-1)
    } else {
        Rat::one()
    };
    let coeff = sign.checked_div(slope).map_err(num)?;
    let base = Expr::func(
        if is_sin { FuncKind::Cot } else { FuncKind::Tan },
        vec![arg.clone()],
    );
    let mut terms = Vec::new();
    for j in 0..=k {
        let c = binom(k, j)?
            .checked_div(&Rat::from_i64(2 * j + 1))
            .map_err(num)?
            .checked_mul(&coeff)
            .map_err(num)?;
        terms.push(scaled(pow_expr(base.clone(), 2 * j + 1), &c));
    }
    Ok(Expr::add(terms))
}

fn integrate_nonneg_even(
    arg: &Expr,
    slope: &Rat,
    x: &Expr,
    m: i64,
    n: i64,
) -> Result<Expr, Unsupported> {
    let (expand_half, keep, sine_kept) = if m <= n {
        (m / 2, n, false)
    } else {
        (n / 2, m, true)
    };
    let mut terms = Vec::new();
    for j in 0..=expand_half {
        let mut c = binom(expand_half, j)?;
        if j % 2 == 1 {
            c = c.neg_val();
        }
        let deg = keep + 2 * j;
        let part = if deg == 0 {
            x.clone()
        } else {
            integrate_trig_ext::reduced_trig_power(arg, slope, x, deg, sine_kept)?
        };
        terms.push(scaled(part, &c));
    }
    crate::canon::canon_expand(&Expr::add(terms))
}
