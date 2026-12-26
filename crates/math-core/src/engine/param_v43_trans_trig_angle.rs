//! Linear angle parsing and periodic family/interval lifting for `param_v43_trans`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, PeriodicFamily, PeriodicInterval, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::util::{clean_expr, pi_expr, pi_multiple_rat, rat_to_expr};

/// Linear angle `k * x + d_pi * pi` (`k != 0`).
#[derive(Clone, Debug)]
pub(super) struct LinAngle {
    pub(super) k: Rat,
    pub(super) d_pi: Rat,
}

/// Unwraps `sin`/`cos`/`tan`/`cot(k*x + d*pi)`.
pub(super) fn unwrap_trig_lin(expr: &Expr, var: &SymbolId) -> Option<(FuncKind, LinAngle)> {
    let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot), args) =
        expr
    else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    Some((*kind, parse_lin_angle(arg, var)?))
}

/// Parses a linear angle `k * var + d_pi * pi`.
fn parse_lin_angle(arg: &Expr, var: &SymbolId) -> Option<LinAngle> {
    let syms = arg.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return None;
    }
    if arg == &Expr::Symbol(var.clone()) {
        return Some(LinAngle {
            k: Rat::one(),
            d_pi: Rat::zero(),
        });
    }
    if let Ok(Some(u)) = UniPoly::from_expr(arg, var)
        && u.degree() == Some(1)
        && u.coeff(0).is_zero()
    {
        return Some(LinAngle {
            k: u.coeff(1),
            d_pi: Rat::zero(),
        });
    }
    let Expr::Add(terms) = arg else {
        return None;
    };
    let (mut k, mut d_pi) = (Rat::zero(), Rat::zero());
    for t in terms {
        if t.free_symbols().contains(var) {
            let u = UniPoly::from_expr(t, var).ok()??;
            if u.degree() != Some(1) || !u.coeff(0).is_zero() {
                return None;
            }
            k = k.checked_add(&u.coeff(1)).ok()?;
        } else {
            d_pi = d_pi.checked_add(&pi_multiple_rat(t)?).ok()?;
        }
    }
    (!k.is_zero()).then_some(LinAngle { k, d_pi })
}

/// Lifts a `u`-space periodic family `u = u_base + base_period_pi * pi * k` to `x`.
pub(super) fn lift_family(
    u_base: Expr,
    base_period_pi: &Rat,
    angle: &LinAngle,
    k_sym: &SymbolId,
) -> Option<PeriodicFamily> {
    let shifted = shift_u_to_x(u_base, angle)?;
    let period = pi_expr(&base_period_pi.checked_div(&angle.k.abs()).ok()?);
    Some(PeriodicFamily {
        base: shifted,
        period,
        param: k_sym.clone(),
    })
}

/// Lifts a `u`-space periodic interval to `x`, reversing bounds when `angle.k < 0`.
pub(super) fn lift_pinterval(
    u_lo: Expr,
    u_hi: Expr,
    lc: bool,
    hc: bool,
    base_period_pi: &Rat,
    angle: &LinAngle,
    k_sym: &SymbolId,
) -> Option<PeriodicInterval> {
    let xl = shift_u_to_x(u_lo, angle)?;
    let xh = shift_u_to_x(u_hi, angle)?;
    let period = pi_expr(&base_period_pi.checked_div(&angle.k.abs()).ok()?);
    let (lower, upper, lower_closed, upper_closed) = if angle.k.is_negative() {
        (xh, xl, hc, lc)
    } else {
        (xl, xh, lc, hc)
    };
    Some(PeriodicInterval {
        lower,
        upper,
        lower_closed,
        upper_closed,
        period,
        param: k_sym.clone(),
    })
}

fn shift_u_to_x(u: Expr, angle: &LinAngle) -> Option<Expr> {
    let sub = if angle.d_pi.is_zero() {
        u
    } else {
        clean_expr(Expr::add(vec![u, pi_expr(&angle.d_pi.neg_val())]))
    };
    if angle.k.is_one() {
        return Some(clean_expr(sub));
    }
    let inv = angle.k.checked_recip().ok()?;
    Some(clean_expr(Expr::mul(vec![rat_to_expr(&inv), sub])))
}

/// Chooses a fresh integer period index symbol not colliding with `var` or `extra`.
pub(super) fn fresh_k(var: &SymbolId, extra: &Expr) -> SymbolId {
    let syms = extra.free_symbols();
    for name in ["k", "n", "m", "j"] {
        let s = SymbolId::new(name);
        if &s != var && !syms.contains(&s) {
            return s;
        }
    }
    SymbolId::new("k_0")
}
