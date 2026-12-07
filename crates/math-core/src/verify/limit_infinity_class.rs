//! Independent exact asymptotic classification at signed infinity.
//!
//! Represents each verifiable expression as an exact leading term
//! `coeff * exp(exp * t) * t^poly * ln(t)^log` as `t -> +inf` (with `x = t`
//! at `+inf` and `x = -t` at `-inf`). Any unrecognized or cancelling subterm
//! fails closed (`None`), so signs and dominance classes are never guessed.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::num::Rat;

use super::exact_eval;

/// Asymptotic class of an expression at a signed infinity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InfinityClass {
    /// Tends to zero.
    Zero,
    /// Tends to positive infinity.
    Positive,
    /// Tends to negative infinity.
    Negative,
}

/// Exact leading asymptotic monomial as `t -> +inf`.
#[derive(Clone, Debug)]
struct Asym {
    coeff: Rat,
    exp: Rat,
    poly: Rat,
    log: Rat,
}

/// Maximum AST depth allowed during asymptotic extraction.
const MAX_ASYM_DEPTH: usize = 64;

/// Classifies `expr` at `±inf` symbolically.
pub(crate) fn classify_at_infinity(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Option<InfinityClass> {
    let positive = signed_infinity(point)?;
    let term = asym(expr, var, positive, 0)?;
    if term.coeff.is_zero() {
        return Some(InfinityClass::Zero);
    }
    match term.order().cmp(&(Rat::zero(), Rat::zero(), Rat::zero())) {
        Ordering::Less => Some(InfinityClass::Zero),
        Ordering::Equal => None,
        Ordering::Greater => Some(if term.coeff.is_positive() {
            InfinityClass::Positive
        } else {
            InfinityClass::Negative
        }),
    }
}

/// Returns true when `expr` strictly grows in magnitude (`|expr| -> +inf`) at `±inf`.
pub(crate) fn grows_at_infinity(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    matches!(
        classify_at_infinity(expr, var, point),
        Some(InfinityClass::Positive | InfinityClass::Negative)
    )
}

/// Returns the finite rational limit of `expr` at `±inf` when exact and constant-order.
pub(crate) fn finite_rational_at_infinity(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Option<Rat> {
    let positive = signed_infinity(point)?;
    let term = asym(expr, var, positive, 0)?;
    if term.coeff.is_zero() {
        return Some(Rat::zero());
    }
    match term.order().cmp(&(Rat::zero(), Rat::zero(), Rat::zero())) {
        Ordering::Less => Some(Rat::zero()),
        Ordering::Equal => Some(term.coeff),
        Ordering::Greater => None,
    }
}

fn signed_infinity(point: &Expr) -> Option<bool> {
    if point.is_pos_infinity() {
        Some(true)
    } else if point.is_neg_infinity() {
        Some(false)
    } else {
        None
    }
}

impl Asym {
    fn constant(coeff: Rat) -> Self {
        Self {
            coeff,
            exp: Rat::zero(),
            poly: Rat::zero(),
            log: Rat::zero(),
        }
    }

    fn order(&self) -> (Rat, Rat, Rat) {
        (self.exp.clone(), self.poly.clone(), self.log.clone())
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        let coeff = self.coeff.checked_mul(&other.coeff).ok()?;
        if coeff.is_zero() {
            return Some(Self::constant(Rat::zero()));
        }
        Some(Self {
            coeff,
            exp: self.exp.checked_add(&other.exp).ok()?,
            poly: self.poly.checked_add(&other.poly).ok()?,
            log: self.log.checked_add(&other.log).ok()?,
        })
    }
}

fn asym(expr: &Expr, var: &SymbolId, positive: bool, depth: usize) -> Option<Asym> {
    if depth > MAX_ASYM_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Some(Asym::constant(Rat::from_int(value.clone()))),
        Expr::Rat(value) => Some(Asym::constant(value.clone())),
        Expr::Symbol(name) if name == var => Some(Asym {
            coeff: Rat::from_i64(if positive { 1 } else { -1 }),
            exp: Rat::zero(),
            poly: Rat::one(),
            log: Rat::zero(),
        }),
        Expr::Add(items) => sum_asym(items, var, positive, next),
        Expr::Mul(items) => items
            .iter()
            .try_fold(Asym::constant(Rat::one()), |acc, item| {
                acc.mul(&asym(item, var, positive, next)?)
            }),
        Expr::Pow(base, exponent) => power_asym(base, exponent, var, positive, next),
        Expr::Func(FuncKind::Ln, args) => log_asym(args, var, positive, next),
        _ => None,
    }
}

fn sum_asym(items: &[Expr], var: &SymbolId, positive: bool, depth: usize) -> Option<Asym> {
    if items.is_empty() {
        return Some(Asym::constant(Rat::zero()));
    }
    let mut grouped: BTreeMap<(Rat, Rat, Rat), Rat> = BTreeMap::new();
    for item in items {
        let term = asym(item, var, positive, depth)?;
        if term.coeff.is_zero() {
            continue;
        }
        let slot = grouped.entry(term.order()).or_insert_with(Rat::zero);
        *slot = slot.checked_add(&term.coeff).ok()?;
    }
    let max_order = grouped.keys().next_back().cloned()?;
    let leading = grouped.get(&max_order)?.clone();
    if leading.is_zero() {
        // Exact top-order cancellation cannot be trusted without full expansion.
        return None;
    }
    Some(Asym {
        coeff: leading,
        exp: max_order.0,
        poly: max_order.1,
        log: max_order.2,
    })
}

fn power_asym(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
    positive: bool,
    depth: usize,
) -> Option<Asym> {
    if matches!(base, Expr::Const(MathConst::E)) {
        return exp_asym(exponent, var, positive, depth);
    }
    let power = exact_eval::constant_rational(exponent)?;
    if !power.is_integer() {
        return None;
    }
    let degree = i32::try_from(power.numer().to_i64()?).ok()?;
    let inner = asym(base, var, positive, depth)?;
    if inner.coeff.is_zero() {
        return (degree > 0).then(|| Asym::constant(Rat::zero()));
    }
    let scale = Rat::from_i64(i64::from(degree));
    Some(Asym {
        coeff: inner.coeff.checked_pow(degree).ok()?,
        exp: inner.exp.checked_mul(&scale).ok()?,
        poly: inner.poly.checked_mul(&scale).ok()?,
        log: inner.log.checked_mul(&scale).ok()?,
    })
}

fn exp_asym(exponent: &Expr, var: &SymbolId, positive: bool, depth: usize) -> Option<Asym> {
    let inner = asym(exponent, var, positive, depth)?;
    if !inner.exp.is_zero() || !inner.log.is_zero() || inner.poly > Rat::one() {
        return None;
    }
    if inner.poly.is_negative() || inner.coeff.is_zero() {
        return Some(Asym::constant(Rat::one()));
    }
    if inner.poly.is_zero() {
        return None;
    }
    // Require zero constant shift so `e^(a*x + b)` cannot distort leading-coeff sums like `2*e^x - e^(x+1)`.
    let at_zero = super::domain_check::substitute_expr(exponent, var, &Expr::int(0));
    if !super::eval::eval_diff_is_zero(&at_zero, &Expr::int(0)) {
        return None;
    }
    // `inner` is `c * t` as `t -> +inf` (sign of `x -> ±inf` is already folded into `inner.coeff`).
    Some(Asym {
        coeff: Rat::one(),
        exp: inner.coeff,
        poly: Rat::zero(),
        log: Rat::zero(),
    })
}

fn log_asym(args: &[Expr], var: &SymbolId, positive: bool, depth: usize) -> Option<Asym> {
    let [argument] = args else {
        return None;
    };
    let inner = asym(argument, var, positive, depth)?;
    if !inner.coeff.is_positive() {
        return None;
    }
    if !inner.exp.is_zero() {
        return inner.exp.is_positive().then(|| Asym {
            coeff: inner.exp,
            exp: Rat::zero(),
            poly: Rat::one(),
            log: Rat::zero(),
        });
    }
    if inner.poly.is_positive() && inner.log.is_zero() {
        return Some(Asym {
            coeff: inner.poly,
            exp: Rat::zero(),
            poly: Rat::zero(),
            log: Rat::one(),
        });
    }
    None
}
