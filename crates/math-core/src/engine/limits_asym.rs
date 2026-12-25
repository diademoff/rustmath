//! Asymptotic leading-term analysis for limits at infinity.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, SymbolId};
use crate::canon::canon;
use crate::canon::eval::as_rat;
use crate::num::Rat;

use super::limits_helpers::{LimitValue, rat_expr};

/// A leading monomial `coeff * x^poly * ln(x)^log * exp(exp * x)`.
#[derive(Clone, Debug)]
struct Asym {
    coeff: Rat,
    exp: Rat,
    poly: Rat,
    log: Rat,
    exact: bool,
}

pub(crate) fn infinity_limit(body: &Expr, var: &SymbolId, positive: bool) -> Option<LimitValue> {
    if let Expr::Func(FuncKind::Atan, args) = body
        && let [argument] = args.as_slice()
    {
        let leading = asym(argument, var, positive)?;
        if !leading.exp.is_zero() || !leading.log.is_zero() {
            return None;
        }
        if leading.poly.is_negative() {
            return Some(LimitValue::Finite(Expr::int(0)));
        }
        if !leading.poly.is_positive() {
            return None;
        }
        let sign = signed_sign(&leading.coeff, &leading.poly, positive)?;
        let half = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
        return Some(LimitValue::Finite(if sign >= 0 {
            half
        } else {
            Expr::mul(vec![Expr::int(-1), half])
        }));
    }
    if let Expr::Func(kind @ (FuncKind::Tanh | FuncKind::Coth), args) = body
        && let [argument] = args.as_slice()
    {
        return tanh_coth_limit(*kind, argument, var, positive);
    }
    if is_oscillatory(body, var, positive) {
        return Some(LimitValue::DoesNotExist);
    }
    if let Expr::Func(
        kind @ (FuncKind::Sin
        | FuncKind::Cos
        | FuncKind::Tan
        | FuncKind::Sinh
        | FuncKind::Cosh
        | FuncKind::Atan
        | FuncKind::Asinh),
        args,
    ) = body
        && let [argument] = args.as_slice()
        && let Some(LimitValue::Finite(inner)) = infinity_limit(argument, var, positive)
        && let Ok(folded) = canon(&Expr::Func(*kind, vec![inner]))
        && as_rat(&folded).is_some()
    {
        return Some(LimitValue::Finite(folded));
    }
    if let Some(value) = super::m3_limit_conjugate::conjugate_infinity_limit(body, var, positive) {
        return Some(value);
    }
    let leading = asym(body, var, positive)?;
    render(&leading, positive)
}

fn tanh_coth_limit(
    kind: FuncKind,
    argument: &Expr,
    var: &SymbolId,
    positive: bool,
) -> Option<LimitValue> {
    let leading = asym(argument, var, positive)?;
    let order = (
        leading.exp.clone(),
        leading.poly.clone(),
        leading.log.clone(),
    );
    let zero_order = (Rat::zero(), Rat::zero(), Rat::zero());
    if order < zero_order && kind == FuncKind::Tanh {
        return Some(LimitValue::Finite(Expr::int(0)));
    }
    if order <= zero_order {
        return None;
    }
    let sign = if !leading.log.is_zero() && leading.exp.is_zero() && leading.poly.is_zero() {
        if !positive {
            return None;
        }
        if leading.coeff.is_negative() { -1 } else { 1 }
    } else {
        signed_sign(&leading.coeff, &leading.poly, positive)?
    };
    Some(LimitValue::Finite(Expr::int(if sign >= 0 {
        1
    } else {
        -1
    })))
}

fn is_oscillatory(expr: &Expr, var: &SymbolId, positive: bool) -> bool {
    let Expr::Func(
        FuncKind::Sin
        | FuncKind::Cos
        | FuncKind::Tan
        | FuncKind::Cot
        | FuncKind::Sec
        | FuncKind::Csc,
        args,
    ) = expr
    else {
        return false;
    };
    let Some(arg) = args.first() else {
        return false;
    };
    asym(arg, var, positive).is_some_and(|leading| {
        leading.exp.is_positive() || leading.poly.is_positive() || leading.log.is_positive()
    })
}

fn asym(expr: &Expr, var: &SymbolId, positive: bool) -> Option<Asym> {
    let zero = Rat::zero();
    match expr {
        Expr::Int(value) => Some(Asym {
            coeff: Rat::from_int(value.clone()),
            exp: zero.clone(),
            poly: zero.clone(),
            log: zero,
            exact: true,
        }),
        Expr::Rat(value) => Some(Asym {
            coeff: value.clone(),
            exp: zero.clone(),
            poly: zero.clone(),
            log: zero,
            exact: true,
        }),
        Expr::Symbol(name) if name == var => Some(Asym {
            coeff: Rat::one(),
            exp: zero.clone(),
            poly: Rat::one(),
            log: zero,
            exact: true,
        }),
        Expr::Add(items) => sum_asym(items, var, positive),
        Expr::Mul(items) => items.iter().try_fold(
            Asym {
                coeff: Rat::one(),
                exp: zero.clone(),
                poly: zero.clone(),
                log: zero.clone(),
                exact: true,
            },
            |product, item| product.mul(&asym(item, var, positive)?),
        ),
        Expr::Pow(base, exponent) => power_asym(base, exponent, var, positive),
        Expr::Func(FuncKind::Sqrt, args) => sqrt_asym(args.first()?, var, positive),
        Expr::Func(FuncKind::Ln, args) => {
            if !positive {
                return None;
            }
            let argument = asym(args.first()?, var, positive)?;
            if !argument.exp.is_zero()
                || !argument.log.is_zero()
                || argument.poly != Rat::one()
                || !argument.coeff.is_positive()
            {
                return None;
            }
            Some(Asym {
                coeff: Rat::one(),
                exp: zero.clone(),
                poly: zero.clone(),
                log: Rat::one(),
                exact: false,
            })
        }
        _ => None,
    }
}

impl Asym {
    fn mul(&self, other: &Self) -> Option<Self> {
        Some(Self {
            coeff: self.coeff.checked_mul(&other.coeff).ok()?,
            exp: self.exp.checked_add(&other.exp).ok()?,
            poly: self.poly.checked_add(&other.poly).ok()?,
            log: self.log.checked_add(&other.log).ok()?,
            exact: self.exact && other.exact,
        })
    }
}

fn sum_asym(items: &[Expr], var: &SymbolId, positive: bool) -> Option<Asym> {
    let mut terms: BTreeMap<(Rat, Rat, Rat), (Rat, bool)> = BTreeMap::new();
    for item in items {
        let current = asym(item, var, positive)?;
        let key = (current.exp, current.poly, current.log);
        let slot = terms.entry(key).or_insert_with(|| (Rat::zero(), true));
        slot.0 = slot.0.checked_add(&current.coeff).ok()?;
        slot.1 &= current.exact;
    }
    let mut non_zero_keys = 0usize;
    let mut winner = None;
    for ((exp, poly, log), (coeff, exact)) in terms.into_iter().rev() {
        if coeff.is_zero() {
            if !exact {
                // Inexact terms dropped subleading contributions, so cancellation is unknown.
                return None;
            }
            continue;
        }
        non_zero_keys += 1;
        if winner.is_none() {
            winner = Some(Asym {
                coeff,
                exp,
                poly,
                log,
                exact,
            });
        }
    }
    winner.map(|mut leading| {
        if non_zero_keys > 1 {
            leading.exact = false;
        }
        leading
    })
}

fn sqrt_asym(radicand: &Expr, var: &SymbolId, positive: bool) -> Option<Asym> {
    let inner = asym(radicand, var, positive)?;
    if !inner.exp.is_zero() || !inner.log.is_zero() || !inner.poly.is_integer() {
        return None;
    }
    let degree = inner.poly.numer().to_i64()?;
    if degree % 2 != 0 || !inner.coeff.is_positive() {
        return None;
    }
    let root = inner.coeff.checked_exact_sqrt().ok().flatten()?;
    let half = degree / 2;
    let coeff = if !positive && half.rem_euclid(2) == 1 {
        root.neg_val()
    } else {
        root
    };
    Some(Asym {
        coeff,
        exp: Rat::zero(),
        poly: Rat::from_i64(half),
        log: Rat::zero(),
        exact: false,
    })
}

fn power_asym(base: &Expr, exponent: &Expr, var: &SymbolId, positive: bool) -> Option<Asym> {
    let zero = Rat::zero();
    if matches!(base, Expr::Const(MathConst::E)) {
        let inner = asym(exponent, var, positive)?;
        if !inner.exp.is_zero() || !inner.log.is_zero() {
            return None;
        }
        if inner.poly.is_negative() {
            return Some(Asym {
                coeff: Rat::one(),
                exp: zero.clone(),
                poly: zero.clone(),
                log: zero,
                exact: false,
            });
        }
        if inner.poly.is_zero() {
            return inner.coeff.is_zero().then_some(Asym {
                coeff: Rat::one(),
                exp: zero.clone(),
                poly: zero.clone(),
                log: zero,
                exact: inner.exact,
            });
        }
        if inner.poly != Rat::one() {
            return None;
        }
        let growth = if positive {
            inner.coeff
        } else {
            inner.coeff.neg_val()
        };
        return Some(Asym {
            coeff: Rat::one(),
            exp: growth,
            poly: zero.clone(),
            log: zero,
            exact: false,
        });
    }
    let power = as_rat(exponent)?;
    if power.numer().to_i64() == Some(1) && power.denom().to_i64() == Some(2) {
        return sqrt_asym(base, var, positive);
    }
    if !power.is_integer() {
        return None;
    }
    let degree = power.numer().to_i64()?;
    let leading = asym(base, var, positive)?;
    Some(Asym {
        coeff: leading
            .coeff
            .checked_pow(i32::try_from(degree).ok()?)
            .ok()?,
        exp: leading.exp.checked_mul(&Rat::from_i64(degree)).ok()?,
        poly: leading.poly.checked_mul(&Rat::from_i64(degree)).ok()?,
        log: leading.log.checked_mul(&Rat::from_i64(degree)).ok()?,
        exact: leading.exact,
    })
}

fn render(leading: &Asym, positive: bool) -> Option<LimitValue> {
    if !leading.exp.is_zero() {
        if leading.exp.is_negative() {
            return Some(LimitValue::Finite(Expr::int(0)));
        }
        let sign = signed_sign(&leading.coeff, &leading.poly, positive)?;
        return Some(if sign >= 0 {
            LimitValue::PosInfinity
        } else {
            LimitValue::NegInfinity
        });
    }
    if leading.poly.is_negative() {
        return Some(LimitValue::Finite(Expr::int(0)));
    }
    if leading.poly.is_positive() {
        let sign = signed_sign(&leading.coeff, &leading.poly, positive)?;
        return Some(if sign >= 0 {
            LimitValue::PosInfinity
        } else {
            LimitValue::NegInfinity
        });
    }
    if !leading.log.is_zero() {
        if leading.log.is_negative() {
            return positive.then_some(LimitValue::Finite(Expr::int(0)));
        }
        if !positive {
            return None;
        }
        return Some(if leading.coeff.is_negative() {
            LimitValue::NegInfinity
        } else {
            LimitValue::PosInfinity
        });
    }
    Some(LimitValue::Finite(rat_expr(&leading.coeff)))
}

fn signed_sign(coeff: &Rat, poly: &Rat, positive: bool) -> Option<i8> {
    if coeff.is_zero() {
        return Some(0);
    }
    if !poly.is_integer() {
        return None;
    }
    let mut sign = if coeff.is_negative() { -1 } else { 1 };
    let degree = poly.numer().to_i64()?;
    if !positive && degree.rem_euclid(2) == 1 {
        sign = -sign;
    }
    Some(sign)
}
