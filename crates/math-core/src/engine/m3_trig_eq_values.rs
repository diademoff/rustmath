//! Exact periodic families for basic inverse-trigonometric equations.

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

/// Families of angles `base + period * k` measured in the raw argument `u`.
pub(crate) type Families = Vec<(Expr, Expr)>;

/// Exact solutions of one basic trigonometric equation.
pub(crate) enum ValueFamilies {
    Families(Families),
    NoSolution,
}

fn bounded(kind: FuncKind) -> bool {
    matches!(kind, FuncKind::Sin | FuncKind::Cos)
}

fn inverse_kind(kind: FuncKind) -> FuncKind {
    match kind {
        FuncKind::Cos => FuncKind::Acos,
        FuncKind::Tan => FuncKind::Atan,
        FuncKind::Cot => FuncKind::Acot,
        _ => FuncKind::Asin,
    }
}

fn period_pi(kind: FuncKind) -> Rat {
    match kind {
        FuncKind::Sin | FuncKind::Cos => Rat::from_i64(2),
        _ => Rat::from_i64(1),
    }
}

/// Solves `func(u) = value` exactly, returning families or an empty set.
pub(crate) fn solve_value(func: FuncKind, value: &QuadSurd) -> ValueFamilies {
    if bounded(func) && !within_unit(value) {
        return ValueFamilies::NoSolution;
    }
    let period = period_pi(func);
    let families = match special_angle(func, value) {
        Some((alpha, negative)) => special_families(func, &alpha, negative, &period),
        None => general_families(func, &value.to_expr(), &period),
    };
    ValueFamilies::Families(families)
}

/// Solves `func(u) = value` for an exact constant expression.
///
/// Falls back to inverse-trigonometric families when the value is not a
/// single quadratic surd, which happens for auxiliary amplitudes.
pub(crate) fn solve_expr(func: FuncKind, value: &Expr) -> Option<Families> {
    if let Some(surd) = QuadSurd::try_from_expr(value).ok().flatten() {
        return match solve_value(func, &surd) {
            ValueFamilies::Families(families) => Some(families),
            ValueFamilies::NoSolution => None,
        };
    }
    if !matches!(
        func,
        FuncKind::Sin | FuncKind::Cos | FuncKind::Tan | FuncKind::Cot
    ) {
        return None;
    }
    Some(general_families(func, value, &period_pi(func)))
}

fn within_unit(value: &QuadSurd) -> bool {
    let one = one();
    let below = one.checked_sub(value).ok().and_then(|v| v.sign_real().ok());
    let above = one.checked_add(value).ok().and_then(|v| v.sign_real().ok());
    let ok = |order: Option<core::cmp::Ordering>| {
        matches!(
            order,
            Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
        )
    };
    ok(below) && ok(above)
}

/// Exact principal inverse angle of `func(u) = value`.
pub(crate) fn principal_angle(func: FuncKind, value: &QuadSurd) -> Expr {
    let Some((alpha, negative)) = special_angle(func, value) else {
        return Expr::func(inverse_kind(func), vec![value.to_expr()]);
    };
    let signed = match func {
        FuncKind::Cos | FuncKind::Cot if negative => rat_sub(&Rat::from_i64(1), &alpha),
        FuncKind::Sin | FuncKind::Tan if negative => alpha.neg_val(),
        _ => alpha,
    };
    pi_expr(&signed)
}

fn special_families(func: FuncKind, alpha: &Rat, negative: bool, period: &Rat) -> Families {
    let period = pi_expr(period);
    match func {
        FuncKind::Sin => {
            let spread = rat_sub(&Rat::from_i64(1), &rat_mul(alpha, &Rat::from_i64(2)));
            let merged = spread.is_integer() && spread.numer().to_i64().is_some_and(|n| n % 2 == 0);
            let signed = if negative {
                alpha.neg_val()
            } else {
                alpha.clone()
            };
            if merged {
                return vec![(pi_expr(&signed), period)];
            }
            let mirror = if negative {
                rat_add(&Rat::from_i64(1), alpha)
            } else {
                rat_sub(&Rat::from_i64(1), alpha)
            };
            vec![
                (pi_expr(&signed), period.clone()),
                (pi_expr(&mirror), period),
            ]
        }
        FuncKind::Cos => {
            let (first, second) = if negative {
                (
                    rat_sub(&Rat::from_i64(1), alpha),
                    rat_add(&Rat::from_i64(1), alpha),
                )
            } else {
                (alpha.clone(), alpha.neg_val())
            };
            let mut families = vec![(pi_expr(&first), period.clone())];
            if first != second {
                families.push((pi_expr(&second), period));
            }
            families
        }
        _ => {
            let signed = if negative {
                alpha.neg_val()
            } else {
                alpha.clone()
            };
            vec![(pi_expr(&signed), period)]
        }
    }
}

fn general_families(func: FuncKind, value: &Expr, period: &Rat) -> Families {
    let inverse = Expr::func(inverse_kind(func), vec![value.clone()]);
    let period = pi_expr(period);
    match func {
        FuncKind::Sin => {
            let mirror = Expr::add(vec![
                Expr::constant(MathConst::Pi),
                Expr::mul(vec![Expr::int(-1), inverse.clone()]),
            ]);
            vec![(inverse, period.clone()), (mirror, period)]
        }
        FuncKind::Cos => vec![
            (inverse.clone(), period.clone()),
            (Expr::mul(vec![Expr::int(-1), inverse]), period),
        ],
        _ => vec![(inverse, period)],
    }
}

fn pi_expr(multiple: &Rat) -> Expr {
    if multiple.is_zero() {
        return Expr::int(0);
    }
    Expr::mul(vec![
        crate::engine::poly_extract::rat_expr(multiple),
        Expr::constant(MathConst::Pi),
    ])
}

fn rat_sub(left: &Rat, right: &Rat) -> Rat {
    left.checked_sub(right).unwrap_or_else(|_| Rat::zero())
}

fn rat_add(left: &Rat, right: &Rat) -> Rat {
    left.checked_add(right).unwrap_or_else(|_| Rat::zero())
}

fn rat_mul(left: &Rat, right: &Rat) -> Rat {
    left.checked_mul(right).unwrap_or_else(|_| Rat::zero())
}

/// `(sin, cos, tan, cot)` positive special values with their principal angle.
type SpecialRow = (u8, i64, i64, i64, i64, i64, i64, i64);
const SPECIAL: &[SpecialRow] = &[
    (0, 1, 2, 0, 1, 0, 1, 6),
    (0, 0, 1, 1, 2, 2, 1, 4),
    (0, 0, 1, 1, 2, 3, 1, 3),
    (0, 1, 1, 0, 1, 0, 1, 2),
    (1, 1, 1, 0, 1, 0, 0, 1),
    (1, 0, 1, 1, 2, 3, 1, 6),
    (1, 0, 1, 1, 2, 2, 1, 4),
    (1, 1, 2, 0, 1, 0, 1, 3),
    (2, 1, 1, 0, 1, 0, 1, 4),
    (2, 0, 1, 1, 1, 3, 1, 3),
    (2, 0, 1, 1, 3, 3, 1, 6),
    (3, 1, 1, 0, 1, 0, 1, 4),
    (3, 0, 1, 1, 1, 3, 1, 6),
    (3, 0, 1, 1, 3, 3, 1, 3),
];

fn special_angle(func: FuncKind, value: &QuadSurd) -> Option<(Rat, bool)> {
    if value.is_zero() {
        return match func {
            FuncKind::Cos | FuncKind::Cot => Some((rat(1, 2)?, false)),
            _ => Some((Rat::zero(), false)),
        };
    }
    let negative = value.sign_real().ok()? == core::cmp::Ordering::Less;
    let magnitude = if negative {
        zero().checked_sub(value).ok()?
    } else {
        value.clone()
    };
    let tag = match func {
        FuncKind::Sin => 0,
        FuncKind::Cos => 1,
        FuncKind::Tan => 2,
        _ => 3,
    };
    SPECIAL
        .iter()
        .filter(|entry| entry.0 == tag)
        .find_map(|entry| {
            let a = Rat::new(Int::from_i64(entry.1), Int::from_i64(entry.2)).ok()?;
            let b = Rat::new(Int::from_i64(entry.3), Int::from_i64(entry.4)).ok()?;
            let candidate = QuadSurd::new(a, b, Int::from_i64(entry.5)).ok()?;
            (candidate == magnitude).then(|| Some((rat(entry.6, entry.7)?, negative)))?
        })
}

fn rat(num: i64, den: i64) -> Option<Rat> {
    Rat::new(Int::from_i64(num), Int::from_i64(den)).ok()
}

fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}
