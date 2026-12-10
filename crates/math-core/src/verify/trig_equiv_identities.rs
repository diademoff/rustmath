//! Independent checker for `Obligation::TrigIdentity`.
//!
//! Rejects unsatisfiable constant guards, proves every guard required by both
//! sides is covered by the active domain, then reduces the identity exactly.

use std::collections::BTreeSet;

use crate::ast::{Confidence, Expr, FuncKind, MathConst, Step, VerifyFailure};

use super::calc_support::Ctx;
use super::domain_check;
use super::domain_check_imply::{covers_set, reject_unsatisfiable_const};
use super::trig_equiv_angles::{self, doubled};
use super::{eval, trig_equiv, trig_equiv_radicals};

/// Proves a trigonometric/hyperbolic identity through its domain guards.
pub(crate) fn check_trig_identity(ctx: &Ctx<'_>, step: &Step) -> Result<Confidence, VerifyFailure> {
    let base_set = ctx.active_domain.base_set;
    reject_unsatisfiable_const(&step.before, base_set)?;
    let mut required = BTreeSet::new();
    domain_check::collect_required(&step.before, base_set, &mut required);
    domain_check::collect_required(&step.after, base_set, &mut required);
    covers_set(ctx.active_domain, &required)?;
    if equivalent_identity(&step.before, &step.after)
        || trig_equiv_radicals::equivalent_with_radicals(
            &step.before,
            &step.after,
            ctx.active_domain,
            base_set,
        )
    {
        Ok(Confidence::Proved)
    } else {
        Err(VerifyFailure::IdentityUnproved)
    }
}

fn equivalent_identity(a: &Expr, b: &Expr) -> bool {
    let left = exact_values(&expand_double_angles(&rewrite_cofunctions(a, 0), 0), 0);
    let right = exact_values(&expand_double_angles(&rewrite_cofunctions(b, 0), 0), 0);
    if trig_equiv::equivalent(&left, &right) || eval::eval_diff_is_zero(&left, &right) {
        return true;
    }
    let left_exp = exact_values(&expand_angle_sums(&left, 0), 0);
    let right_exp = exact_values(&expand_angle_sums(&right, 0), 0);
    if (left_exp != left || right_exp != right)
        && (trig_equiv::equivalent(&left_exp, &right_exp)
            || eval::eval_diff_is_zero(&left_exp, &right_exp))
    {
        return true;
    }
    if let Some((lc, rc)) = super::trig_equiv_inv::clear_tan_for_linearize(&left, &right) {
        return trig_equiv::equivalent(&lc, &rc);
    }
    false
}

/// Replaces exact special-angle values, reciprocal trigonometric calls, and
/// principal inverse values with their closed forms before comparison.
fn exact_values(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(kind, args) if args.len() == 1 => {
            let argument = exact_values(&args[0], next);
            if let Some(value) = exact_function(*kind, &argument) {
                return value;
            }
            Expr::func(*kind, vec![argument])
        }
        Expr::Pow(base, exponent) => {
            Expr::pow(exact_values(base, next), exact_values(exponent, next))
        }
        Expr::Add(items) => Expr::add(items.iter().map(|item| exact_values(item, next)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|item| exact_values(item, next)).collect()),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|argument| exact_values(argument, next))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn exact_function(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    if let Some(composed) = super::trig_equiv_inv::exact_inv_composition(kind, argument) {
        return Some(normalize_surd(composed));
    }
    let value = match kind {
        FuncKind::Sin | FuncKind::Cos | FuncKind::Sinh | FuncKind::Cosh => {
            trig_equiv_angles::special_value(kind, argument)
        }
        FuncKind::Tan | FuncKind::Sec | FuncKind::Cot | FuncKind::Csc => {
            exact_reciprocal(kind, argument)
        }
        FuncKind::Asin => find_principal(FuncKind::Sin, ASIN_ANGLES, argument),
        FuncKind::Acos => find_principal(FuncKind::Cos, ACOS_ANGLES, argument),
        FuncKind::Atan => find_principal(FuncKind::Tan, ATAN_ANGLES, argument),
        FuncKind::Asinh | FuncKind::Atanh => zero_like(argument).then_some(Expr::int(0)),
        FuncKind::Acosh | FuncKind::Asech => {
            eval::eval_diff_is_zero(argument, &Expr::int(1)).then_some(Expr::int(0))
        }
        _ => None,
    }?;
    Some(normalize_surd(value))
}

fn zero_like(argument: &Expr) -> bool {
    eval::eval_diff_is_zero(argument, &Expr::int(0))
}

/// Rewrites a closed radical expression into one canonical surd so mixed
/// radicals stay comparable without assuming `sqrt(a) * sqrt(b)` relations.
fn normalize_surd(value: Expr) -> Expr {
    super::exact_eval::constant_expr_value(&value)
        .map(|surd| surd.to_expr())
        .unwrap_or(value)
}

fn exact_reciprocal(kind: FuncKind, argument: &Expr) -> Option<Expr> {
    let top = |kind: FuncKind| trig_equiv_angles::special_value(kind, argument);
    match kind {
        FuncKind::Tan => divide(top(FuncKind::Sin)?, top(FuncKind::Cos)?),
        FuncKind::Cot => divide(top(FuncKind::Cos)?, top(FuncKind::Sin)?),
        FuncKind::Sec => divide(Expr::int(1), top(FuncKind::Cos)?),
        FuncKind::Csc => divide(Expr::int(1), top(FuncKind::Sin)?),
        _ => None,
    }
}

fn divide(numerator: Expr, denominator: Expr) -> Option<Expr> {
    if eval::eval_diff_is_zero(&denominator, &Expr::int(0)) {
        return None;
    }
    Some(Expr::mul(vec![
        numerator,
        Expr::pow(denominator, Expr::int(-1)),
    ]))
}

/// A principal-branch angle table; each candidate is the unique angle in range.
const ASIN_ANGLES: &[(i64, i64)] = &[
    (-1, 2),
    (-1, 3),
    (-1, 4),
    (-1, 6),
    (0, 1),
    (1, 6),
    (1, 4),
    (1, 3),
    (1, 2),
];
const ACOS_ANGLES: &[(i64, i64)] = &[
    (0, 1),
    (1, 6),
    (1, 4),
    (1, 3),
    (1, 2),
    (2, 3),
    (3, 4),
    (5, 6),
    (1, 1),
];
const ATAN_ANGLES: &[(i64, i64)] = &[(-1, 3), (-1, 4), (-1, 6), (0, 1), (1, 6), (1, 4), (1, 3)];

fn find_principal(kind: FuncKind, angles: &[(i64, i64)], argument: &Expr) -> Option<Expr> {
    for &(numer, denom) in angles {
        let angle = angle_expr(numer, denom);
        let value = if kind == FuncKind::Tan {
            exact_reciprocal(FuncKind::Tan, &angle)
        } else {
            trig_equiv_angles::special_value(kind, &angle)
        };
        let Some(value) = value else {
            continue;
        };
        if eval::eval_diff_is_zero(&value, argument) {
            return Some(angle);
        }
    }
    None
}

fn angle_expr(numer: i64, denom: i64) -> Expr {
    if numer == 0 {
        return Expr::int(0);
    }
    if numer == denom {
        return Expr::constant(MathConst::Pi);
    }
    Expr::mul(vec![Expr::rat(numer, denom), Expr::constant(MathConst::Pi)])
}

fn rewrite_cofunctions(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(kind, args) if args.len() == 1 => {
            let arg = rewrite_cofunctions(&args[0], next);
            if *kind == FuncKind::Cot
                && let Expr::Func(FuncKind::Acot, inner) = &arg
                && let [u] = inner.as_slice()
            {
                return u.clone();
            }
            if let Some(u) = pi_half_minus(&arg)
                && let Some(co) = cofunction(*kind)
            {
                return Expr::func(co, vec![u]);
            }
            if let Some((quad, sign)) = trig_equiv_angles::fold_pi_quadrant(*kind, &arg) {
                let half = crate::num::Rat::new(
                    crate::num::Int::from_i64(1),
                    crate::num::Int::from_i64(2),
                )
                .ok();
                let quarter = crate::num::Rat::new(
                    crate::num::Int::from_i64(1),
                    crate::num::Int::from_i64(4),
                )
                .ok();
                if let (Some(half), Some(quarter)) = (half, quarter) {
                    let (fk, fa) = if quad > quarter {
                        (
                            if *kind == FuncKind::Sin {
                                FuncKind::Cos
                            } else {
                                FuncKind::Sin
                            },
                            half.checked_sub(&quad).ok().unwrap_or(quad),
                        )
                    } else {
                        (*kind, quad)
                    };
                    let fa_expr = if fa.is_zero() {
                        Expr::int(0)
                    } else if fa.is_one() {
                        Expr::constant(MathConst::Pi)
                    } else {
                        Expr::mul(vec![Expr::Rat(fa), Expr::constant(MathConst::Pi)])
                    };
                    let call = Expr::func(fk, vec![fa_expr]);
                    return if sign < 0 {
                        Expr::mul(vec![Expr::int(-1), call])
                    } else {
                        call
                    };
                }
            }
            Expr::func(*kind, vec![arg])
        }
        Expr::Pow(base, exp) => Expr::pow(
            rewrite_cofunctions(base, next),
            rewrite_cofunctions(exp, next),
        ),
        Expr::Add(items) => {
            if let Some(reduced) = atan_reciprocal_pair(items) {
                return reduced;
            }
            Expr::add(items.iter().map(|i| rewrite_cofunctions(i, next)).collect())
        }
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| rewrite_cofunctions(i, next)).collect()),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|a| rewrite_cofunctions(a, next)).collect(),
        ),
        other => other.clone(),
    }
}

fn cofunction(kind: FuncKind) -> Option<FuncKind> {
    match kind {
        FuncKind::Sin => Some(FuncKind::Cos),
        FuncKind::Cos => Some(FuncKind::Sin),
        FuncKind::Tan => Some(FuncKind::Cot),
        FuncKind::Cot => Some(FuncKind::Tan),
        FuncKind::Sec => Some(FuncKind::Csc),
        FuncKind::Csc => Some(FuncKind::Sec),
        _ => None,
    }
}

/// Extracts `u` when `arg == pi/2 - u`.
fn pi_half_minus(arg: &Expr) -> Option<Expr> {
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    let half_pi_division = Expr::mul(vec![
        Expr::constant(MathConst::Pi),
        Expr::pow(Expr::int(2), Expr::int(-1)),
    ]);
    let Expr::Add(items) = arg else {
        return None;
    };
    let index = items.iter().position(|item| {
        eval::eval_diff_is_zero(item, &half_pi) || eval::eval_diff_is_zero(item, &half_pi_division)
    })?;
    let mut rest = Vec::with_capacity(items.len().saturating_sub(1));
    for (idx, item) in items.iter().enumerate() {
        if idx != index {
            rest.push(Expr::mul(vec![Expr::int(-1), item.clone()]));
        }
    }
    match rest.len() {
        0 => None,
        1 => Some(rest.remove(0)),
        _ => Some(Expr::add(rest)),
    }
}

fn expand_double_angles(expr: &Expr, depth: usize) -> Expr {
    if depth > 64 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(kind, args)
            if matches!(kind, FuncKind::Sin | FuncKind::Cos) && args.len() == 1 =>
        {
            let Some(half) = doubled(&args[0]) else {
                return Expr::func(
                    *kind,
                    args.iter()
                        .map(|arg| expand_double_angles(arg, next))
                        .collect(),
                );
            };
            let half = expand_double_angles(&half, next);
            let sine = Expr::func(FuncKind::Sin, vec![half.clone()]);
            let cosine = Expr::func(FuncKind::Cos, vec![half]);
            if *kind == FuncKind::Sin {
                Expr::mul(vec![Expr::int(2), sine, cosine])
            } else {
                Expr::add(vec![
                    Expr::pow(cosine, Expr::int(2)),
                    Expr::mul(vec![Expr::int(-1), Expr::pow(sine, Expr::int(2))]),
                ])
            }
        }
        Expr::Pow(base, exponent) => Expr::pow(
            expand_double_angles(base, next),
            expand_double_angles(exponent, next),
        ),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| expand_double_angles(item, next))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| expand_double_angles(item, next))
                .collect(),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| expand_double_angles(arg, next))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Reduces `atan(u) + atan(1/u)` to `sgn(u) * pi/2` for exact nonzero rational `u`.
fn atan_reciprocal_pair(items: &[Expr]) -> Option<Expr> {
    let [a, b] = items else {
        return None;
    };
    let (Expr::Func(FuncKind::Atan, a_args), Expr::Func(FuncKind::Atan, b_args)) = (a, b) else {
        return None;
    };
    let ([u], [v]) = (a_args.as_slice(), b_args.as_slice()) else {
        return None;
    };
    let ru = super::exact_eval::constant_rational(u)?;
    let rv = super::exact_eval::constant_rational(v)?;
    if ru.checked_mul(&rv).ok()? != crate::num::Rat::one() {
        return None;
    }
    let sign = if ru.is_positive() { 1 } else { -1 };
    Some(Expr::mul(vec![
        Expr::rat(sign, 2),
        Expr::constant(MathConst::Pi),
    ]))
}

/// Expands 2-term angle sums `sin(A + B)` and `cos(A + B)` one level for identity checks.
fn expand_angle_sums(expr: &Expr, depth: usize) -> Expr {
    if depth > 32 {
        return expr.clone();
    }
    let next = depth + 1;
    match expr {
        Expr::Func(kind, args)
            if matches!(kind, FuncKind::Sin | FuncKind::Cos) && args.len() == 1 =>
        {
            if let Expr::Add(terms) = &args[0]
                && terms.len() == 2
            {
                let (a, b) = (terms[0].clone(), terms[1].clone());
                let sa = Expr::func(FuncKind::Sin, vec![a.clone()]);
                let ca = Expr::func(FuncKind::Cos, vec![a]);
                let sb = Expr::func(FuncKind::Sin, vec![b.clone()]);
                let cb = Expr::func(FuncKind::Cos, vec![b]);
                return if *kind == FuncKind::Sin {
                    Expr::add(vec![Expr::mul(vec![sa, cb]), Expr::mul(vec![ca, sb])])
                } else {
                    Expr::add(vec![
                        Expr::mul(vec![ca, cb]),
                        Expr::mul(vec![Expr::int(-1), sa, sb]),
                    ])
                };
            }
            Expr::func(*kind, vec![expand_angle_sums(&args[0], next)])
        }
        Expr::Add(items) => Expr::add(items.iter().map(|i| expand_angle_sums(i, next)).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(|i| expand_angle_sums(i, next)).collect()),
        Expr::Pow(base, exp) => {
            Expr::pow(expand_angle_sums(base, next), expand_angle_sums(exp, next))
        }
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|a| expand_angle_sums(a, next)).collect(),
        ),
        other => other.clone(),
    }
}
