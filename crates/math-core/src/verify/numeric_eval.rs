//! Deterministic real-valued evaluator used only by independent numerical
//! checks. Every non-finite intermediate value is rejected.

use std::collections::BTreeMap;

use crate::ast::{DivergenceKind, Expr, FuncKind, MathConst, SymbolId};
use crate::num::{Int, Rat};

/// Maximum expression nesting accepted by the evaluator.
const MAX_EVAL_DEPTH: usize = 96;
/// Any intermediate magnitude above this is treated as overflow.
const MAX_MAGNITUDE: f64 = 1e150;
/// Guards against division by, or evaluation at, a pole.
const POLE_EPSILON: f64 = 1e-12;
/// Maximum endpoint magnitude converted into an approximate rational bound.
const MAX_APPROX_BOUND: f64 = 1e9;

/// Evaluates `expr` over the reals, returning `None` on any domain violation,
/// non-finite result or depth-budget overflow.
pub(crate) fn eval_real(expr: &Expr, env: &BTreeMap<SymbolId, f64>) -> Option<f64> {
    eval(expr, env, 0)
}

/// Evaluates `expr` at a single point of `var`.
pub(crate) fn eval_at(expr: &Expr, var: &SymbolId, point: f64) -> Option<f64> {
    let mut env = BTreeMap::new();
    env.insert(var.clone(), point);
    eval_real(expr, &env)
}

/// Evaluates a variable-free expression numerically (`f64`).
///
/// Never use this function to certify `Confidence::Proved`.
pub(crate) fn numeric_value(expr: &Expr) -> Option<f64> {
    eval_real(expr, &BTreeMap::new())
}

/// Returns the exact rational held by a literal, if any.
pub(crate) fn constant_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}

/// Builds the canonical literal for an exact rational.
pub(crate) fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

/// Converts a rational to `f64` using exact decimal parsing.
pub(crate) fn rat_to_f64_opt(value: &Rat) -> Option<f64> {
    rat_to_f64(value)
}

/// Returns a rational strictly inside `value` on the requested side.
pub(crate) fn approximate_rat(value: f64, low: bool) -> Option<Rat> {
    if !value.is_finite() || value.abs() > MAX_APPROX_BOUND {
        return None;
    }
    let scaled = value * 1_000_000.0;
    let units = if low {
        scaled.floor() as i64 + 1
    } else {
        scaled.ceil() as i64 - 1
    };
    Rat::new(Int::from_i64(units), Int::from_i64(1_000_000)).ok()
}

fn eval(expr: &Expr, env: &BTreeMap<SymbolId, f64>, depth: usize) -> Option<f64> {
    if depth > MAX_EVAL_DEPTH {
        return None;
    }
    let next = depth + 1;
    let value = match expr {
        Expr::Int(value) => int_to_f64(value)?,
        Expr::Rat(value) => rat_to_f64(value)?,
        Expr::Const(MathConst::Pi) => std::f64::consts::PI,
        Expr::Const(MathConst::E) => std::f64::consts::E,
        Expr::Const(MathConst::I | MathConst::Infinity) => return None,
        Expr::Symbol(name) => *env.get(name)?,
        Expr::Add(items) => items
            .iter()
            .try_fold(0.0, |total, item| Some(total + eval(item, env, next)?))?,
        Expr::Mul(items) => items
            .iter()
            .try_fold(1.0, |total, item| Some(total * eval(item, env, next)?))?,
        Expr::Pow(base, exponent) => power(eval(base, env, next)?, eval(exponent, env, next)?)?,
        Expr::Func(kind, args) => {
            let values = args
                .iter()
                .map(|arg| eval(arg, env, next))
                .collect::<Option<Vec<_>>>()?;
            apply(*kind, &values)?
        }
        _ => return None,
    };
    finite(value)
}

fn finite(value: f64) -> Option<f64> {
    (value.is_finite() && value.abs() <= MAX_MAGNITUDE).then_some(value)
}

fn int_to_f64(value: &Int) -> Option<f64> {
    if let Some(n) = value.to_i64() {
        return Some(n as f64);
    }
    let parsed: f64 = value.to_string().parse().ok()?;
    parsed.is_finite().then_some(parsed)
}

fn rat_to_f64(value: &Rat) -> Option<f64> {
    let numerator = int_to_f64(&value.numer())?;
    let denominator = int_to_f64(&value.denom())?;
    if denominator == 0.0 {
        return None;
    }
    let quotient = numerator / denominator;
    quotient.is_finite().then_some(quotient)
}

fn power(base: f64, exponent: f64) -> Option<f64> {
    if base == 0.0 && exponent <= 0.0 {
        return None;
    }
    if base < 0.0 {
        let rounded = exponent.round();
        if (exponent - rounded).abs() > POLE_EPSILON || rounded.abs() > 1e9 {
            return None;
        }
        let magnitude = base.abs().powf(rounded);
        return Some(if rounded % 2.0 == 0.0 {
            magnitude
        } else {
            -magnitude
        });
    }
    Some(base.powf(exponent))
}

#[allow(clippy::too_many_lines)]
fn apply(kind: FuncKind, values: &[f64]) -> Option<f64> {
    let u = *values.first()?;
    match kind {
        FuncKind::Sqrt => (u >= 0.0).then(|| u.sqrt()),
        FuncKind::Abs => Some(u.abs()),
        FuncKind::Root => root(*values.first()?, *values.get(1)?),
        FuncKind::Ln => (u > 0.0).then(|| u.ln()),
        FuncKind::Log10 => (u > 0.0).then(|| u.log10()),
        FuncKind::Log => logarithm(u, *values.get(1)?),
        FuncKind::Sin => Some(u.sin()),
        FuncKind::Cos => Some(u.cos()),
        FuncKind::Tan => pole(u.cos()).map(|cos| u.sin() / cos),
        FuncKind::Cot => pole(u.sin()).map(|sin| u.cos() / sin),
        FuncKind::Sec => pole(u.cos()).map(|cos| 1.0 / cos),
        FuncKind::Csc => pole(u.sin()).map(|sin| 1.0 / sin),
        FuncKind::Asin => (-1.0..=1.0).contains(&u).then(|| u.asin()),
        FuncKind::Acos => (-1.0..=1.0).contains(&u).then(|| u.acos()),
        FuncKind::Atan => Some(u.atan()),
        FuncKind::Acot => Some(std::f64::consts::FRAC_PI_2 - u.atan()),
        FuncKind::Asec => (u.abs() >= 1.0).then(|| (1.0 / u).acos()),
        FuncKind::Acsc => (u.abs() >= 1.0).then(|| (1.0 / u).asin()),
        FuncKind::Sinh => Some(u.sinh()),
        FuncKind::Cosh => Some(u.cosh()),
        FuncKind::Tanh => Some(u.tanh()),
        FuncKind::Coth => pole(u.tanh()).map(|value| 1.0 / value),
        FuncKind::Sech => Some(1.0 / u.cosh()),
        FuncKind::Csch => pole(u.sinh()).map(|value| 1.0 / value),
        FuncKind::Asinh => Some(u.asinh()),
        FuncKind::Acosh => (u >= 1.0).then(|| u.acosh()),
        FuncKind::Atanh => (u.abs() < 1.0).then(|| u.atanh()),
        FuncKind::Acoth => (u.abs() > 1.0).then(|| (1.0 / u).atanh()),
        FuncKind::Asech => (u > 0.0 && u <= 1.0).then(|| (1.0 / u).acosh()),
        FuncKind::Acsch => pole(u).map(|value| (1.0 / value).asinh()),
        FuncKind::Sign => Some(if u > 0.0 {
            1.0
        } else if u < 0.0 {
            -1.0
        } else {
            0.0
        }),
        FuncKind::Mixed => {
            let den = *values.get(2)?;
            if den == 0.0 {
                return None;
            }
            Some(*values.first()? + *values.get(1)? / den)
        }
        FuncKind::Percent => values.first().map(|value| value / 100.0),
        FuncKind::Factorial
        | FuncKind::Choose
        | FuncKind::Perm
        | FuncKind::Re
        | FuncKind::Im
        | FuncKind::Conj
        | FuncKind::Arg
        | FuncKind::Gcd
        | FuncKind::Lcm
        | FuncKind::Mod
        | FuncKind::PrimeFactor
        | FuncKind::PolyDiv
        | FuncKind::Grad
        | FuncKind::Taylor
        | FuncKind::Laplace
        | FuncKind::InvLaplace
        | FuncKind::Lu
        | FuncKind::Qr
        | FuncKind::Nullspace
        | FuncKind::Colspace => None,
    }
}

fn pole(value: f64) -> Option<f64> {
    (value.abs() > POLE_EPSILON).then_some(value)
}

fn logarithm(argument: f64, base: f64) -> Option<f64> {
    if argument <= 0.0 || base <= 0.0 || (base - 1.0).abs() <= POLE_EPSILON {
        return None;
    }
    Some(argument.ln() / base.ln())
}

fn root(degree: f64, radicand: f64) -> Option<f64> {
    let rounded = degree.round();
    if degree <= 0.0 || (degree - rounded).abs() > POLE_EPSILON {
        return None;
    }
    let even = (rounded as i64) % 2 == 0;
    if even && radicand < 0.0 {
        return None;
    }
    if radicand < 0.0 {
        return Some(-(-radicand).powf(1.0 / rounded));
    }
    Some(radicand.powf(1.0 / rounded))
}

/// Ordered deterministic candidate stream covering five magnitude bands.
pub(crate) fn candidates() -> Vec<f64> {
    let bands = [
        (-0.91, 0.91, 48),
        (-4.3, 4.3, 64),
        (0.13, 12.7, 64),
        (10.1, 50.7, 64),
        (-50.7, -10.1, 64),
    ];
    bands
        .iter()
        .flat_map(|&(low, high, count)| {
            (1..=count).map(move |index| {
                low + (high - low) * (index as f64 * 0.618_033_988_749_894_9).fract()
            })
        })
        .collect()
}

/// Eight-point Gauss-Legendre nodes and weights on `[-1, 1]`.
pub(crate) const GAUSS_NODES: [f64; 4] = [
    0.1834346424956498,
    0.525532409916329,
    0.7966664774136267,
    0.9602898564975363,
];
/// Eight-point Gauss-Legendre weights on `[-1, 1]`.
pub(crate) const GAUSS_WEIGHTS: [f64; 4] = [
    0.362683783378362,
    0.3137066458778873,
    0.2223810344533745,
    0.1012285362903763,
];

/// Claimed limit shape accepted by the sequence matcher.
pub(crate) enum Claim {
    Finite(f64),
    Diverges(DivergenceKind),
}

/// Matches one directional sample sequence against a claimed limit.
pub(crate) fn sequence_matches(values: &[f64], claim: &Claim) -> bool {
    if values.len() < 3 {
        return false;
    }
    match claim {
        Claim::Finite(limit) => {
            let tolerance = 1e-3 * (1.0 + limit.abs());
            values[values.len() - 3..]
                .iter()
                .all(|value| (value - limit).abs() <= tolerance)
        }
        Claim::Diverges(DivergenceKind::PosInfinity) => diverges(values, true),
        Claim::Diverges(DivergenceKind::NegInfinity) => diverges(values, false),
        Claim::Diverges(DivergenceKind::DoesNotExist) => false,
    }
}

pub(crate) fn diverges(values: &[f64], positive: bool) -> bool {
    if values.len() < 3 {
        return false;
    }
    let tail = &values[values.len() - 3..];
    let target = if positive { 1.0 } else { -1.0 };
    let signed = tail.iter().all(|value| value.signum() == target);
    let monotone = tail
        .windows(2)
        .all(|pair| (pair[1] - pair[0]) * target > 0.0);
    let (last, previous) = (tail[2].abs(), tail[1].abs());
    signed && monotone && last > 1.0 && (last - previous) >= 0.01 * last
}
