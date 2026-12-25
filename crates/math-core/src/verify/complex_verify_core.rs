//! Exact complex arithmetic over `Q(sqrt(d))[i]`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::rational_eval;
use super::trig_equiv_angles;

const MAX_COMPLEX_DEPTH: usize = 64;

/// Exact complex number with quadratic-surd real and imaginary parts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Complex {
    pub(super) re: QuadSurd,
    pub(super) im: QuadSurd,
}

impl Complex {
    pub(super) fn new(re: QuadSurd, im: QuadSurd) -> Self {
        Self { re, im }
    }

    pub(super) fn real(value: QuadSurd) -> Self {
        Self::new(value, zero())
    }

    pub(super) fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    pub(super) fn add(&self, other: &Self) -> Option<Self> {
        Some(Self::new(
            self.re.checked_add(&other.re).ok()?,
            self.im.checked_add(&other.im).ok()?,
        ))
    }

    pub(super) fn sub(&self, other: &Self) -> Option<Self> {
        Some(Self::new(
            self.re.checked_sub(&other.re).ok()?,
            self.im.checked_sub(&other.im).ok()?,
        ))
    }

    pub(super) fn mul(&self, other: &Self) -> Option<Self> {
        let ac = self.re.checked_mul(&other.re).ok()?;
        let bd = self.im.checked_mul(&other.im).ok()?;
        let ad = self.re.checked_mul(&other.im).ok()?;
        let bc = self.im.checked_mul(&other.re).ok()?;
        Some(Self::new(
            ac.checked_sub(&bd).ok()?,
            ad.checked_add(&bc).ok()?,
        ))
    }

    pub(super) fn inverse(&self) -> Option<Self> {
        let norm = self.mul_norm()?;
        if norm.is_zero() {
            return None;
        }
        let re = self.re.checked_div(&norm).ok()?;
        let im = self.im.checked_div(&norm).ok()?;
        Some(Self::new(re, zero().checked_sub(&im).ok()?))
    }

    fn mul_norm(&self) -> Option<QuadSurd> {
        let re = self.re.checked_mul(&self.re).ok()?;
        let im = self.im.checked_mul(&self.im).ok()?;
        re.checked_add(&im).ok()
    }

    fn is_unit_axis(&self) -> bool {
        let one_val = one();
        let neg_one = zero().checked_sub(&one_val).ok();
        let re_unit = self.re == one_val || neg_one.as_ref() == Some(&self.re);
        let im_unit = self.im == one_val || neg_one.as_ref() == Some(&self.im);
        (self.im.is_zero() && re_unit) || (self.re.is_zero() && im_unit)
    }

    pub(super) fn pow(&self, exponent: i64) -> Option<Self> {
        if self.is_zero() && exponent <= 0 {
            return None;
        }
        let exponent = if self.is_unit_axis() {
            exponent.rem_euclid(4)
        } else {
            exponent
        };
        let magnitude = exponent.unsigned_abs();
        let mut result = Complex::real(one());
        let mut base = self.clone();
        let mut power = magnitude;
        while power > 0 {
            if power & 1 == 1 {
                result = result.mul(&base)?;
            }
            power >>= 1;
            if power > 0 {
                base = base.mul(&base)?;
            }
        }
        if exponent < 0 {
            result.inverse()
        } else {
            Some(result)
        }
    }

    fn conjugate(&self) -> Option<Self> {
        Some(Self::new(
            self.re.clone(),
            zero().checked_sub(&self.im).ok()?,
        ))
    }

    pub(super) fn abs(&self) -> Option<QuadSurd> {
        rational_eval::sqrt_value(&self.mul_norm()?)
    }
}

fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

fn expr_int(expr: &Expr) -> Option<i64> {
    expr_int_depth(expr, 0)
}

fn expr_int_depth(expr: &Expr, depth: usize) -> Option<i64> {
    if depth > MAX_COMPLEX_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(value) => value.to_i64(),
        Expr::Rat(value) if value.is_integer() => value.numer().to_i64(),
        Expr::Mul(items) => items.iter().try_fold(1i64, |acc, item| {
            acc.checked_mul(expr_int_depth(item, depth + 1)?)
        }),
        _ => None,
    }
}

fn expr_rat(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        _ => None,
    }
}

/// Splits a real exact expression into its surd value.
pub(super) fn real_value(expr: &Expr) -> Option<QuadSurd> {
    let value = split(expr)?;
    value.im.is_zero().then_some(value.re)
}

/// Splits an expression into an exact complex value.
pub(super) fn split(expr: &Expr) -> Option<Complex> {
    split_with(expr, &BTreeMap::new(), 0)
}

/// Returns true when both expressions denote the same exact complex value.
pub(super) fn equivalent(left: &Expr, right: &Expr) -> bool {
    match (split(left), split(right)) {
        (Some(a), Some(b)) => a == b,
        _ => super::complex_multisurd::equivalent(left, right),
    }
}

/// Returns true when `expr` is exactly zero.
pub(super) fn is_zero(expr: &Expr) -> bool {
    split(expr).is_some_and(|value| value.is_zero())
}

fn split_with(expr: &Expr, env: &BTreeMap<SymbolId, Complex>, depth: usize) -> Option<Complex> {
    if depth > MAX_COMPLEX_DEPTH {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Some(Complex::real(QuadSurd::from_rat(&Rat::from_int(
            value.clone(),
        )))),
        Expr::Rat(value) => Some(Complex::real(QuadSurd::from_rat(value))),
        Expr::Const(MathConst::I) => Some(Complex::new(zero(), one())),
        Expr::Const(_) => None,
        Expr::Symbol(name) => env.get(name).cloned(),
        Expr::Add(items) => fold_add(items, env, next),
        Expr::Mul(items) => fold_mul(items, env, next),
        Expr::Pow(base, exponent) => pow_expr(base, exponent, env, next),
        Expr::Func(kind, args) => func_value(*kind, args, env, next),
        Expr::Rel(_, _, _) | Expr::System(_) | Expr::Opaque(_) => None,
        Expr::Deriv { .. }
        | Expr::Limit { .. }
        | Expr::Integral { .. }
        | Expr::EvalBar { .. }
        | Expr::Sum { .. }
        | Expr::Matrix(_)
        | Expr::Det(_)
        | Expr::FuncCall { .. } => None,
    }
}

fn fold_add(items: &[Expr], env: &BTreeMap<SymbolId, Complex>, depth: usize) -> Option<Complex> {
    let mut total = Complex::real(zero());
    for item in items {
        total = total.add(&split_with(item, env, depth)?)?;
    }
    Some(total)
}

fn fold_mul(items: &[Expr], env: &BTreeMap<SymbolId, Complex>, depth: usize) -> Option<Complex> {
    let mut total = Complex::real(one());
    for item in items {
        total = total.mul(&split_with(item, env, depth)?)?;
    }
    Some(total)
}

fn pow_expr(
    base: &Expr,
    exponent: &Expr,
    env: &BTreeMap<SymbolId, Complex>,
    depth: usize,
) -> Option<Complex> {
    if matches!(base, Expr::Const(MathConst::E))
        && let Some(angle) = imaginary_angle(exponent)
    {
        return exponential_value(&angle);
    }
    if let Some(power) = expr_int(exponent) {
        return split_with(base, env, depth)?.pow(power);
    }
    let power = expr_rat(exponent)?;
    if power.numer().is_one() && power.denom() == Int::from_i64(2) {
        return square_root(split_with(base, env, depth)?);
    }
    None
}

fn abs_surd(value: &QuadSurd) -> Option<QuadSurd> {
    match value.sign_real().ok()? {
        core::cmp::Ordering::Less => zero().checked_sub(value).ok(),
        _ => Some(value.clone()),
    }
}

fn square_root(value: Complex) -> Option<Complex> {
    if value.im.is_zero() {
        let sign = value.re.sign_real().ok()?;
        let magnitude = rational_eval::sqrt_value(&abs_surd(&value.re)?)?;
        return Some(if sign == core::cmp::Ordering::Less {
            Complex::new(zero(), magnitude)
        } else {
            Complex::real(magnitude)
        });
    }
    None
}

fn imaginary_angle(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Const(MathConst::I) => Some(Expr::int(1)),
        Expr::Mul(items) => {
            let mut seen = false;
            let mut rest = Vec::new();
            for item in items {
                if matches!(item, Expr::Const(MathConst::I)) && !seen {
                    seen = true;
                } else {
                    rest.push(item.clone());
                }
            }
            seen.then(|| match rest.len() {
                1 => rest[0].clone(),
                _ => Expr::mul(rest),
            })
        }
        _ => None,
    }
}

fn exponential_value(angle: &Expr) -> Option<Complex> {
    let cos = trig_value(FuncKind::Cos, angle)?;
    let sin = trig_value(FuncKind::Sin, angle)?;
    Some(Complex::new(cos, sin))
}

pub(super) fn trig_value(kind: FuncKind, argument: &Expr) -> Option<QuadSurd> {
    let value = trig_equiv_angles::special_value(kind, argument)?;
    real_value(&value)
}

fn func_value(
    kind: FuncKind,
    args: &[Expr],
    env: &BTreeMap<SymbolId, Complex>,
    depth: usize,
) -> Option<Complex> {
    let first = args.first()?;
    match kind {
        FuncKind::Sqrt => square_root(split_with(first, env, depth)?),
        FuncKind::Root if args.len() == 2 => {
            let degree = expr_int(&args[0])?;
            if degree == 2 {
                square_root(split_with(&args[1], env, depth)?)
            } else {
                None
            }
        }
        FuncKind::Abs => Some(Complex::real(split_with(first, env, depth)?.abs()?)),
        FuncKind::Re => Some(Complex::real(split_with(first, env, depth)?.re)),
        FuncKind::Im => Some(Complex::real(split_with(first, env, depth)?.im)),
        FuncKind::Conj => split_with(first, env, depth)?.conjugate(),
        FuncKind::Sin | FuncKind::Cos => {
            let value = trig_equiv_angles::special_value(kind, first)?;
            split_with(&value, env, depth)
        }
        FuncKind::Mixed if args.len() == 3 => {
            let sum = Expr::mixed_to_sum(args)?;
            split_with(&sum, env, depth)
        }
        _ => None,
    }
}

/// Verifies that `root` is an exact complex zero of `problem`.
pub(super) fn check_complex_root(problem: &Expr, var: &SymbolId, root: &Expr) -> bool {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return false;
    };
    let Some(value) = split(root) else {
        return false;
    };
    let mut env = BTreeMap::new();
    env.insert(var.clone(), value);
    residual_is_zero(left, right, &env)
}

/// Evaluates `expr` at a complex point and reports whether it vanishes.
pub(super) fn vanishes_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let Some(value) = split(point) else {
        return false;
    };
    let mut env = BTreeMap::new();
    env.insert(var.clone(), value);
    match expr {
        Expr::Rel(RelOp::Eq, left, right) => residual_is_zero(left, right, &env),
        _ => split_with(expr, &env, 0).is_some_and(|residual| residual.is_zero()),
    }
}

/// Returns true when an expression denotes a provably non-zero constant.
pub(super) fn is_provably_nonzero(expr: &Expr) -> bool {
    split(expr).is_some_and(|value| !value.is_zero())
        || super::complex_multisurd::is_provably_nonzero(expr)
}

fn residual_is_zero(left: &Expr, right: &Expr, env: &BTreeMap<SymbolId, Complex>) -> bool {
    let (Some(first), Some(second)) = (split_with(left, env, 0), split_with(right, env, 0)) else {
        return false;
    };
    first
        .sub(&second)
        .is_some_and(|residual| residual.is_zero())
}
