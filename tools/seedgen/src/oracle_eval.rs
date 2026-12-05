//! Independent real-valued `f64` evaluator for planted-truth checks.
//!
//! Deliberately shares no code with the solver or its verifier: it walks the public
//! expression IR only and applies textbook real-analysis conventions.

use core::f64::consts::{E, FRAC_PI_2, PI};

use math_core::ast::{Expr, FuncKind, MathConst};
use math_core::num::{Int, Rat};

/// Why an expression could not be evaluated to a finite real number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// A symbol had no binding.
    Unbound(String),
    /// The node kind has no real-valued meaning here.
    Unsupported(&'static str),
    /// A function was applied outside its real domain.
    Domain(&'static str),
    /// The result overflowed or was not a number.
    NonFinite,
}

/// Variable bindings, searched front to back.
pub type Env<'a> = [(&'a str, f64)];

/// Relative-plus-absolute tolerance check `|got - exp| <= tol * (1 + |exp|)`.
#[must_use]
pub fn approx_eq(got: f64, exp: f64, tol: f64) -> bool {
    got.is_finite() && exp.is_finite() && (got - exp).abs() <= tol * (1.0 + exp.abs())
}

/// Evaluates `expr` to a finite real number under `env`.
///
/// # Errors
///
/// Returns [`EvalError`] for unbound symbols, unsupported nodes, domain violations and
/// non-finite results.
pub fn eval(expr: &Expr, env: &Env<'_>) -> Result<f64, EvalError> {
    let value = match expr {
        Expr::Int(value) => int_to_f64(value)?,
        Expr::Rat(value) => rat_to_f64(value)?,
        Expr::Const(MathConst::Pi) => PI,
        Expr::Const(MathConst::E) => E,
        Expr::Const(_) => return Err(EvalError::Unsupported("non-real constant")),
        Expr::Symbol(sym) => lookup(sym.as_str(), env)?,
        Expr::Add(terms) => terms
            .iter()
            .try_fold(0.0, |acc, t| Ok(acc + eval(t, env)?))?,
        Expr::Mul(factors) => factors
            .iter()
            .try_fold(1.0, |acc, f| Ok(acc * eval(f, env)?))?,
        Expr::Pow(base, exp) => eval_pow(base, exp, env)?,
        Expr::Func(kind, args) => eval_func(*kind, args, env)?,
        _ => return Err(EvalError::Unsupported("non-evaluable node")),
    };
    finite(value)
}

fn finite(value: f64) -> Result<f64, EvalError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(EvalError::NonFinite)
    }
}

fn lookup(name: &str, env: &Env<'_>) -> Result<f64, EvalError> {
    env.iter()
        .find(|(key, _)| *key == name)
        .map(|(_, value)| *value)
        .ok_or_else(|| EvalError::Unbound(name.to_owned()))
}

fn int_to_f64(value: &Int) -> Result<f64, EvalError> {
    match value.to_i64() {
        Some(small) => Ok(small as f64),
        None => value
            .to_string()
            .parse::<f64>()
            .map_err(|_| EvalError::NonFinite),
    }
}

fn rat_to_f64(value: &Rat) -> Result<f64, EvalError> {
    Ok(int_to_f64(&value.numer())? / int_to_f64(&value.denom())?)
}

/// Exponent as an exact `(numerator, denominator)` pair when it is a small rational.
fn exact_exponent(exp: &Expr) -> Option<(i64, i64)> {
    match exp {
        Expr::Int(value) => Some((value.to_i64()?, 1)),
        Expr::Rat(value) => Some((value.numer().to_i64()?, value.denom().to_i64()?)),
        _ => None,
    }
}

fn eval_pow(base: &Expr, exp: &Expr, env: &Env<'_>) -> Result<f64, EvalError> {
    let b = eval(base, env)?;
    if let Some((num, den)) = exact_exponent(exp) {
        if den == 1 {
            let n = i32::try_from(num).map_err(|_| EvalError::NonFinite)?;
            return finite(b.powi(n));
        }
        if b < 0.0 {
            if den % 2 == 0 {
                return Err(EvalError::Domain("even root of a negative number"));
            }
            // Real odd root: sign follows the numerator parity.
            let magnitude = (-b).powf(num as f64 / den as f64);
            return Ok(if num % 2 == 0 { magnitude } else { -magnitude });
        }
    }
    let e = eval(exp, env)?;
    if b < 0.0 {
        return Err(EvalError::Domain("negative base with real exponent"));
    }
    finite(b.powf(e))
}

fn eval_func(kind: FuncKind, args: &[Expr], env: &Env<'_>) -> Result<f64, EvalError> {
    match (kind, args) {
        (FuncKind::Log, [arg, base]) => {
            let (a, b) = (eval(arg, env)?, eval(base, env)?);
            if a <= 0.0 || b <= 0.0 || b == 1.0 {
                return Err(EvalError::Domain("log"));
            }
            Ok(a.ln() / b.ln())
        }
        (FuncKind::Root, [degree, radicand]) => eval_root(eval(degree, env)?, eval(radicand, env)?),
        (_, [arg]) => unary(kind, eval(arg, env)?),
        _ => Err(EvalError::Unsupported("function arity")),
    }
}

fn eval_root(degree: f64, radicand: f64) -> Result<f64, EvalError> {
    if degree.fract() != 0.0 || degree < 1.0 {
        return Err(EvalError::Domain("root degree"));
    }
    if radicand >= 0.0 {
        return Ok(radicand.powf(1.0 / degree));
    }
    if degree % 2.0 == 1.0 {
        Ok(-(-radicand).powf(1.0 / degree))
    } else {
        Err(EvalError::Domain("even root of a negative number"))
    }
}

fn guard(ok: bool, what: &'static str, value: f64) -> Result<f64, EvalError> {
    if ok {
        Ok(value)
    } else {
        Err(EvalError::Domain(what))
    }
}

fn recip(x: f64, what: &'static str) -> Result<f64, EvalError> {
    guard(x != 0.0, what, 1.0 / x)
}

fn unary(kind: FuncKind, x: f64) -> Result<f64, EvalError> {
    match kind {
        FuncKind::Sqrt => guard(x >= 0.0, "sqrt", x.sqrt()),
        FuncKind::Abs => Ok(x.abs()),
        FuncKind::Ln => guard(x > 0.0, "ln", x.ln()),
        FuncKind::Log10 => guard(x > 0.0, "log10", x.log10()),
        FuncKind::Sign => Ok(if x == 0.0 { 0.0 } else { x.signum() }),
        _ => trig(kind, x),
    }
}

fn trig(kind: FuncKind, x: f64) -> Result<f64, EvalError> {
    match kind {
        FuncKind::Sin => Ok(x.sin()),
        FuncKind::Cos => Ok(x.cos()),
        FuncKind::Tan => recip(x.cos(), "tan").map(|r| x.sin() * r),
        FuncKind::Cot => recip(x.sin(), "cot").map(|r| x.cos() * r),
        FuncKind::Sec => recip(x.cos(), "sec"),
        FuncKind::Csc => recip(x.sin(), "csc"),
        FuncKind::Asin => guard(x.abs() <= 1.0, "asin", x.asin()),
        FuncKind::Acos => guard(x.abs() <= 1.0, "acos", x.acos()),
        FuncKind::Atan => Ok(x.atan()),
        // Principal value in (0, pi), the school convention for arccot.
        FuncKind::Acot => Ok(FRAC_PI_2 - x.atan()),
        FuncKind::Asec => guard(x.abs() >= 1.0, "asec", (1.0 / x).acos()),
        FuncKind::Acsc => guard(x.abs() >= 1.0, "acsc", (1.0 / x).asin()),
        _ => hyperbolic(kind, x),
    }
}

fn hyperbolic(kind: FuncKind, x: f64) -> Result<f64, EvalError> {
    match kind {
        FuncKind::Sinh => Ok(x.sinh()),
        FuncKind::Cosh => Ok(x.cosh()),
        FuncKind::Tanh => Ok(x.tanh()),
        FuncKind::Coth => recip(x.tanh(), "coth"),
        FuncKind::Sech => Ok(1.0 / x.cosh()),
        FuncKind::Csch => recip(x.sinh(), "csch"),
        FuncKind::Asinh => Ok(x.asinh()),
        FuncKind::Acosh => guard(x >= 1.0, "acosh", x.acosh()),
        FuncKind::Atanh => guard(x.abs() < 1.0, "atanh", x.atanh()),
        FuncKind::Acoth => guard(x.abs() > 1.0, "acoth", (1.0 / x).atanh()),
        FuncKind::Asech => guard(x > 0.0 && x <= 1.0, "asech", (1.0 / x).acosh()),
        FuncKind::Acsch => recip(x, "acsch").map(f64::asinh),
        _ => Err(EvalError::Unsupported("function kind")),
    }
}
