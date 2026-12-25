//! Exact rectangular and polar complex arithmetic over `Q(sqrt(d))[i]`.

#![forbid(unsafe_code)]

use crate::ast::{Answer, Expr, FuncKind, MathConst, Unsupported};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::kernels::KernelOutcome;

/// Recursion cap mirroring the independent verifier.
const MAX_DEPTH: usize = 64;
/// Magnitude cap for exact integer powers.
const MAX_POWER: i64 = 256;

/// Exact complex value with quadratic-surd real and imaginary parts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CVal {
    pub(crate) re: QuadSurd,
    pub(crate) im: QuadSurd,
}

impl CVal {
    pub(crate) fn new(re: QuadSurd, im: QuadSurd) -> Self {
        Self { re, im }
    }

    pub(crate) fn real(value: QuadSurd) -> Self {
        Self::new(value.clone(), zero())
    }

    pub(crate) fn add(&self, other: &Self) -> Result<Self, Unsupported> {
        Ok(Self::new(
            self.re.checked_add(&other.re)?,
            self.im.checked_add(&other.im)?,
        ))
    }

    pub(crate) fn sub(&self, other: &Self) -> Result<Self, Unsupported> {
        Ok(Self::new(
            self.re.checked_sub(&other.re)?,
            self.im.checked_sub(&other.im)?,
        ))
    }

    pub(crate) fn mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let ac = self.re.checked_mul(&other.re)?;
        let bd = self.im.checked_mul(&other.im)?;
        let ad = self.re.checked_mul(&other.im)?;
        let bc = self.im.checked_mul(&other.re)?;
        Ok(Self::new(ac.checked_sub(&bd)?, ad.checked_add(&bc)?))
    }

    pub(crate) fn inverse(&self) -> Result<Self, Unsupported> {
        let norm = norm_surd(self)?;
        if norm.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        Ok(Self::new(
            self.re.checked_div(&norm)?,
            neg(&self.im.checked_div(&norm)?)?,
        ))
    }

    fn is_unit_axis(&self) -> bool {
        let one_val = one();
        let neg_one = neg(&one_val).ok();
        let re_unit = self.re == one_val || neg_one.as_ref() == Some(&self.re);
        let im_unit = self.im == one_val || neg_one.as_ref() == Some(&self.im);
        (self.im.is_zero() && re_unit) || (self.re.is_zero() && im_unit)
    }

    fn pow_int(&self, exponent: i64) -> Result<Self, Unsupported> {
        let exponent = if self.is_unit_axis() {
            exponent.rem_euclid(4)
        } else {
            exponent
        };
        if exponent.unsigned_abs() > MAX_POWER as u64 {
            return Err(Unsupported::OutOfScope("complex_power_budget"));
        }
        let mut result = Self::real(one());
        let mut base = self.clone();
        let mut power = exponent.unsigned_abs();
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
            Ok(result)
        }
    }
}

fn zero() -> QuadSurd {
    QuadSurd::from_rat(&Rat::zero())
}

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

fn neg(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    zero().checked_sub(value)
}

/// Negates an exact surd for shared use by the roots engine.
pub(crate) fn neg_surd(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    neg(value)
}

/// Returns `re^2 + im^2` as an exact surd.
pub(crate) fn norm_surd(value: &CVal) -> Result<QuadSurd, Unsupported> {
    let re = value.re.checked_mul(&value.re)?;
    let im = value.im.checked_mul(&value.im)?;
    re.checked_add(&im)
}

/// Evaluates a closed expression to an exact complex value.
pub(crate) fn eval(expr: &Expr, depth: usize) -> Result<CVal, Unsupported> {
    if depth > MAX_DEPTH {
        return Err(Unsupported::OutOfScope("expr_depth_exceeded"));
    }
    let next = depth + 1;
    match expr {
        Expr::Int(value) => Ok(CVal::real(QuadSurd::from_rat(&Rat::from_int(
            value.clone(),
        )))),
        Expr::Rat(value) => Ok(CVal::real(QuadSurd::from_rat(value))),
        Expr::Const(MathConst::I) => Ok(CVal::new(zero(), one())),
        Expr::Const(_) | Expr::Symbol(_) => Err(Unsupported::OutOfScope("complex_unrepresentable")),
        Expr::Add(items) => {
            let mut total = CVal::real(zero());
            for item in items {
                total = total.add(&eval(item, next)?)?;
            }
            Ok(total)
        }
        Expr::Mul(items) => {
            let mut total = CVal::real(one());
            for item in items {
                total = total.mul(&eval(item, next)?)?;
            }
            Ok(total)
        }
        Expr::Pow(base, exponent) => pow_eval(base, exponent, next),
        Expr::Func(kind, args) => func_eval(*kind, args, next),
        _ => Err(Unsupported::OutOfScope("complex_unrepresentable")),
    }
}

fn pow_eval(base: &Expr, exponent: &Expr, depth: usize) -> Result<CVal, Unsupported> {
    if let Some(power) = as_i64(exponent) {
        return eval(base, depth)?.pow_int(power);
    }
    if is_half(exponent) {
        return sqrt_val(&eval(base, depth)?);
    }
    Err(Unsupported::OutOfScope("complex_unrepresentable"))
}

fn sqrt_val(value: &CVal) -> Result<CVal, Unsupported> {
    if !value.im.is_zero() {
        return Err(Unsupported::OutOfScope("complex_unrepresentable"));
    }
    if value.re.b().is_zero() {
        if value.re.a().is_negative() {
            let magnitude = QuadSurd::from_sqrt_rat(&neg_rat(value.re.a()))?;
            return Ok(CVal::new(zero(), magnitude));
        }
        let root = QuadSurd::from_sqrt_rat(value.re.a())?;
        return Ok(CVal::real(root));
    }
    Err(Unsupported::OutOfScope("complex_unrepresentable"))
}

fn abs_val(value: &CVal) -> Result<CVal, Unsupported> {
    let norm = norm_surd(value)?;
    if norm.b().is_zero() {
        return Ok(CVal::real(QuadSurd::from_sqrt_rat(norm.a())?));
    }
    Err(Unsupported::OutOfScope("complex_unrepresentable"))
}

fn func_eval(kind: FuncKind, args: &[Expr], depth: usize) -> Result<CVal, Unsupported> {
    match (kind, args) {
        (FuncKind::Sqrt, [arg]) => sqrt_val(&eval(arg, depth)?),
        (FuncKind::Root, [degree, radicand]) => {
            if as_i64(degree) != Some(2) {
                return Err(Unsupported::OutOfScope("complex_unrepresentable"));
            }
            sqrt_val(&eval(radicand, depth)?)
        }
        (FuncKind::Re, [arg]) => Ok(CVal::real(eval(arg, depth)?.re)),
        (FuncKind::Im, [arg]) => Ok(CVal::real(eval(arg, depth)?.im)),
        (FuncKind::Conj, [arg]) => {
            let value = eval(arg, depth)?;
            Ok(CVal::new(value.re, neg(&value.im)?))
        }
        (FuncKind::Abs, [arg]) => abs_val(&eval(arg, depth)?),
        (FuncKind::Arg, _) => Err(Unsupported::OutOfScope("complex_arg_use_polar")),
        _ => Err(Unsupported::OutOfScope("complex_unrepresentable")),
    }
}

fn as_i64(expr: &Expr) -> Option<i64> {
    as_i64_depth(expr, 0)
}

fn as_i64_depth(expr: &Expr, depth: usize) -> Option<i64> {
    if depth > MAX_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(value) => value.to_i64(),
        Expr::Rat(value) if value.is_integer() => value.numer().to_i64(),
        Expr::Mul(items) => items.iter().try_fold(1i64, |acc, item| {
            acc.checked_mul(as_i64_depth(item, depth + 1)?)
        }),
        _ => None,
    }
}

fn is_half(expr: &Expr) -> bool {
    match expr {
        Expr::Rat(value) => value.numer().is_one() && value.denom() == Int::from_i64(2),
        _ => false,
    }
}

fn neg_rat(value: &Rat) -> Rat {
    value.neg_val()
}

/// Builds a clean `a + b*i` expression, omitting zero parts and unit factors.
pub(crate) fn complex_expr(re: &QuadSurd, im: &QuadSurd) -> Expr {
    if im.is_zero() {
        return re.to_expr();
    }
    let imag = if im == &one() {
        Expr::constant(MathConst::I)
    } else if neg(im).is_ok_and(|value| value == one()) {
        Expr::mul(vec![Expr::int(-1), Expr::constant(MathConst::I)])
    } else {
        Expr::mul(vec![im.to_expr(), Expr::constant(MathConst::I)])
    };
    if re.is_zero() {
        imag
    } else {
        Expr::add(vec![re.to_expr(), imag])
    }
}

/// Builds the canonical rectangular form of an evaluated value.
pub(crate) fn rect_expr(value: &CVal) -> Result<Expr, Unsupported> {
    canon(&complex_expr(&value.re, &value.im))
}

/// Returns true when any subterm is `i` or a rectangular complex function.
pub(crate) fn contains_complex(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Const(MathConst::I)
            | Expr::Func(
                FuncKind::Re | FuncKind::Im | FuncKind::Conj | FuncKind::Arg,
                _
            )
    ) || expr.any_child(contains_complex)
}

/// True when any subterm is `i`, a complex function, or a negative even root.
pub(crate) fn contains_complex_or_neg_root(expr: &Expr) -> bool {
    contains_complex(expr) || super::complex_multisurd::contains_neg_even_root(expr)
}

/// Evaluates a closed complex expression to rectangular form.
pub(crate) fn arith_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some(roots) = super::complex_demoivre::demoivre_kernel(problem)? {
        return Ok(Some(roots));
    }
    if !contains_complex_or_neg_root(problem) {
        return Ok(None);
    }
    let (rect, re_im) = match eval(current, 0) {
        Ok(value) => (
            rect_expr(&value)?,
            (!value.re.is_zero() && !value.im.is_zero()).then_some((value.re, value.im)),
        ),
        Err(_) => {
            let ms = super::complex_multisurd::eval_expr(current)?;
            (ms.to_expr()?, None)
        }
    };
    let mut steps = super::m4_complex_steps::arith_steps(problem, &rect);
    if let [step] = steps.as_mut_slice()
        && step.detail.is_none()
        && matches!(problem, Expr::Add(_) | Expr::Mul(_))
        && problem.node_count() <= 64
        && let Some((re_val, im_val)) = re_im
    {
        let projection = |kind, part: &QuadSurd| crate::ast::CalcLine {
            kind: crate::ast::CalcKind::ExprChain,
            lhs: None,
            var: None,
            formula: None,
            chain: vec![Expr::func(kind, vec![problem.clone()]), part.to_expr()],
            confidence: crate::ast::Confidence::Proved,
        };
        step.detail = Some(crate::ast::StepDetail::Calculations(vec![
            projection(FuncKind::Re, &re_val),
            projection(FuncKind::Im, &im_val),
        ]));
    }
    Ok(super::m4_complex_steps::assemble(
        steps,
        Some(Answer::Expr(rect)),
    ))
}
