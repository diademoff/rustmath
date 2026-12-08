//! Principal polar and exponential certificates for exact complex values.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::ast::{Answer, ComplexForm, Expr, FuncKind, MathConst, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::complex::{contains_complex, eval, norm_surd, rect_expr};
use super::kernels::KernelOutcome;
use super::poly_extract::num_error;

fn one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::one())
}

fn neg(value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
    QuadSurd::from_rat(&Rat::zero()).checked_sub(value)
}

/// Returns the principal argument as a reduced `(num, den)` multiple of pi.
fn argument_frac(re: &QuadSurd, im: &QuadSurd) -> Result<(i64, i64), Unsupported> {
    if im.is_zero() {
        if re.sign_real()? == Ordering::Less {
            return Ok((1, 1));
        }
        return Ok((0, 1));
    }
    if re.is_zero() {
        if im.sign_real()? == Ordering::Less {
            return Ok((-1, 2));
        }
        return Ok((1, 2));
    }
    let ratio = im.checked_div(re)?;
    let one = one();
    let sqrt3 = QuadSurd::from_sqrt_int(&Int::from_i64(3))?;
    let third =
        QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(3)).map_err(num_error)?);
    let sqrt3_third = sqrt3.checked_mul(&third)?;
    let (mut num, den) = if ratio == one {
        (1, 4)
    } else if ratio == neg(&one)? {
        (-1, 4)
    } else if ratio == sqrt3 {
        (1, 3)
    } else if ratio == neg(&sqrt3)? {
        (-1, 3)
    } else if ratio == sqrt3_third {
        (1, 6)
    } else if ratio == neg(&sqrt3_third)? {
        (-1, 6)
    } else {
        return Err(Unsupported::OutOfScope("complex_polar_nonspecial_argument"));
    };
    if re.sign_real()? == Ordering::Less {
        num += den;
        if num > den {
            num -= 2 * den;
        }
    }
    Ok((num, den))
}

/// Returns exact `(cos, sin)` expressions for a principal-angle multiple of pi.
fn special_pair(num: i64, den: i64) -> Option<(Expr, Expr)> {
    let magnitude = num.unsigned_abs();
    let half = Expr::rat(1, 2);
    let sqrt2 = || Expr::func(FuncKind::Sqrt, vec![Expr::int(2)]);
    let sqrt3 = || Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]);
    let (cos_mag, sin_mag) = match (magnitude, den) {
        (0, _) => (Expr::int(1), Expr::int(0)),
        (1, 6) => (Expr::mul(vec![half.clone(), sqrt3()]), Expr::rat(1, 2)),
        (1, 4) => (
            Expr::mul(vec![half.clone(), sqrt2()]),
            Expr::mul(vec![half, sqrt2()]),
        ),
        (1, 3) => (Expr::rat(1, 2), Expr::mul(vec![Expr::rat(1, 2), sqrt3()])),
        (1, 2) => (Expr::int(0), Expr::int(1)),
        (2, 3) => (Expr::rat(1, 2), Expr::mul(vec![Expr::rat(1, 2), sqrt3()])),
        (3, 4) => (
            Expr::mul(vec![Expr::rat(1, 2), sqrt2()]),
            Expr::mul(vec![Expr::rat(1, 2), sqrt2()]),
        ),
        (5, 6) => (Expr::mul(vec![Expr::rat(1, 2), sqrt3()]), Expr::rat(1, 2)),
        (1, 1) => (Expr::int(1), Expr::int(0)),
        _ => return None,
    };
    let cos = if magnitude == den as u64 || matches!((magnitude, den), (2, 3) | (3, 4) | (5, 6)) {
        negate(cos_mag)
    } else {
        cos_mag
    };
    let sin = if num < 0 { negate(sin_mag) } else { sin_mag };
    Some((cos, sin))
}

fn negate(expr: Expr) -> Expr {
    if matches!(&expr, Expr::Int(value) if value.is_zero()) {
        expr
    } else {
        Expr::mul(vec![Expr::int(-1), expr])
    }
}

fn coeff_pi(num: i64, den: i64) -> Expr {
    let pi = Expr::constant(MathConst::Pi);
    match (num, den) {
        (0, _) => Expr::int(0),
        (1, 1) => pi,
        (-1, 1) => Expr::mul(vec![Expr::int(-1), pi]),
        _ => Expr::mul(vec![Expr::rat(num, den), pi]),
    }
}

/// Emits the full polar and exponential certificate for a closed expression.
pub(crate) fn polar_kernel(
    problem: &Expr,
    current: &Expr,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if !contains_complex(problem) {
        return Ok(None);
    }
    let value = eval(current, 0)?;
    let (num, den) = argument_frac(&value.re, &value.im)?;
    let (cos, sin) = special_pair(num, den)
        .ok_or(Unsupported::OutOfScope("complex_polar_nonspecial_argument"))?;
    let rect = rect_expr(&value)?;
    let modulus = Expr::func(FuncKind::Sqrt, vec![norm_surd(&value)?.to_expr()]);
    let argument = coeff_pi(num, den);
    let unit = Expr::constant(MathConst::I);
    let polar = Expr::mul(vec![
        modulus.clone(),
        Expr::add(vec![
            cos.clone(),
            Expr::mul(vec![unit.clone(), sin.clone()]),
        ]),
    ]);
    let exponential = Expr::mul(vec![
        modulus.clone(),
        Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![unit, argument.clone()]),
        ),
    ]);
    let form = ComplexForm {
        rectangular: rect.clone(),
        modulus: modulus.clone(),
        argument: argument.clone(),
        polar: polar.clone(),
        exponential,
    };
    let mut steps = Vec::new();
    if super::m4_complex_steps::distinct(&polar, &rect) {
        let mut step =
            super::m4_complex_steps::complex_step(polar.clone(), false, "complex_polar_form");
        step.detail = Some(super::m4_complex_steps::polar_detail(
            &value.re.to_expr(),
            &value.im.to_expr(),
            &modulus,
            &argument,
        ));
        steps.push(step);
    }
    let mut last = super::m4_complex_steps::complex_step(rect, true, "complex_polar_form");
    let mut args = Vec::new();
    for shape in super::steps_m4_alg::polar_shapes(&form) {
        super::steps_m4::push_unique(&mut args, shape, &last.after);
    }
    last.args = args;
    steps.push(last);
    Ok(super::m4_complex_steps::assemble(
        steps,
        Some(Answer::Complex(form)),
    ))
}
