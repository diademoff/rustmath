//! Elementary trigonometric powers and sine-cosine product integrals.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{NumError, Rat};

use super::integrate::linear_slope;

/// Integrates `sin^2`, `cos^2`, `sin^3`, `cos^3`, and `sin(a*x)*cos(b*x)`.
pub(crate) fn integrate(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = trig_power(expr, var)? {
        return Ok(Some(value));
    }
    trig_product(expr, var)
}

fn trig_power(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Pow(base, exponent) = expr else {
        return Ok(None);
    };
    let Expr::Func(kind, args) = base.as_ref() else {
        return Ok(None);
    };
    let [argument] = args.as_slice() else {
        return Ok(None);
    };
    let power = match exponent.as_ref() {
        Expr::Int(value) => match value.to_i64() {
            Some(power) => power,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some((slope, _)) = linear_slope(argument, var) else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let value = match (kind, power) {
        (FuncKind::Sin, 2) => Expr::add(vec![
            Expr::mul(vec![Expr::rat(1, 2), x]),
            neg(scaled(
                Expr::func(FuncKind::Sin, vec![doubled(argument)]),
                &four(&slope)?.checked_recip().map_err(num)?,
            )),
        ]),
        (FuncKind::Cos, 2) => Expr::add(vec![
            Expr::mul(vec![Expr::rat(1, 2), x]),
            scaled(
                Expr::func(FuncKind::Sin, vec![doubled(argument)]),
                &four(&slope)?.checked_recip().map_err(num)?,
            ),
        ]),
        (FuncKind::Sin, 3) => triple(argument, &slope, true)?,
        (FuncKind::Cos, 3) => triple(argument, &slope, false)?,
        _ => return super::integrate_trig_ext::extended_power(*kind, power, argument, &slope, var),
    };
    Ok(Some(canon(&value)?))
}

fn triple(argument: &Expr, slope: &Rat, sine: bool) -> Result<Expr, Unsupported> {
    let outer = if sine { FuncKind::Cos } else { FuncKind::Sin };
    let first = Expr::func(outer, vec![argument.clone()]);
    let second = Expr::func(outer, vec![tripled(argument)]);
    let numerator = if sine {
        Expr::add(vec![second, scaled(first, &Rat::from_i64(-9))])
    } else {
        Expr::add(vec![second, scaled(first, &Rat::from_i64(9))])
    };
    let divisor = Rat::from_i64(12).checked_mul(slope).map_err(num)?;
    Ok(scaled(numerator, &divisor.checked_recip().map_err(num)?))
}

fn trig_product(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    if let Some((a, b, mut constant)) = trig_slopes(items, var) {
        constant.push(trig_product_value(&a, &b, var)?);
        return Ok(Some(canon(&Expr::mul(constant))?));
    }
    super::integrate_trig_ext::general_product(expr, var)
}

fn trig_slopes(items: &[Expr], var: &SymbolId) -> Option<(Rat, Rat, Vec<Expr>)> {
    let mut sine = None;
    let mut cosine = None;
    let mut constant = Vec::new();
    for item in items {
        match item {
            Expr::Func(FuncKind::Sin, args) if args.len() == 1 => {
                if sine.is_some() {
                    return None;
                }
                sine = Some(args[0].clone());
            }
            Expr::Func(FuncKind::Cos, args) if args.len() == 1 => {
                if cosine.is_some() {
                    return None;
                }
                cosine = Some(args[0].clone());
            }
            other if !other.free_symbols().contains(var) => constant.push(other.clone()),
            _ => return None,
        }
    }
    let (a, a0) = linear_slope(&sine?, var)?;
    let (b, b0) = linear_slope(&cosine?, var)?;
    if !a0.is_zero() || !b0.is_zero() || a.is_zero() || b.is_zero() {
        return None;
    }
    Some((a, b, constant))
}

fn trig_product_value(a: &Rat, b: &Rat, var: &SymbolId) -> Result<Expr, Unsupported> {
    let x = Expr::Symbol(var.clone());
    if a == b {
        let argument = Expr::mul(vec![rat_to_expr(&Rat::from_i64(2)), rat_to_expr(a), x]);
        let cosine = Expr::func(FuncKind::Cos, vec![argument]);
        return Ok(neg(scaled(cosine, &four(a)?.checked_recip().map_err(num)?)));
    }
    if *a == b.neg_val() {
        let argument = Expr::mul(vec![rat_to_expr(&Rat::from_i64(2)), rat_to_expr(a), x]);
        let cosine = Expr::func(FuncKind::Cos, vec![argument]);
        return Ok(scaled(cosine, &four(a)?.checked_recip().map_err(num)?));
    }
    let difference = a.checked_sub(b).map_err(num)?;
    let total = a.checked_add(b).map_err(num)?;
    Ok(Expr::add(vec![
        neg(cosine_term(&difference, &x)?),
        neg(cosine_term(&total, &x)?),
    ]))
}

fn cosine_term(slope: &Rat, x: &Expr) -> Result<Expr, Unsupported> {
    let argument = Expr::mul(vec![rat_to_expr(slope), x.clone()]);
    let scale = Rat::from_i64(2)
        .checked_mul(slope)
        .map_err(num)?
        .checked_recip()
        .map_err(num)?;
    Ok(scaled(Expr::func(FuncKind::Cos, vec![argument]), &scale))
}

fn doubled(argument: &Expr) -> Expr {
    Expr::mul(vec![rat_to_expr(&Rat::from_i64(2)), argument.clone()])
}

fn tripled(argument: &Expr) -> Expr {
    Expr::mul(vec![rat_to_expr(&Rat::from_i64(3)), argument.clone()])
}

fn four(slope: &Rat) -> Result<Rat, Unsupported> {
    Rat::from_i64(4).checked_mul(slope).map_err(num)
}

fn scaled(value: Expr, scale: &Rat) -> Expr {
    Expr::mul(vec![rat_to_expr(scale), value])
}

fn neg(value: Expr) -> Expr {
    scaled(value, &Rat::from_i64(-1))
}

/// Integrates `e^(a x) * sin(b x)` or `e^(a x) * cos(b x)` in closed form.
pub(crate) fn cyclic(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let Some((kind, a, b, mut constant)) = cyclic_parts(items, var) else {
        return Ok(None);
    };
    constant.push(cyclic_value(kind, &a, &b, var)?);
    Ok(Some(canon(&Expr::mul(constant))?))
}

/// Detects `sin(a*x)*cos(a*x)` and integrates it by a cyclic identity.
pub(crate) fn self_cyclic(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let Some((slope, mut constant, argument)) = sine_cosine_pair(items, var) else {
        return Ok(None);
    };
    let two_a = Rat::from_i64(2).checked_mul(&slope).map_err(num)?;
    constant.push(rat_to_expr(&two_a.checked_recip().map_err(num)?));
    constant.push(Expr::pow(
        Expr::func(FuncKind::Sin, vec![argument]),
        Expr::int(2),
    ));
    Ok(Some(canon(&Expr::mul(constant))?))
}

/// Pythagorean rewrite of `sin^2`, `cos^2`, `sin^3`, `cos^3`.
pub(crate) fn trig_rewrite(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Expr::Pow(base, exponent) = expr
        && let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = base.as_ref()
        && let [argument] = args.as_slice()
        && linear_slope(argument, var).is_some()
        && let Expr::Int(value) = exponent.as_ref()
        && let Some(power @ (2 | 3)) = value.to_i64()
    {
        let sine = Expr::func(FuncKind::Sin, vec![argument.clone()]);
        let cosine = Expr::func(FuncKind::Cos, vec![argument.clone()]);
        let unit_minus = |square: Expr| {
            Expr::add(vec![
                Expr::int(1),
                Expr::mul(vec![Expr::int(-1), Expr::pow(square, Expr::int(2))]),
            ])
        };
        let value = match (kind, power) {
            (FuncKind::Sin, 2) => unit_minus(cosine),
            (FuncKind::Cos, 2) => unit_minus(sine),
            (FuncKind::Sin, 3) => Expr::mul(vec![sine, unit_minus(cosine)]),
            (FuncKind::Cos, 3) => Expr::mul(vec![cosine, unit_minus(sine)]),
            _ => return Ok(None),
        };
        return Ok(Some(value));
    }
    super::integrate_trig_ext::extended_rewrite(expr, var)
}

fn cyclic_parts(items: &[Expr], var: &SymbolId) -> Option<(FuncKind, Rat, Rat, Vec<Expr>)> {
    let mut exponential = None;
    let mut trigonometric = None;
    let mut constant = Vec::new();
    for item in items {
        match item {
            Expr::Pow(base, exponent)
                if *base.as_ref() == Expr::Const(crate::ast::MathConst::E)
                    && linear_slope(exponent, var).is_some() =>
            {
                if exponential.is_some() {
                    return None;
                }
                exponential = Some(exponent.as_ref().clone());
            }
            Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) if args.len() == 1 => {
                if trigonometric.is_some() {
                    return None;
                }
                trigonometric = Some((*kind, args[0].clone()));
            }
            other if !other.free_symbols().contains(var) => constant.push(other.clone()),
            _ => return None,
        }
    }
    let (exponential, (kind, argument)) = (exponential?, trigonometric?);
    let (a, offset) = linear_slope(&exponential, var)?;
    let (b, intercept) = linear_slope(&argument, var)?;
    if b.is_zero() || !intercept.is_zero() || !offset.is_zero() {
        return None;
    }
    Some((kind, a, b, constant))
}

fn cyclic_value(kind: FuncKind, a: &Rat, b: &Rat, var: &SymbolId) -> Result<Expr, Unsupported> {
    let square = a
        .checked_mul(a)
        .and_then(|left| b.checked_mul(b).map(|right| (left, right)))
        .and_then(|(left, right)| left.checked_add(&right))
        .map_err(num)?;
    let inverse = square.checked_recip().map_err(num)?;
    let x = Expr::Symbol(var.clone());
    let exp = Expr::pow(
        Expr::Const(crate::ast::MathConst::E),
        Expr::mul(vec![rat_to_expr(a), x.clone()]),
    );
    let sine = Expr::func(
        FuncKind::Sin,
        vec![Expr::mul(vec![rat_to_expr(b), x.clone()])],
    );
    let cosine = Expr::func(FuncKind::Cos, vec![Expr::mul(vec![rat_to_expr(b), x])]);
    let numerator = match kind {
        FuncKind::Sin => Expr::add(vec![
            Expr::mul(vec![rat_to_expr(a), sine]),
            Expr::mul(vec![Expr::int(-1), rat_to_expr(b), cosine]),
        ]),
        _ => Expr::add(vec![
            Expr::mul(vec![rat_to_expr(a), cosine]),
            Expr::mul(vec![rat_to_expr(b), sine]),
        ]),
    };
    Ok(Expr::mul(vec![exp, rat_to_expr(&inverse), numerator]))
}

/// Returns the shared slope, remaining constants and argument of `sin(a x)cos(a x)`.
fn sine_cosine_pair(items: &[Expr], var: &SymbolId) -> Option<(Rat, Vec<Expr>, Expr)> {
    let mut sine = None;
    let mut cosine = None;
    let mut constant = Vec::new();
    for item in items {
        match item {
            Expr::Func(FuncKind::Sin, args) if args.len() == 1 => {
                if sine.is_some() {
                    return None;
                }
                sine = Some(args[0].clone());
            }
            Expr::Func(FuncKind::Cos, args) if args.len() == 1 => {
                if cosine.is_some() {
                    return None;
                }
                cosine = Some(args[0].clone());
            }
            other if !other.free_symbols().contains(var) => constant.push(other.clone()),
            _ => return None,
        }
    }
    let argument = sine?;
    let (a, a0) = linear_slope(&argument, var)?;
    let (b, b0) = linear_slope(&cosine?, var)?;
    if !a0.is_zero() || !b0.is_zero() || a.is_zero() || a != b {
        return None;
    }
    Some((a, constant, argument))
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
