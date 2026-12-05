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
        _ => return Ok(None),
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
    let Some((a, b, mut constant)) = trig_slopes(items, var) else {
        return Ok(None);
    };
    constant.push(trig_product_value(&a, &b, var)?);
    Ok(Some(canon(&Expr::mul(constant))?))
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

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
