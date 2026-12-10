//! Weierstrass (`t = tan(x/2)`) and rationalizing-root substitutions.
//!
//! Both strategies rewrite the integrand into a rational function of a new
//! variable, delegate to the partial-fraction engine, then substitute back.

use crate::ast::{Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{NumError, Rat};

use super::integrate;
use super::integrate_frac;
use super::limits_helpers;

/// Tries the tangent-half-angle and rationalizing-root substitutions.
pub(crate) fn integrate(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(value) = weierstrass(body, var)? {
        return Ok(Some(value));
    }
    rationalizing(body, var)
}

/// Matches `c / (a + b*sin(u) + d*cos(u))` with `u = p*x + q`.
fn weierstrass(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((scale, base)) = split_scaled_recip(body, var)? else {
        return Ok(None);
    };
    let Some((constant, sine, cosine)) = trig_decomposition(&base, var)? else {
        return Ok(None);
    };
    let Some((slope, shift)) = sine
        .as_ref()
        .or(cosine.as_ref())
        .and_then(|(_, argument)| integrate::linear_slope(argument, var))
    else {
        return Ok(None);
    };
    let t = integrate::fresh(var, &[body]);
    let symbol = Expr::Symbol(t.clone());
    let quadratic = Expr::add(vec![
        rat_to_expr(&constant.checked_add(&cosine_coeff(&cosine)).map_err(num)?),
        Expr::mul(vec![
            rat_to_expr(
                &Rat::from_i64(2)
                    .checked_mul(&sine_coeff(&sine))
                    .map_err(num)?,
            ),
            symbol.clone(),
        ]),
        Expr::mul(vec![
            rat_to_expr(&constant.checked_sub(&cosine_coeff(&cosine)).map_err(num)?),
            Expr::pow(symbol, Expr::int(2)),
        ]),
    ]);
    let reduced = Expr::mul(vec![
        rat_to_expr(&scale.checked_mul(&Rat::from_i64(2)).map_err(num)?),
        Expr::pow(quadratic, Expr::int(-1)),
        Expr::pow(rat_to_expr(&slope), Expr::int(-1)),
    ]);
    let reduced = canon(&reduced)?;
    let Ok(primitive) = integrate_frac::integrate(&reduced, &t) else {
        return Ok(None);
    };
    let Some(primitive) = primitive else {
        return Ok(None);
    };
    let argument = Expr::add(vec![
        Expr::mul(vec![rat_to_expr(&slope), Expr::Symbol(var.clone())]),
        rat_to_expr(&shift),
    ]);
    let half_argument = Expr::mul(vec![Expr::rat(1, 2), argument]);
    let tangent = Expr::func(FuncKind::Tan, vec![half_argument]);
    let value = limits_helpers::substitute(&primitive, &t, &tangent);
    Ok(Some(canon(&value)?))
}

fn split_scaled_recip(body: &Expr, var: &SymbolId) -> Result<Option<(Rat, Expr)>, Unsupported> {
    if let Expr::Pow(base, exp) = body {
        return Ok(
            (as_rat(exp) == Some(Rat::from_i64(-1))).then(|| (Rat::one(), base.as_ref().clone()))
        );
    }
    let Expr::Mul(items) = body else {
        return Ok(None);
    };
    let mut scale = Rat::one();
    let mut denom = None;
    for item in items {
        if !item.free_symbols().contains(var) {
            let Some(r) = as_rat(item) else {
                return Ok(None);
            };
            scale = scale.checked_mul(&r).map_err(num)?;
        } else if let Expr::Pow(base, exp) = item
            && as_rat(exp) == Some(Rat::from_i64(-1))
            && denom.is_none()
        {
            denom = Some(base.as_ref().clone());
        } else {
            return Ok(None);
        }
    }
    Ok(denom.map(|base| (scale, base)))
}

type TrigCoeff = Option<(Rat, Expr)>;

fn sine_coeff(sine: &TrigCoeff) -> Rat {
    sine.as_ref()
        .map_or_else(Rat::zero, |(value, _)| value.clone())
}

fn cosine_coeff(cosine: &TrigCoeff) -> Rat {
    cosine
        .as_ref()
        .map_or_else(Rat::zero, |(value, _)| value.clone())
}

/// Splits a linear trig expression into `a + b*sin(u) + c*cos(u)`.
fn trig_decomposition(
    base: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, TrigCoeff, TrigCoeff)>, Unsupported> {
    let mut constant = Rat::zero();
    let mut sine: TrigCoeff = None;
    let mut cosine: TrigCoeff = None;
    let mut arguments: Vec<Expr> = Vec::new();
    let terms = match base {
        Expr::Add(items) => items.clone(),
        other => vec![other.clone()],
    };
    for term in terms {
        let Some((coefficient, atom)) = trig_term(&term, var) else {
            return Ok(None);
        };
        match atom {
            None => constant = constant.checked_add(&coefficient).map_err(num)?,
            Some((kind, argument)) => {
                arguments.push(argument.clone());
                let slot = if kind == FuncKind::Sin {
                    &mut sine
                } else {
                    &mut cosine
                };
                if slot.is_some() {
                    return Ok(None);
                }
                *slot = Some((coefficient, argument));
            }
        }
    }
    if arguments.len() >= 2 {
        let mut slopes = arguments
            .iter()
            .map(|argument| integrate::linear_slope(argument, var));
        let first = slopes.next().flatten();
        if first.is_none() || slopes.any(|item| item != first) {
            return Ok(None);
        }
    }
    Ok(Some((constant, sine, cosine)))
}

/// Splits one term into a rational coefficient and an optional trig atom.
fn trig_term(expr: &Expr, var: &SymbolId) -> Option<(Rat, Option<(FuncKind, Expr)>)> {
    if let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = expr
        && let [argument] = args.as_slice()
    {
        return Some((Rat::one(), Some((*kind, argument.clone()))));
    }
    let Expr::Mul(items) = expr else {
        return as_rat(expr).map(|value| (value, None));
    };
    let mut coefficient = Rat::one();
    let mut atom = None;
    for item in items {
        if item.free_symbols().contains(var) {
            let Expr::Func(kind @ (FuncKind::Sin | FuncKind::Cos), args) = item else {
                return None;
            };
            let [argument] = args.as_slice() else {
                return None;
            };
            if atom.is_some() {
                return None;
            }
            atom = Some((*kind, argument.clone()));
        } else {
            coefficient = coefficient.checked_mul(&as_rat(item)?).ok()?;
        }
    }
    Some((coefficient, atom))
}

/// Matches a rational function of `x` and `sqrt(a*x + b)` and substitutes `u = sqrt(a*x + b)`.
fn rationalizing(body: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let mut roots = Vec::new();
    collect_roots(body, var, &mut roots);
    let Some(first) = roots.first().cloned() else {
        return Ok(None);
    };
    if roots.iter().any(|candidate| *candidate != first) {
        return Ok(None);
    }
    let argument = match &first {
        Expr::Func(FuncKind::Sqrt, args) => match args.first() {
            Some(argument) => argument.clone(),
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some((slope, intercept)) = integrate::linear_slope(&argument, var) else {
        return Ok(None);
    };
    let u = integrate::fresh(var, &[body]);
    let symbol = Expr::Symbol(u.clone());
    let radicand = Expr::add(vec![
        Expr::pow(symbol.clone(), Expr::int(2)),
        rat_to_expr(&intercept.neg_val()),
    ]);
    let x_of_u = Expr::mul(vec![
        rat_to_expr(&slope.checked_recip().map_err(num)?),
        radicand,
    ]);
    let replaced = replace_root(body, &first, &symbol);
    let substituted = limits_helpers::substitute(&replaced, var, &x_of_u);
    let jacobian = Expr::mul(vec![
        rat_to_expr(&Rat::from_i64(2)),
        symbol,
        rat_to_expr(&slope.checked_recip().map_err(num)?),
    ]);
    let reduced = canon(&Expr::mul(vec![substituted, jacobian]))?;
    let Ok(primitive) = integrate_frac::integrate(&reduced, &u) else {
        return Ok(None);
    };
    let Some(primitive) = primitive else {
        return Ok(None);
    };
    let value = limits_helpers::substitute(&primitive, &u, &first);
    Ok(Some(canon(&value)?))
}

fn collect_roots(expr: &Expr, var: &SymbolId, out: &mut Vec<Expr>) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => {
            if let [argument] = args.as_slice()
                && argument.free_symbols().contains(var)
                && integrate::linear_slope(argument, var).is_some()
            {
                out.push(expr.clone());
            }
            if let Some(argument) = args.first() {
                collect_roots(argument, var, out);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_roots(item, var, out);
            }
        }
        Expr::Pow(base, exponent) => {
            collect_roots(base, var, out);
            collect_roots(exponent, var, out);
        }
        Expr::Func(_, args) => {
            for argument in args {
                collect_roots(argument, var, out);
            }
        }
        _ => {}
    }
}

/// Replaces every exact occurrence of the root atom with the substitution symbol.
fn replace_root(expr: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if expr == target {
        return replacement.clone();
    }
    match expr {
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| replace_root(item, target, replacement))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| replace_root(item, target, replacement))
                .collect(),
        ),
        Expr::Pow(base, exponent) => Expr::pow(
            replace_root(base, target, replacement),
            replace_root(exponent, target, replacement),
        ),
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter()
                .map(|arg| replace_root(arg, target, replacement))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
