//! Table integrals and exact linear-argument scaling.

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::{Int, NumError, Rat};
use crate::poly::unipoly::UniPoly;

use super::integrate::linear_slope_const;
use super::integrate_parts::merge_powers;

/// Integrates a sum of table terms with constant multipliers.
pub(crate) fn table(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let merged = merge_powers(expr)?;
    let expr = &merged;
    if !expr.free_symbols().contains(var) {
        return Ok(Some(canon(&Expr::mul(vec![
            expr.clone(),
            Expr::Symbol(var.clone()),
        ]))?));
    }
    let direct = match expr {
        Expr::Add(items) => {
            let mut terms = Vec::with_capacity(items.len());
            for item in items {
                let Some(term) = table(item, var)? else {
                    return Ok(None);
                };
                terms.push(term);
            }
            Some(canon(&Expr::add(terms))?)
        }
        Expr::Mul(items) => table_mul(items, var)?,
        _ => table_atom(expr, var)?,
    };
    if direct.is_some() {
        return Ok(direct);
    }
    if let Some(expanded) = super::integrate_expand::expand_for_integration(expr, var)? {
        return table(&expanded, var);
    }
    Ok(None)
}

fn table_mul(items: &[Expr], var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let mut constant = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if item.free_symbols().contains(var) {
            rest.push(item.clone());
        } else {
            constant.push(item.clone());
        }
    }
    let inner = match rest.as_slice() {
        [single] => table(single, var)?,
        [first, second] => trig_pair_atom(first, second, var)?,
        _ => None,
    };
    let Some(inner) = inner else {
        return Ok(None);
    };
    constant.push(inner);
    Ok(Some(canon(&Expr::mul(constant))?))
}

fn trig_pair_atom(
    first: &Expr,
    second: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let (Expr::Func(k1, a1), Expr::Func(k2, a2)) = (first, second) else {
        return Ok(None);
    };
    let ([u], [v]) = (a1.as_slice(), a2.as_slice()) else {
        return Ok(None);
    };
    if u != v {
        return Ok(None);
    }
    let Some(slope) = linear_slope_const(u, var) else {
        return Ok(None);
    };
    let pair = (*k1, *k2);
    let raw = match pair {
        (FuncKind::Sec, FuncKind::Tan) | (FuncKind::Tan, FuncKind::Sec) => {
            Expr::func(FuncKind::Sec, vec![u.clone()])
        }
        (FuncKind::Csc, FuncKind::Cot) | (FuncKind::Cot, FuncKind::Csc) => {
            neg(Expr::func(FuncKind::Csc, vec![u.clone()]))
        }
        (FuncKind::Sech, FuncKind::Tanh) | (FuncKind::Tanh, FuncKind::Sech) => {
            neg(Expr::func(FuncKind::Sech, vec![u.clone()]))
        }
        (FuncKind::Csch, FuncKind::Coth) | (FuncKind::Coth, FuncKind::Csch) => {
            neg(Expr::func(FuncKind::Csch, vec![u.clone()]))
        }
        _ => return Ok(None),
    };
    let inv = slope.checked_recip().map_err(num)?;
    Ok(Some(canon(&Expr::mul(vec![rat_to_expr(&inv), raw]))?))
}

fn table_atom(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    if let Some(result) = direct_atom(expr, var)? {
        return Ok(Some(result));
    }
    linear_outer(expr, var)
}

fn direct_atom(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let result = match expr {
        Expr::Symbol(name) if name == var => {
            Expr::mul(vec![Expr::rat(1, 2), Expr::pow(x, Expr::int(2))])
        }
        Expr::Pow(base, exponent) => return power_atom(base, exponent, var),
        Expr::Func(kind, args) => return func_atom(*kind, args, var),
        _ => return Ok(None),
    };
    Ok(Some(canon(&result)?))
}

fn power_atom(base: &Expr, exponent: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let result = if base == &x {
        let Some(power) = as_rat(exponent) else {
            return Ok(None);
        };
        if power == Rat::from_i64(-1) {
            ln_abs(x)
        } else {
            power_antiderivative(x, &power)?
        }
    } else if *base == Expr::Const(MathConst::E) && exponent == &x {
        Expr::pow(base.clone(), x)
    } else if !base.free_symbols().contains(var) && exponent == &x {
        if as_rat(base).is_some_and(|value| !value.is_positive() || value.is_one()) {
            return Ok(None);
        }
        let logarithm = Expr::ln(base.clone());
        Expr::mul(vec![
            Expr::pow(base.clone(), x),
            Expr::pow(logarithm, Expr::int(-1)),
        ])
    } else if let Some(power) = as_rat(exponent) {
        if power == Rat::from_i64(-1) {
            if let Expr::Pow(inner, inner_exponent) = base
                && let Some(inner_power) = as_rat(inner_exponent)
            {
                let target = Expr::pow(inner.as_ref().clone(), rat_to_expr(&inner_power.neg_val()));
                return direct_atom(&target, var);
            }
            if let Some(target) = root_power_rewrite(base, &power, var) {
                return direct_atom(&target, var);
            }
            if let Some(value) = reciprocal_quadratic(base, var)? {
                return Ok(Some(value));
            }
            if let Some(value) = reciprocal_linear_exp(base, var)? {
                return Ok(Some(value));
            }
            if let Some(inner) = sqrt_radicand(base)
                && let Some(value) = radical_quadratic(&inner, var)?
            {
                return Ok(Some(value));
            }
            return Ok(None);
        }
        if power == negative_half()? {
            return radical_quadratic(base, var);
        }
        match trig_reciprocal_square(base, exponent, var)? {
            Some(value) => value,
            None => return Ok(None),
        }
    } else {
        return Ok(None);
    };
    Ok(Some(canon(&result)?))
}

fn func_atom(kind: FuncKind, args: &[Expr], var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    let result = match (kind, args) {
        (FuncKind::Sqrt, [argument]) if *argument == x => {
            let half = Rat::new(Int::from_i64(1), Int::from_i64(2)).map_err(num)?;
            power_antiderivative(x, &half)?
        }
        (FuncKind::Root, [degree, argument]) if *argument == x => {
            let Some(degree) = as_rat(degree) else {
                return Ok(None);
            };
            let Some(power) = degree.checked_recip().ok() else {
                return Ok(None);
            };
            power_antiderivative(x, &power)?
        }
        (_, [argument]) if *argument == x => match kind {
            FuncKind::Sin => neg(Expr::func(FuncKind::Cos, vec![x])),
            FuncKind::Cos => Expr::func(FuncKind::Sin, vec![x]),
            FuncKind::Sinh => Expr::func(FuncKind::Cosh, vec![x]),
            FuncKind::Cosh => Expr::func(FuncKind::Sinh, vec![x]),
            FuncKind::Tan => neg(ln_abs(Expr::func(FuncKind::Cos, vec![x]))),
            FuncKind::Cot => ln_abs(Expr::func(FuncKind::Sin, vec![x])),
            FuncKind::Sec => ln_abs(Expr::add(vec![
                Expr::func(FuncKind::Sec, vec![x.clone()]),
                Expr::func(FuncKind::Tan, vec![x]),
            ])),
            FuncKind::Csc => neg(ln_abs(Expr::add(vec![
                Expr::func(FuncKind::Csc, vec![x.clone()]),
                Expr::func(FuncKind::Cot, vec![x]),
            ]))),
            FuncKind::Tanh => Expr::ln(Expr::func(FuncKind::Cosh, vec![x])),
            FuncKind::Coth => ln_abs(Expr::func(FuncKind::Sinh, vec![x])),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    Ok(Some(canon(&result)?))
}

fn linear_outer(expr: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let x = Expr::Symbol(var.clone());
    match expr {
        Expr::Func(kind, args) => {
            let (argument, mut template) = match args.as_slice() {
                [degree, radicand] if *kind == FuncKind::Root => (radicand, vec![degree.clone()]),
                [argument] => (argument, Vec::new()),
                _ => return Ok(None),
            };
            let Some(slope) = linear_slope_const(argument, var) else {
                return Ok(None);
            };
            if *argument == x {
                return Ok(None);
            }
            let u = super::integrate::fresh(var, &[expr]);
            template.push(Expr::Symbol(u.clone()));
            let outer = Expr::func(*kind, template);
            let Some(inner) = direct_atom(&outer, &u)? else {
                return Ok(None);
            };
            scale_substitute(inner, &u, argument, &slope)
        }
        Expr::Pow(base, exponent) => {
            let base = base.as_ref();
            let exponent = exponent.as_ref();
            if !exponent.free_symbols().contains(var)
                && let Some(slope) = linear_slope_const(base, var)
                && base != &x
            {
                let u = super::integrate::fresh(var, &[expr]);
                let outer = Expr::pow(Expr::Symbol(u.clone()), exponent.clone());
                if let Some(inner) = direct_atom(&outer, &u)? {
                    return scale_substitute(inner, &u, base, &slope);
                }
            }
            if !base.free_symbols().contains(var)
                && let Some(slope) = linear_slope_const(exponent, var)
                && exponent != &x
            {
                let u = super::integrate::fresh(var, &[expr]);
                let outer = Expr::pow(base.clone(), Expr::Symbol(u.clone()));
                if let Some(inner) = direct_atom(&outer, &u)? {
                    return scale_substitute(inner, &u, exponent, &slope);
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn scale_substitute(
    inner: Expr,
    u: &SymbolId,
    argument: &Expr,
    slope: &Rat,
) -> Result<Option<Expr>, Unsupported> {
    let substituted = super::limits_helpers::substitute(&inner, u, argument);
    let scaled = Expr::mul(vec![
        substituted,
        Expr::pow(rat_to_expr(slope), Expr::int(-1)),
    ]);
    Ok(Some(canon(&scaled)?))
}

/// Integrates `1 / (a * e^(k*x + c) + b)` as `(1/b) * (x - (1/k) * ln|a*e^(k*x+c) + b|)`.
fn reciprocal_linear_exp(base: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Expr::Add(terms) = base else {
        return Ok(None);
    };
    let [t1, t2] = terms.as_slice() else {
        return Ok(None);
    };
    let (exp_term, const_term) = if !t1.free_symbols().contains(var) {
        (t2, t1)
    } else if !t2.free_symbols().contains(var) {
        (t1, t2)
    } else {
        return Ok(None);
    };
    let Some(b) = as_rat(const_term) else {
        return Ok(None);
    };
    if b.is_zero() {
        return Ok(None);
    }
    let Some(k) = exp_linear_slope(exp_term, var) else {
        return Ok(None);
    };
    let inv_b = b.checked_recip().map_err(num)?;
    let inv_k = k.checked_recip().map_err(num)?;
    let x = Expr::Symbol(var.clone());
    let inner = Expr::add(vec![
        x,
        neg(Expr::mul(vec![rat_to_expr(&inv_k), ln_abs(base.clone())])),
    ]);
    Ok(Some(canon(&Expr::mul(vec![rat_to_expr(&inv_b), inner]))?))
}

fn exp_linear_slope(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    match expr {
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
            linear_slope_const(exp, var)
        }
        Expr::Mul(items) => {
            let mut found = None;
            for item in items {
                if item.free_symbols().contains(var) {
                    if found.is_some() {
                        return None;
                    }
                    found = exp_linear_slope(item, var);
                    found.as_ref()?;
                }
            }
            found
        }
        _ => None,
    }
}

fn reciprocal_quadratic(base: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(base, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(2) || !poly.coeff(1).is_zero() {
        return Ok(None);
    }
    if !poly.coeff(2).is_one() || !poly.coeff(0).is_positive() {
        return Ok(None);
    }
    let a = sqrt_rat(&poly.coeff(0));
    let x = Expr::Symbol(var.clone());
    let inverse = Expr::pow(a, Expr::int(-1));
    let value = Expr::mul(vec![
        inverse.clone(),
        Expr::func(FuncKind::Atan, vec![Expr::mul(vec![x, inverse])]),
    ]);
    Ok(Some(canon(&value)?))
}

fn radical_quadratic(base: &Expr, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(poly) = UniPoly::from_expr(base, var)? else {
        return Ok(None);
    };
    if poly.degree() != Some(2) || !poly.coeff(1).is_zero() || !poly.coeff(0).is_positive() {
        return Ok(None);
    }
    let kind = if poly.coeff(2) == Rat::from_i64(-1) {
        FuncKind::Asin
    } else if poly.coeff(2).is_one() {
        FuncKind::Asinh
    } else {
        return Ok(None);
    };
    let a = sqrt_rat(&poly.coeff(0));
    let x = Expr::Symbol(var.clone());
    let argument = Expr::mul(vec![x, Expr::pow(a, Expr::int(-1))]);
    Ok(Some(canon(&Expr::func(kind, vec![argument]))?))
}

fn root_power_rewrite(base: &Expr, outer_power: &Rat, var: &SymbolId) -> Option<Expr> {
    let Expr::Func(FuncKind::Root, args) = base else {
        return None;
    };
    let [deg_expr, radicand] = args.as_slice() else {
        return None;
    };
    if radicand != &Expr::Symbol(var.clone()) {
        return None;
    }
    let deg = as_rat(deg_expr)?;
    if deg.is_zero() {
        return None;
    }
    let total = outer_power.checked_div(&deg).ok()?;
    Some(Expr::pow(radicand.clone(), rat_to_expr(&total)))
}

fn sqrt_radicand(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some(args[0].clone()),
        Expr::Pow(base, exponent)
            if as_rat(exponent) == Rat::new(Int::from_i64(1), Int::from_i64(2)).ok() =>
        {
            Some(base.as_ref().clone())
        }
        _ => None,
    }
}

fn power_antiderivative(x: Expr, power: &Rat) -> Result<Expr, Unsupported> {
    let next = power.checked_add(&Rat::one()).map_err(num)?;
    let reciprocal = next.checked_recip().map_err(num)?;
    Ok(Expr::mul(vec![
        rat_to_expr(&reciprocal),
        Expr::pow(x, rat_to_expr(&next)),
    ]))
}

fn sqrt_rat(value: &Rat) -> Expr {
    match value.checked_exact_sqrt().ok().flatten() {
        Some(root) => rat_to_expr(&root),
        None => Expr::func(FuncKind::Sqrt, vec![rat_to_expr(value)]),
    }
}

fn negative_half() -> Result<Rat, Unsupported> {
    Rat::new(Int::from_i64(-1), Int::from_i64(2)).map_err(num)
}

fn trig_reciprocal_square(
    base: &Expr,
    exponent: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Expr::Func(kind, args) = base else {
        return Ok(None);
    };
    let [arg] = args.as_slice() else {
        return Ok(None);
    };
    let Some(slope) = linear_slope_const(arg, var) else {
        return Ok(None);
    };
    let power = match exponent {
        Expr::Int(value) => match value.to_i64() {
            Some(power) => power,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let raw = match (kind, power) {
        (FuncKind::Sec, 2) | (FuncKind::Cos, -2) => Expr::func(FuncKind::Tan, vec![arg.clone()]),
        (FuncKind::Csc, 2) | (FuncKind::Sin, -2) => {
            neg(Expr::func(FuncKind::Cot, vec![arg.clone()]))
        }
        (FuncKind::Sech, 2) | (FuncKind::Cosh, -2) => Expr::func(FuncKind::Tanh, vec![arg.clone()]),
        (FuncKind::Csch, 2) | (FuncKind::Sinh, -2) => {
            neg(Expr::func(FuncKind::Coth, vec![arg.clone()]))
        }
        _ => return Ok(None),
    };
    let inv = slope.checked_recip().map_err(num)?;
    Ok(Some(Expr::mul(vec![rat_to_expr(&inv), raw])))
}

fn neg(value: Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), value])
}

fn ln_abs(value: Expr) -> Expr {
    Expr::ln(Expr::func(FuncKind::Abs, vec![value]))
}

fn num(error: NumError) -> Unsupported {
    crate::canon::eval::to_unsupported(error)
}
